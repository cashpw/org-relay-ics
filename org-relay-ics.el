;;; org-relay-ics.el --- Read-only ICS calendar backend for org-relay -*- lexical-binding: t; -*-

;; Copyright (C) 2026 Cash Prokop-Weaver

;; Author: Cash Prokop-Weaver <cashbweaver@gmail.com>
;; Version: 0.1.0
;; Package-Requires: ((emacs "29.1") (org-relay "0.1.0") (plz "0.9"))
;; Keywords: outlines, calendar, comm
;; URL: https://github.com/cashpw/org-relay-ics
;; SPDX-License-Identifier: GPL-3.0-or-later

;; This program is free software; you can redistribute it and/or modify
;; it under the terms of the GNU General Public License as published by
;; the Free Software Foundation, either version 3 of the License, or
;; (at your option) any later version.

;; This program is distributed in the hope that it will be useful,
;; but WITHOUT ANY WARRANTY; without even the implied warranty of
;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
;; GNU General Public License for more details.

;; You should have received a copy of the GNU General Public License
;; along with this program.  If not, see <https://www.gnu.org/licenses/>.

;;; Commentary:

;; Read-only RFC 5545 `.ics' calendar backend plugin for `org-relay'.
;;
;; Construct a backend with `org-relay-ics-create' and pass it as
;; `:backend' to `org-relay-source-create'.  Supports `https://',
;; `http://', `webcal://', `webcals://', `file://', and local file
;; paths, expands bounded-window `RRULE', `EXDATE', and `RECURRENCE-ID'
;; series with DST wall-clock preservation, and reconciles vanished
;; in-window occurrences in RAM via a disposable `:seen' cursor.
;;
;; This package uses only `org-relay''s public API and lazy-loads `plz'
;; only when fetching HTTP(S) feeds.

;;; Code:

(require 'calendar)
(require 'cl-lib)
(require 'subr-x)
(require 'url-parse)
(require 'url-util)
(require 'org-relay-backend)
(require 'org-relay-model)

(declare-function plz "plz" (method url &rest rest))
(declare-function plz-error-p "plz" (object))
(declare-function plz-error-response "plz" (cl-x))
(declare-function plz-error-curl-error "plz" (cl-x))
(declare-function plz-response-status "plz" (cl-x))
(declare-function plz-response-body "plz" (cl-x))

;;; Section 1: Constants, variables, and backend struct

(defgroup org-relay-ics nil
  "Read-only ICS calendar backend for `org-relay'."
  :group 'org-relay
  :prefix "org-relay-ics-")

(defcustom org-relay-ics-async-parse-in-subprocess t
  "When non-nil, offload async ICS parsing to a batch Emacs subprocess.
Keeps RFC 5545 parsing and `RRULE' expansion off the main UI thread
during `org-relay-backend-pull-async'.  Falls back to in-process
parsing in batch mode or when required libraries are not found on
`load-path'."
  :type 'boolean
  :group 'org-relay-ics)

(defvar org-relay-ics--timezone nil
  "Timezone override for local window bounds and floating timestamps.
When nil, Emacs's current local timezone is used.  Bind dynamically
in tests for deterministic behavior.")

(defconst org-relay-ics--unix-epoch-abs 719163
  "Calendar absolute day number of 1970-01-01.")

(defconst org-relay-ics--connect-timeout 5
  "HTTP connection timeout in seconds passed to `plz'.")

(defconst org-relay-ics--http-timeout 30
  "HTTP timeout in seconds passed to `plz'.")

(defvar org-relay-ics--subprocess-timeout 30
  "Maximum wall-clock seconds allowed for an async parse subprocess.")

(defvar org-relay-ics--force-subprocess-in-tests nil
  "When non-nil, allow subprocess parse offload in `noninteractive' Emacs.
Intended strictly for tests.")

(defvar org-relay-ics--active-workers nil
  "Active zero-argument cleanup thunks for live parse worker subprocesses.")

(defconst org-relay-ics--max-rrule-periods 10000
  "Hard upper bound on period iterations per `RRULE' expansion.")

(defconst org-relay-ics--coarse-margin-secs 172800
  "Two-day coarse UTC margin in seconds used before IANA encoding.")

(defconst org-relay-ics--vevent-props
  (let ((ht (make-hash-table :test #'equal)))
    (dolist (name '("UID" "DTSTART" "DTEND" "DURATION" "RRULE" "EXDATE"
                    "RECURRENCE-ID" "SUMMARY" "DESCRIPTION" "LOCATION"
                    "URL" "CONFERENCE" "X-GOOGLE-CONFERENCE" "STATUS"
                    "CATEGORIES" "LAST-MODIFIED" "SEQUENCE"))
      (puthash name t ht))
    ht)
  "Hash table of consumed RFC 5545 `VEVENT' property names.")

(defconst org-relay-ics--utc-aliases
  '("utc" "utc+0" "utc-0" "utc0" "z" "gmt" "gmt+0" "gmt-0" "gmt0" "uct"
    "universal" "zulu" "greenwich" "iceland" "etc/utc" "etc/gmt"
    "etc/gmt+0" "etc/gmt-0" "etc/gmt0" "etc/uct" "etc/universal"
    "etc/zulu" "etc/greenwich")
  "Timezone names normalized directly to UTC (matched case-insensitively).")

(defconst org-relay-ics--windows-tz-table
  '(("Dateline Standard Time" . "Etc/GMT+12")
    ("UTC-11" . "Etc/GMT+11")
    ("Aleutian Standard Time" . "America/Adak")
    ("Hawaiian Standard Time" . "Pacific/Honolulu")
    ("Alaskan Standard Time" . "America/Anchorage")
    ("Pacific Standard Time" . "America/Los_Angeles")
    ("Pacific Standard Time (Mexico)" . "America/Tijuana")
    ("US Mountain Standard Time" . "America/Phoenix")
    ("Mountain Standard Time" . "America/Denver")
    ("Mountain Standard Time (Mexico)" . "America/Mazatlan")
    ("Central America Standard Time" . "America/Guatemala")
    ("Central Standard Time" . "America/Chicago")
    ("Central Standard Time (Mexico)" . "America/Mexico_City")
    ("Canada Central Standard Time" . "America/Regina")
    ("SA Pacific Standard Time" . "America/Bogota")
    ("Eastern Standard Time" . "America/New_York")
    ("US Eastern Standard Time" . "America/Indianapolis")
    ("Eastern Standard Time (Mexico)" . "America/Cancun")
    ("Venezuela Standard Time" . "America/Caracas")
    ("Atlantic Standard Time" . "America/Halifax")
    ("SA Western Standard Time" . "America/La_Paz")
    ("Pacific SA Standard Time" . "America/Santiago")
    ("Newfoundland Standard Time" . "America/St_Johns")
    ("E. South America Standard Time" . "America/Sao_Paulo")
    ("Argentina Standard Time" . "America/Buenos_Aires")
    ("SA Eastern Standard Time" . "America/Cayenne")
    ("Greenland Standard Time" . "America/Nuuk")
    ("Azores Standard Time" . "Atlantic/Azores")
    ("Cape Verde Standard Time" . "Atlantic/Cape_Verde")
    ("UTC" . "UTC")
    ("GMT Standard Time" . "Europe/London")
    ("Greenwich Standard Time" . "Atlantic/Reykjavik")
    ("W. Europe Standard Time" . "Europe/Berlin")
    ("Central Europe Standard Time" . "Europe/Budapest")
    ("Romance Standard Time" . "Europe/Paris")
    ("Central European Standard Time" . "Europe/Warsaw")
    ("W. Central Africa Standard Time" . "Africa/Lagos")
    ("GTB Standard Time" . "Europe/Bucharest")
    ("Middle East Standard Time" . "Asia/Beirut")
    ("Egypt Standard Time" . "Africa/Cairo")
    ("E. Europe Standard Time" . "Europe/Chisinau")
    ("South Africa Standard Time" . "Africa/Johannesburg")
    ("FLE Standard Time" . "Europe/Kiev")
    ("Israel Standard Time" . "Asia/Jerusalem")
    ("Turkey Standard Time" . "Europe/Istanbul")
    ("Arab Standard Time" . "Asia/Riyadh")
    ("Arabic Standard Time" . "Asia/Baghdad")
    ("Russian Standard Time" . "Europe/Moscow")
    ("E. Africa Standard Time" . "Africa/Nairobi")
    ("Iran Standard Time" . "Asia/Tehran")
    ("Arabian Standard Time" . "Asia/Dubai")
    ("Afghanistan Standard Time" . "Asia/Kabul")
    ("West Asia Standard Time" . "Asia/Tashkent")
    ("Pakistan Standard Time" . "Asia/Karachi")
    ("India Standard Time" . "Asia/Kolkata")
    ("Sri Lanka Standard Time" . "Asia/Colombo")
    ("Nepal Standard Time" . "Asia/Kathmandu")
    ("Central Asia Standard Time" . "Asia/Almaty")
    ("Bangladesh Standard Time" . "Asia/Dhaka")
    ("Myanmar Standard Time" . "Asia/Yangon")
    ("SE Asia Standard Time" . "Asia/Bangkok")
    ("China Standard Time" . "Asia/Shanghai")
    ("Singapore Standard Time" . "Asia/Singapore")
    ("W. Australia Standard Time" . "Australia/Perth")
    ("Taipei Standard Time" . "Asia/Taipei")
    ("Tokyo Standard Time" . "Asia/Tokyo")
    ("Korea Standard Time" . "Asia/Seoul")
    ("Cen. Australia Standard Time" . "Australia/Adelaide")
    ("AUS Central Standard Time" . "Australia/Darwin")
    ("E. Australia Standard Time" . "Australia/Brisbane")
    ("AUS Eastern Standard Time" . "Australia/Sydney")
    ("West Pacific Standard Time" . "Pacific/Port_Moresby")
    ("Tasmania Standard Time" . "Australia/Hobart")
    ("Vladivostok Standard Time" . "Asia/Vladivostok")
    ("Central Pacific Standard Time" . "Pacific/Guadalcanal")
    ("New Zealand Standard Time" . "Pacific/Auckland")
    ("Fiji Standard Time" . "Pacific/Fiji")
    ("Tonga Standard Time" . "Pacific/Tongatapu")
    ("Samoa Standard Time" . "Pacific/Apia")
    ("Line Islands Standard Time" . "Pacific/Kiritimati"))
  "CLDR alist mapping Windows timezone names to IANA zones.")

(defvar org-relay-ics--tz-valid-cache (make-hash-table :test #'equal)
  "Memoized cache of OS timezone database validation probes.")

(defconst org-relay-ics--dow-alist
  '(("SU" . 0) ("MO" . 1) ("TU" . 2) ("WE" . 3)
    ("TH" . 4) ("FR" . 5) ("SA" . 6))
  "Alist mapping RFC 5545 weekday tokens to weekday integers (0=Sun..6=Sat).")

(cl-defstruct (org-relay-ics
               (:constructor org-relay-ics--make)
               (:copier nil))
  "Read-only ICS calendar backend struct for `org-relay'."
  url
  headers
  days-back
  days-forward
  http-fn
  async-http-fn
  now-fn)

(cl-defun org-relay-ics-create
    (&key url
          headers
          (days-back 7)
          (days-forward 30)
          (http-fn #'org-relay-ics--plz-request)
          (async-http-fn nil)
          (now-fn #'current-time))
  "Create a read-only `org-relay-ics' backend.
URL is a non-empty string or zero-argument function returning a feed
URL (`https://', `http://', `webcal://', `webcals://', `file://') or
local filesystem path.  HEADERS is an optional alist of HTTP header
string pairs or zero-argument function returning one.  DAYS-BACK and
DAYS-FORWARD are non-negative integers defining the rolling sync
window around now (defaults 7 and 30).  HTTP-FN overrides the
synchronous HTTP transport adapter for testing.  ASYNC-HTTP-FN
optionally overrides the asynchronous HTTP transport adapter for
testing.  NOW-FN overrides `current-time'."
  (unless (or (functionp url)
              (and (stringp url) (not (string-blank-p url))))
    (error "Option `:url' must be a non-empty string or 0-arg function"))
  (unless (or (null headers) (functionp headers) (listp headers))
    (error "Option `:headers' must be nil, an alist, or a 0-arg function"))
  (unless (and (integerp days-back) (>= days-back 0))
    (error "Option `:days-back' must be a non-negative integer"))
  (unless (and (integerp days-forward) (>= days-forward 0))
    (error "Option `:days-forward' must be a non-negative integer"))
  (unless (functionp http-fn)
    (error "Option `:http-fn' must be a function"))
  (unless (or (null async-http-fn) (functionp async-http-fn))
    (error "Option `:async-http-fn' must be nil or a function"))
  (unless (functionp now-fn)
    (error "Option `:now-fn' must be a function"))
  (org-relay-ics--make
   :url url
   :headers headers
   :days-back days-back
   :days-forward days-forward
   :http-fn http-fn
   :async-http-fn async-http-fn
   :now-fn now-fn))

;;; Section 2: URL normalization, secret redaction, and transport

(defun org-relay-ics--error (reason msg &rest props)
  "Signal `org-relay-source-error' with MSG, `:reason' REASON, and PROPS."
  (signal 'org-relay-source-error (cons msg (cons :reason (cons reason props)))))

(defun org-relay-ics--redact-url (url)
  "Format HTTP URL keeping only scheme, host, and non-default port.
Never includes userinfo, path, or query string."
  (let* ((parsed (ignore-errors (url-generic-parse-url url)))
         (scheme (and parsed (url-type parsed)))
         (host (and parsed (url-host parsed)))
         (port (and parsed (url-portspec parsed))))
    (if (and (stringp scheme) (stringp host) (not (string-empty-p host)))
        (format "%s://%s%s" scheme host
                (if (and (integerp port)
                         (not (eql port (pcase scheme ("http" 80) ("https" 443)))))
                    (format ":%d" port)
                  ""))
      "<redacted-url>")))

(defun org-relay-ics--resolve-target (backend)
  "Evaluate and validate `:url' on BACKEND into a target plist.
Return `(:kind :http :url URL :canonical URL :display DISPLAY)' or
`(:kind :file :path PATH :canonical PATH :display DISPLAY)'.  Signal
`org-relay-source-error' with `:reason :invalid-url' on invalid URLs,
or `:reason :auth' if a `:url' thunk fails."
  (let* ((raw-spec (org-relay-ics-url backend))
         (raw (if (functionp raw-spec)
                  (condition-case err
                      (funcall raw-spec)
                    (org-relay-source-error
                     (signal (car err) (cdr err)))
                    (error
                     (ignore err)
                     (org-relay-ics--error
                      :auth "ICS URL resolution failed")))
                raw-spec)))
    (unless (and (stringp raw) (not (string-blank-p raw)))
      (org-relay-ics--error :invalid-url "ICS source URL is missing or empty"))
    (let ((trimmed (string-trim raw))
          (case-fold-search t))
      (when (string-match-p "[\r\n]" trimmed)
        (org-relay-ics--error :invalid-url "ICS URL contains newline characters"))
      (if (string-match (rx bos (group alpha (* (in alnum "+.-"))) "://") trimmed)
          (let ((scheme (downcase (match-string 1 trimmed)))
                (rest (substring trimmed (match-end 0))))
            (pcase scheme
              ((or "http" "https" "webcal" "webcals")
               (when (string-search "\"" trimmed)
                 (org-relay-ics--error :invalid-url
                                       "ICS URL contains forbidden characters"))
               (let* ((norm-url (concat (if (string= scheme "http") "http://" "https://")
                                        rest))
                      (parsed (ignore-errors (url-generic-parse-url norm-url)))
                      (host (and parsed (url-host parsed))))
                 (unless (and (stringp host) (not (string-empty-p host)))
                   (org-relay-ics--error :invalid-url
                                         "ICS URL is missing a valid host"))
                 (list :kind :http :url norm-url :canonical norm-url
                       :display (org-relay-ics--redact-url norm-url))))
              ("file"
               (let* ((slash (string-search "/" rest))
                      (host (and slash (downcase (substring rest 0 slash))))
                      (raw-path (and slash (substring rest slash))))
                 (unless (and raw-path (member host '("" "localhost")))
                   (org-relay-ics--error
                    :invalid-url
                    "ICS `file://' URL must target localhost or empty host"))
                 (let* ((bytes (if (multibyte-string-p raw-path)
                                   (encode-coding-string raw-path 'utf-8)
                                 raw-path))
                        (expanded (expand-file-name
                                   (decode-coding-string
                                    (url-unhex-string bytes)
                                    (or file-name-coding-system 'utf-8)))))
                   (list :kind :file :path expanded :canonical expanded
                         :display (file-name-nondirectory expanded)))))
              (_
               (org-relay-ics--error
                :invalid-url (format "Unsupported ICS URL scheme: %s" scheme)))))
        (let ((expanded (expand-file-name trimmed)))
          (list :kind :file :path expanded :canonical expanded
                :display (file-name-nondirectory expanded)))))))

(defun org-relay-ics--to-unibyte (raw)
  "Normalize RAW body string into a unibyte string of raw bytes."
  (cond
   ((null raw) "")
   ((not (multibyte-string-p raw)) raw)
   ((string-match-p "[\200-\377]" raw)
    (encode-coding-string raw 'no-conversion))
   (t (encode-coding-string raw 'utf-8-unix))))

(defun org-relay-ics--plz-response->plist (resp)
  "Convert `plz-response' RESP into `(:status INT :body STR)'.
Only converts `:body' to unibyte on 2xx responses so `plz''s non-2xx
decoded body quirk never runs through `org-relay-ics--to-unibyte' and
error response bodies are discarded."
  (let ((status (plz-response-status resp)))
    (list :status status
          :body (if (and (integerp status) (<= 200 status 299))
                    (org-relay-ics--to-unibyte (plz-response-body resp))
                  ""))))

(defun org-relay-ics--plz-transport-error (display err-obj)
  "Build sanitized `org-relay-source-error' data for DISPLAY and ERR-OBJ."
  (let* ((curl-err (and err-obj (plz-error-p err-obj)
                        (plz-error-curl-error err-obj)))
         (code (and (consp curl-err) (integerp (car curl-err))
                    (car curl-err)))
         (desc (and code (stringp (cdr curl-err)) (cdr curl-err)))
         (detail (cond
                  ((and code desc) (format "curl error %d: %s" code desc))
                  (code (format "curl error %d" code))
                  (t "HTTP transport failure"))))
    (list (format "ICS HTTP transport error for %s: %s" display detail)
          :reason :transport
          :target display
          :curl-error (when code (cons code desc)))))

(defun org-relay-ics--plz-request (url headers)
  "Fetch URL with optional HEADERS synchronously via lazy-loaded `plz'.
Return `(:status INT :body UNIBYTE-STRING)' or signal a sanitized
`org-relay-source-error' never exposing secret URL paths or headers."
  (unless (or (fboundp 'plz) (require 'plz nil t))
    (org-relay-ics--error
     :missing-dependency
     "Package `plz' is required for `org-relay-ics' HTTP feeds"))
  (let* ((display (org-relay-ics--redact-url url))
         (args (append (when headers (list :headers headers))
                       (list :as 'response :decode nil
                             :connect-timeout org-relay-ics--connect-timeout
                             :timeout org-relay-ics--http-timeout
                             :noquery t
                             :then 'sync)))
         (resp
          (condition-case err
              (apply #'plz 'get url args)
            (plz-error
             (let ((err-obj (cl-find-if #'plz-error-p (cdr err))))
               (or (and err-obj (plz-error-response err-obj))
                   (signal 'org-relay-source-error
                           (org-relay-ics--plz-transport-error
                            display err-obj)))))
            (error
             (ignore err)
             (org-relay-ics--error
              :transport
              (format "ICS HTTP transport error for %s: transport failed" display)
              :target display)))))
    (org-relay-ics--plz-response->plist resp)))

(defun org-relay-ics--plz-request-async (url headers on-success on-error)
  "Fetch URL with optional HEADERS asynchronously via lazy-loaded `plz'.
Invoke ON-SUCCESS with `(:status INT :body STR)' or ON-ERROR with a
sanitized `org-relay-source-error' error list.  Return a
zero-argument cancel thunk or nil."
  (if (not (or (fboundp 'plz) (require 'plz nil t)))
      (progn
        (funcall on-error
                 (list 'org-relay-source-error
                       "Package `plz' is required for `org-relay-ics' HTTP feeds"
                       :reason :missing-dependency))
        nil)
    (let ((display (org-relay-ics--redact-url url))
          (cancelled nil)
          (done nil)
          (proc nil))
      (cl-flet
          ((deliver-plz-error (err-obj)
             (unless (or cancelled done)
               (setq done t)
               (let ((resp (and (plz-error-p err-obj)
                                (plz-error-response err-obj))))
                 (if resp
                     (funcall on-success
                              (org-relay-ics--plz-response->plist resp))
                   (funcall on-error
                            (cons 'org-relay-source-error
                                  (org-relay-ics--plz-transport-error
                                   display err-obj))))))))
        (let ((args (append
                     (when headers (list :headers headers))
                     (list :as 'response :decode nil
                           :connect-timeout org-relay-ics--connect-timeout
                           :timeout org-relay-ics--http-timeout
                           :noquery t
                           :then (lambda (resp)
                                   (unless (or cancelled done)
                                     (setq done t)
                                     (funcall on-success
                                              (org-relay-ics--plz-response->plist
                                               resp))))
                           :else #'deliver-plz-error))))
          (condition-case err
              (setq proc (apply #'plz 'get url args))
            (plz-error
             (deliver-plz-error (cl-find-if #'plz-error-p (cdr err))))
            (error
             (ignore err)
             (unless (or cancelled done)
               (setq done t)
               (funcall
                on-error
                (list 'org-relay-source-error
                      (format "ICS HTTP transport error for %s: transport failed"
                              display)
                      :reason :transport
                      :target display)))))))
      (unless (or cancelled done)
        (lambda ()
          (unless cancelled
            (setq cancelled t)
            (when (and proc (process-live-p proc))
              (let ((pbuf (process-buffer proc)))
                (set-process-sentinel proc #'ignore)
                (delete-process proc)
                (when (buffer-live-p pbuf)
                  (let (kill-buffer-query-functions)
                    (kill-buffer pbuf)))))))))))

(defun org-relay-ics--read-local-file (path display)
  "Read raw unibyte bytes from local ICS file PATH for DISPLAY."
  (condition-case nil
      (with-temp-buffer
        (set-buffer-multibyte nil)
        (insert-file-contents-literally path)
        (buffer-string))
    (file-error
     (org-relay-ics--error
      :file-error (format "Cannot read local ICS file: %s" display)
      :target display))))

(defun org-relay-ics--resolve-headers (backend display)
  "Evaluate and validate `:headers' on BACKEND for DISPLAY.
Return an alist of `(NAME . VALUE)' pairs or nil.  Signals sanitized
`org-relay-source-error' on invalid headers or thunk failure."
  (let* ((raw-hdrs (org-relay-ics-headers backend))
         (headers (if (functionp raw-hdrs)
                      (condition-case err
                          (funcall raw-hdrs)
                        (org-relay-source-error
                         (signal (car err) (cdr err)))
                        (error
                         (ignore err)
                         (org-relay-ics--error
                          :auth "ICS header resolution failed"
                          :target display)))
                    raw-hdrs)))
    (when headers
      (unless (proper-list-p headers)
        (org-relay-ics--error
         :invalid-headers
         "ICS `:headers' must be a list of (NAME . VALUE) pairs"))
      (dolist (pair headers)
        (unless (and (consp pair)
                     (stringp (car pair))
                     (not (string-blank-p (car pair)))
                     (not (string-match-p "[\r\n:]" (car pair)))
                     (stringp (cdr pair))
                     (not (string-match-p "[\r\n]" (cdr pair))))
          (org-relay-ics--error
           :invalid-headers
           "ICS `:headers' contains an invalid header pair"))))
    headers))

(defun org-relay-ics--classify-http-response (resp display)
  "Validate HTTP response plist RESP for DISPLAY and return unibyte bytes."
  (let ((status (and (listp resp) (plist-get resp :status)))
        (body (and (listp resp) (plist-get resp :body))))
    (cond
     ((and (integerp status) (<= 200 status 299))
      (org-relay-ics--to-unibyte (or body "")))
     ((integerp status)
      (org-relay-ics--error
       (cond
        ((memq status '(401 403)) :auth)
        ((memq status '(404 410)) :not-found)
        ((= status 429) :rate-limited)
        ((<= 500 status 599) :server-error)
        (t :http-error))
       (format "ICS HTTP error %d for %s" status display)
       :status status :target display))
     (t
      (org-relay-ics--error
       :transport (format "Invalid HTTP response for %s" display)
       :target display)))))

(defun org-relay-ics--http-dispatch-async (backend url headers on-success on-error)
  "Dispatch an async HTTP GET for BACKEND to URL with HEADERS.
Invokes ON-SUCCESS with a response plist or ON-ERROR with error data.
Return a zero-argument cancel thunk or nil."
  (let ((async-fn (org-relay-ics-async-http-fn backend))
        (sync-fn (org-relay-ics-http-fn backend)))
    (cond
     (async-fn
      (let ((settled nil))
        (condition-case err
            (funcall async-fn url headers
                     (lambda (resp)
                       (unless settled
                         (setq settled t)
                         (funcall on-success resp)))
                     (lambda (e)
                       (unless settled
                         (setq settled t)
                         (funcall on-error e))))
          (error
           (unless settled
             (setq settled t)
             (funcall on-error err))
           nil))))
     ((eq sync-fn #'org-relay-ics--plz-request)
      (org-relay-ics--plz-request-async url headers on-success on-error))
     (t
      (let ((ok nil)
            (resp nil))
        (condition-case err
            (setq resp (funcall sync-fn url headers)
                  ok t)
          (error (funcall on-error err)))
        (when ok
          (funcall on-success resp))
        nil)))))

(defun org-relay-ics--fetch-raw (backend)
  "Fetch raw bytes for BACKEND.
Return `(:bytes STR :url-hash HEX :display STR)'."
  (let* ((target (org-relay-ics--resolve-target backend))
         (display (plist-get target :display))
         (url-hash (secure-hash 'sha256 (plist-get target :canonical)))
         (raw-body
          (pcase (plist-get target :kind)
            (:file
             (org-relay-ics--read-local-file (plist-get target :path) display))
            (:http
             (let* ((headers (org-relay-ics--resolve-headers backend display))
                    (resp (funcall (org-relay-ics-http-fn backend)
                                   (plist-get target :url) headers)))
               (org-relay-ics--classify-http-response resp display))))))
    (list :bytes (org-relay-ics--to-unibyte raw-body)
          :url-hash url-hash
          :display display)))

;;; Section 3: Binary-safe unfolding and RFC 5545 parser

(defun org-relay-ics--unescape-text (str)
  "Single-pass RFC 5545 TEXT unescaper for STR."
  (if (and (stringp str) (string-search "\\" str))
      (replace-regexp-in-string
       "\\\\\\([nN,;\\\\]\\)"
       (lambda (m)
         (pcase (aref m 1)
           ((or ?n ?N) "\n")
           (c (char-to-string c))))
       str t t)
    str))

(defun org-relay-ics--sanitize-single-line (str replacement)
  "Replace consecutive newlines in STR with REPLACEMENT and trim, or return nil."
  (when (stringp str)
    (let ((clean (string-trim (replace-regexp-in-string "[\r\n]+" replacement str))))
      (unless (string-empty-p clean) clean))))

(defun org-relay-ics--split-categories (str)
  "Split RFC 5545 `CATEGORIES' value STR on unescaped commas and unescape."
  (when (and (stringp str) (not (string-empty-p str)))
    (let ((pos 0) (start 0) (pieces nil)
          (re (rx (or (seq "\\" anything) ","))))
      (while (string-match re str pos)
        (setq pos (match-end 0))
        (when (eq (aref str (match-beginning 0)) ?,)
          (push (substring str start (match-beginning 0)) pieces)
          (setq start pos)))
      (push (substring str start) pieces)
      (delq nil
            (mapcar (lambda (p)
                      (org-relay-ics--sanitize-single-line
                       (org-relay-ics--unescape-text p) " "))
                    (nreverse pieces))))))

(defun org-relay-ics--parse-params-and-value (eol)
  "Parse RFC 5545 parameters and value from point up to EOL.
Point must sit at `;' or `:'.  Return `(PARAMS . VALUE)' or nil if
no unquoted `:' is found before EOL."
  (let ((params nil) (bad nil))
    (while (and (not bad) (< (point) eol) (eq (char-after) ?\;))
      (forward-char 1)
      (let* ((pstart (point))
             (pname (progn (skip-chars-forward "^=;:" eol)
                           (upcase (buffer-substring-no-properties pstart (point))))))
        (if (and (< (point) eol) (eq (char-after) ?=))
            (progn
              (forward-char 1)
              (let ((in-quote nil) (parts nil) (done nil))
                (while (and (not done) (< (point) eol))
                  (let ((seg-start (point)))
                    (skip-chars-forward (if in-quote "^\"" "^;:\"") eol)
                    (when (> (point) seg-start)
                      (push (buffer-substring-no-properties seg-start (point)) parts))
                    (when (< (point) eol)
                      (if (eq (char-after) ?\")
                          (progn (setq in-quote (not in-quote)) (forward-char 1))
                        (setq done t)))))
                (if in-quote
                    (setq bad t)
                  (unless (string-empty-p pname)
                    (push (cons pname (apply #'concat (nreverse parts))) params)))))
          (skip-chars-forward "^;:" eol))))
    (when (and (not bad) (< (point) eol) (eq (char-after) ?:))
      (forward-char 1)
      (cons (nreverse params) (buffer-substring-no-properties (point) eol)))))

(defun org-relay-ics--parse-ics (raw-bytes display)
  "Unfold, decode as UTF-8, and parse RFC 5545 RAW-BYTES into a calendar plist.
DISPLAY is the sanitized target string for error messages.  Signals
`org-relay-source-error' (`:reason :invalid-ics') if no properly
closed `VCALENDAR' block exists."
  (let ((vtimezones (make-hash-table :test #'equal))
        (x-wr-timezone nil)
        (events nil)
        (closed-vcals 0)
        (stack nil)
        (cur-vevent nil)
        (cur-vtz nil)
        (cur-std nil))
    (with-temp-buffer
      (set-buffer-multibyte nil)
      (insert raw-bytes)
      (goto-char (point-min))
      (when (looking-at-p "\357\273\277")
        (delete-region (point-min) (+ (point-min) 3)))
      (while (re-search-forward "\r?\n[ \t]" nil t)
        (delete-region (match-beginning 0) (match-end 0)))
      (set-buffer-multibyte t)
      (decode-coding-region (point-min) (point-max) 'utf-8)
      (goto-char (point-min))
      (while (re-search-forward "\r\n?" nil t)
        (replace-match "\n" t t))
      (goto-char (point-min))
      (cl-flet ((trimmed-val (eol)
                  (when-let* ((pv (org-relay-ics--parse-params-and-value eol))
                              (v (string-trim (cdr pv))))
                    (unless (string-empty-p v) v))))
        (while (not (eobp))
          (let ((bol (point)) (eol (line-end-position)))
            (when (> eol bol)
              (skip-chars-forward "^;:" eol)
              (when (< (point) eol)
                (let ((name (upcase (buffer-substring-no-properties bol (point)))))
                  (cond
                   ((string= name "BEGIN")
                    (when-let* ((comp (trimmed-val eol)))
                      (push (upcase comp) stack)
                      (pcase stack
                        (`("VEVENT" "VCALENDAR" . ,_)
                         (setq cur-vevent (make-hash-table :test #'equal)))
                        (`("VTIMEZONE" "VCALENDAR" . ,_)
                         (setq cur-vtz (list :tzid nil :x-lic-location nil
                                             :standards nil)))
                        (`("STANDARD" "VTIMEZONE" . ,_)
                         (when cur-vtz
                           (setq cur-std (list :dtstart "" :tzoffsetto nil)))))))
                   ((string= name "END")
                    (when-let* ((raw-comp (trimmed-val eol)))
                      (let ((comp (upcase raw-comp)))
                        (cond
                         ((and (string= comp "VCALENDAR") (member "VCALENDAR" stack))
                          (while (not (string= (pop stack) "VCALENDAR")))
                          (setq closed-vcals (1+ closed-vcals)
                                cur-vevent nil cur-vtz nil cur-std nil))
                         ((equal (car stack) comp)
                          (pop stack)
                          (pcase comp
                            ("VEVENT"
                             (when (and cur-vevent (equal (car stack) "VCALENDAR"))
                               (push cur-vevent events)
                               (setq cur-vevent nil)))
                            ("STANDARD"
                             (when (and cur-std cur-vtz (equal (car stack) "VTIMEZONE"))
                               (when (plist-get cur-std :tzoffsetto)
                                 (push cur-std (plist-get cur-vtz :standards)))
                               (setq cur-std nil)))
                            ("VTIMEZONE"
                             (when (and cur-vtz (equal (car stack) "VCALENDAR"))
                               (when-let* ((tzid (plist-get cur-vtz :tzid)))
                                 (puthash tzid cur-vtz vtimezones)
                                 (when (string-match "\\`/[^/]+/[^/]+/\\(.+\\)\\'" tzid)
                                   (puthash (match-string 1 tzid) cur-vtz vtimezones)))
                               (setq cur-vtz nil cur-std nil)))))))))
                   (t
                    (pcase stack
                      (`("VEVENT" "VCALENDAR" . ,_)
                       (when (and cur-vevent (gethash name org-relay-ics--vevent-props))
                         (when-let* ((pv (org-relay-ics--parse-params-and-value eol)))
                           (puthash name
                                    (if (member name '("EXDATE" "CATEGORIES" "CONFERENCE"))
                                        (cons pv (gethash name cur-vevent))
                                      pv)
                                    cur-vevent))))
                      (`("VTIMEZONE" "VCALENDAR" . ,_)
                       (when (and cur-vtz (member name '("TZID" "X-LIC-LOCATION")))
                         (when-let* ((val (trimmed-val eol)))
                           (plist-put cur-vtz
                                      (if (string= name "TZID") :tzid :x-lic-location)
                                      val))))
                      (`("STANDARD" "VTIMEZONE" . ,_)
                       (when (and cur-std (member name '("TZOFFSETTO" "DTSTART")))
                         (when-let* ((val (trimmed-val eol)))
                           (plist-put cur-std
                                      (if (string= name "TZOFFSETTO")
                                          :tzoffsetto :dtstart)
                                      val))))
                      ('("VCALENDAR")
                       (when (string= name "X-WR-TIMEZONE")
                         (when-let* ((val (trimmed-val eol)))
                           (setq x-wr-timezone val)))))))))))
          (forward-line 1))))
    (when (or (zerop closed-vcals) (member "VCALENDAR" stack))
      (org-relay-ics--error
       :invalid-ics
       (format "Invalid ICS content from %s: missing closed VCALENDAR" display)
       :target display))
    (let ((cal (list :vtimezones vtimezones
                     :x-wr-timezone x-wr-timezone
                     :x-wr-resolved :uncomputed
                     :tz-cache (make-hash-table :test #'equal)
                     :events (nreverse events)
                     :uid-groups nil
                     :uid-order nil)))
      (org-relay-ics--group-events cal)
      cal)))

;;; Section 4: Timezone, datetime, duration, and window helpers

(defun org-relay-ics--parse-tzoffset (str)
  "Parse RFC 5545 `TZOFFSETTO' or `[+-]HH:?MM[SS]' STR into seconds east of UTC."
  (when (stringp str)
    (let ((trimmed (string-trim str)))
      (when (string-match
             (rx bos (group (in "+-"))
                 (group (= 2 digit)) (opt ":") (group (= 2 digit))
                 (opt (group (= 2 digit)))
                 eos)
             trimmed)
        (* (if (string= (match-string 1 trimmed) "-") -1 1)
           (+ (* (string-to-number (match-string 2 trimmed)) 3600)
              (* (string-to-number (match-string 3 trimmed)) 60)
              (if (match-string 4 trimmed)
                  (string-to-number (match-string 4 trimmed))
                0)))))))

(defun org-relay-ics--local-zone ()
  "Return normalized local timezone honoring `org-relay-ics--timezone'."
  (let ((tz org-relay-ics--timezone))
    (cond
     ((or (null tz) (eq tz t) (integerp tz)) tz)
     ((stringp tz)
      (let ((trimmed (string-trim tz)))
        (cond
         ((assoc-string trimmed org-relay-ics--utc-aliases t) t)
         ((org-relay-ics--parse-tzoffset trimmed))
         (t trimmed))))
     (t nil))))

(defun org-relay-ics--utc-epoch (year month day hour minute second)
  "Compute UTC Unix epoch seconds for YEAR MONTH DAY HOUR MINUTE SECOND."
  (+ (* (- (calendar-absolute-from-gregorian (list month day year))
           org-relay-ics--unix-epoch-abs)
        86400)
     (* hour 3600) (* minute 60) second))

(defun org-relay-ics--encode-tuple (year month day hour minute second zone)
  "Encode YEAR MONTH DAY HOUR MINUTE SECOND in resolved ZONE to epoch seconds.
ZONE may be t (UTC), an integer offset east of UTC (using direct
arithmetic to bypass `tzalloc'), an IANA string, or nil (local TZ)."
  (cond
   ((eq zone t)
    (org-relay-ics--utc-epoch year month day hour minute second))
   ((integerp zone)
    (- (org-relay-ics--utc-epoch year month day hour minute second) zone))
   (t
    (time-convert
     (encode-time (list second minute hour day month year nil -1 zone))
     'integer))))

(defun org-relay-ics--probe-os-tz (tz-name)
  "Return non-nil when TZ-NAME is recognized by the OS timezone database.
Uses a memoized Jan/Jul `%Z'/`%z' probe and rejects POSIX offset-like
strings so Emacs never silently falls back to UTC or inverted offsets."
  (when (and (stringp tz-name)
             (string-match-p
              (rx (or (seq bos (or "EST5EDT" "CST6CDT" "MST7MDT" "PST8PDT") eos)
                      (seq bos alpha
                           (or (+ alpha)
                               (seq (* (in alnum "_+-")) "/"
                                    (+ (in alnum "/_+-"))))
                           eos)))
              tz-name))
    (let ((cached (gethash tz-name org-relay-ics--tz-valid-cache :miss)))
      (if (not (eq cached :miss))
          (eq cached t)
        (let* ((jan (seconds-to-time (org-relay-ics--utc-epoch 2026 1 15 12 0 0)))
               (jul (seconds-to-time (org-relay-ics--utc-epoch 2026 7 15 12 0 0)))
               (jan-abbr (format-time-string "%Z" jan tz-name))
               (jul-abbr (format-time-string "%Z" jul tz-name))
               (valid
                (or (not (string= (format-time-string "%z" jan tz-name) "+0000"))
                    (not (string= (format-time-string "%z" jul tz-name) "+0000"))
                    (and (member jan-abbr '("GMT" "+00"))
                         (member jul-abbr '("GMT" "+00"))
                         (not (string-prefix-p jan-abbr tz-name))))))
          (puthash tz-name (if valid t :invalid) org-relay-ics--tz-valid-cache)
          valid)))))

(defun org-relay-ics--normalize-tzid (name)
  "Return `(UNQUOTED . STRIPPED)' for timezone string NAME, or nil if blank."
  (when (and (stringp name) (not (string-blank-p name)))
    (let* ((clean (string-trim name))
           (unquoted (if (and (>= (length clean) 2)
                              (eq (aref clean 0) ?\")
                              (eq (aref clean (1- (length clean))) ?\"))
                         (substring clean 1 -1)
                       clean))
           (stripped (if (string-match "\\`/[^/]+/[^/]+/\\(.+\\)\\'" unquoted)
                         (match-string 1 unquoted)
                       unquoted)))
      (cons unquoted stripped))))

(defun org-relay-ics--resolve-direct-tz (name)
  "Resolve NAME via UTC aliases, Windows table, or OS tzdb probe.
Return t, a validated IANA string, or nil."
  (pcase-let ((`(,unquoted . ,stripped) (org-relay-ics--normalize-tzid name)))
    (when unquoted
      (cond
       ((or (assoc-string stripped org-relay-ics--utc-aliases t)
            (assoc-string unquoted org-relay-ics--utc-aliases t))
        t)
       ((when-let* ((iana (cdr (or (assoc-string stripped org-relay-ics--windows-tz-table t)
                                   (assoc-string unquoted org-relay-ics--windows-tz-table t)))))
          (cond
           ((assoc-string iana org-relay-ics--utc-aliases t) t)
           ((org-relay-ics--probe-os-tz iana) iana))))
       ((org-relay-ics--probe-os-tz stripped) stripped)
       ((and (not (string= unquoted stripped))
             (org-relay-ics--probe-os-tz unquoted))
        unquoted)))))

(defun org-relay-ics--resolve-tzid (cal tzid)
  "Resolve TZID string against CAL's `VTIMEZONE' table and OS tzdb.
Falls back to `X-WR-TIMEZONE', then `org-relay-ics--local-zone'."
  (let* ((cache (plist-get cal :tz-cache))
         (cached (gethash tzid cache :miss)))
    (if (not (eq cached :miss))
        cached
      (cl-flet ((resolve-core (raw)
                  (pcase-let ((`(,unquoted . ,stripped)
                               (org-relay-ics--normalize-tzid raw)))
                    (when unquoted
                      (let* ((vtzs (plist-get cal :vtimezones))
                             (vtz (and vtzs (or (gethash unquoted vtzs)
                                                (gethash stripped vtzs)))))
                        (or (org-relay-ics--resolve-direct-tz unquoted)
                            (when-let* ((lic (and vtz (plist-get vtz :x-lic-location))))
                              (org-relay-ics--resolve-direct-tz lic))
                            (when vtz
                              (let ((best-dt nil) (best-off nil))
                                (dolist (std (reverse (plist-get vtz :standards)))
                                  (when-let* ((off (org-relay-ics--parse-tzoffset
                                                    (plist-get std :tzoffsetto))))
                                    (let ((dt (or (plist-get std :dtstart) "")))
                                      (when (or (null best-dt) (not (string< dt best-dt)))
                                        (setq best-dt dt best-off off)))))
                                best-off))))))))
        (let ((resolved
               (or (resolve-core tzid)
                   (let ((xwr (plist-get cal :x-wr-resolved)))
                     (when (eq xwr :uncomputed)
                       (setq xwr (resolve-core (plist-get cal :x-wr-timezone)))
                       (plist-put cal :x-wr-resolved xwr))
                     xwr)
                   (org-relay-ics--local-zone))))
          (puthash tzid resolved cache)
          resolved)))))

(cl-defstruct (org-relay-ics--dt
               (:type vector)
               (:constructor org-relay-ics--dt-make))
  "Lightweight parsed RFC 5545 date or datetime tuple."
  all-day year month day hour minute second utc-p tzid abs coarse-utc)

(defun org-relay-ics--parse-dt (val params)
  "Parse RFC 5545 date/datetime VAL with PARAMS alist into `org-relay-ics--dt'.
Return nil when VAL is malformed."
  (when (stringp val)
    (let ((trimmed (string-trim val)))
      (when (string-match
             (rx bos
                 (group (= 4 digit)) (group (= 2 digit)) (group (= 2 digit))
                 (opt (in "Tt")
                      (group (= 2 digit)) (group (= 2 digit)) (group (= 2 digit))
                      (group (opt (in "Zz"))))
                 eos)
             trimmed)
        (let* ((y (string-to-number (match-string 1 trimmed)))
               (m (string-to-number (match-string 2 trimmed)))
               (d (string-to-number (match-string 3 trimmed)))
               (has-time (match-string 4 trimmed))
               (h (if has-time (string-to-number has-time) 0))
               (mi (if has-time (string-to-number (match-string 5 trimmed)) 0))
               (s (if has-time (min 59 (string-to-number (match-string 6 trimmed))) 0))
               (all-day (or (null has-time)
                            (string= (upcase (or (cdr (assoc "VALUE" params)) ""))
                                     "DATE"))))
          (when (and (<= 1 m 12)
                     (<= 1 d (calendar-last-day-of-month m y))
                     (<= 0 h 23) (<= 0 mi 59))
            (when all-day (setq h 0 mi 0 s 0))
            (let* ((utc-p (and (not all-day)
                               (not (string-empty-p (match-string 7 trimmed)))))
                   (abs (calendar-absolute-from-gregorian (list m d y))))
              (org-relay-ics--dt-make
               :all-day all-day :year y :month m :day d
               :hour h :minute mi :second s
               :utc-p utc-p
               :tzid (unless (or all-day utc-p) (cdr (assoc "TZID" params)))
               :abs abs
               :coarse-utc (+ (* (- abs org-relay-ics--unix-epoch-abs) 86400)
                              (* h 3600) (* mi 60) s)))))))))

(defun org-relay-ics--resolve-dt-zone (cal dt)
  "Resolve effective timezone for `org-relay-ics--dt' DT under CAL."
  (cond
   ((org-relay-ics--dt-utc-p dt) t)
   ((org-relay-ics--dt-tzid dt)
    (org-relay-ics--resolve-tzid cal (org-relay-ics--dt-tzid dt)))
   (t (org-relay-ics--local-zone))))

(defun org-relay-ics--encode-dt (cal dt &optional zone-override)
  "Encode `org-relay-ics--dt' DT under CAL in its resolved zone or ZONE-OVERRIDE."
  (org-relay-ics--encode-tuple
   (org-relay-ics--dt-year dt) (org-relay-ics--dt-month dt)
   (org-relay-ics--dt-day dt) (org-relay-ics--dt-hour dt)
   (org-relay-ics--dt-minute dt) (org-relay-ics--dt-second dt)
   (if zone-override
       (unless (eq zone-override :local) zone-override)
     (org-relay-ics--resolve-dt-zone cal dt))))

(defun org-relay-ics--parse-duration (str)
  "Parse RFC 5545 DURATION string STR into `(:sign S :days D :seconds N)'."
  (when (stringp str)
    (let ((trimmed (upcase (string-trim str))))
      (when (string-match
             (rx bos (group (opt (in "+-"))) "P"
                 (or (seq (group (+ digit)) "W")
                     (seq (opt (group (+ digit)) "D")
                          (opt "T" (opt (group (+ digit)) "H")
                               (opt (group (+ digit)) "M")
                               (opt (group (+ digit)) "S"))))
                 eos)
             trimmed)
        (let ((w (match-string 2 trimmed)) (d (match-string 3 trimmed))
              (h (match-string 4 trimmed)) (m (match-string 5 trimmed))
              (s (match-string 6 trimmed)))
          (when (or w d h m s)
            (list :sign (if (string= (match-string 1 trimmed) "-") -1 1)
                  :days (+ (if w (* (string-to-number w) 7) 0)
                           (if d (string-to-number d) 0))
                  :seconds (+ (if h (* (string-to-number h) 3600) 0)
                              (if m (* (string-to-number m) 60) 0)
                              (if s (string-to-number s) 0)))))))))

(defun org-relay-ics--local-midnight (abs-day local-tz)
  "Encode local 00:00:00 on calendar ABS-DAY in LOCAL-TZ to epoch seconds."
  (pcase-let ((`(,m ,d ,y) (calendar-gregorian-from-absolute abs-day)))
    (org-relay-ics--encode-tuple y m d 0 0 0 local-tz)))

(defun org-relay-ics--overlaps-window-p (start end window-start window-end)
  "Return non-nil when `[START, END)' overlaps `[WINDOW-START, WINDOW-END)'.
Handles zero-duration (`(= START END)') as a point-in-half-open-window
check and positive-duration (`(> END START)') as half-open overlap."
  (if (= start end)
      (and (>= start window-start) (< start window-end))
    (and (> end window-start) (< start window-end))))

(defun org-relay-ics--item-bounds (start end local-tz)
  "Convert canonical `org-relay-item' START and END to `(S-EPOCH . E-EPOCH)'.
All-day items convert to half-open
`[local-midnight(start), local-midnight(inclusive-end + 1))' in LOCAL-TZ."
  (cl-flet ((ymd-abs (ymd)
              (calendar-absolute-from-gregorian
               (list (string-to-number (substring ymd 5 7))
                     (string-to-number (substring ymd 8 10))
                     (string-to-number (substring ymd 0 4))))))
    (pcase start
      (`(:date . ,s-ymd)
       (let* ((s-abs (ymd-abs s-ymd))
              (e-abs (1+ (if (and (consp end) (eq (car end) :date))
                             (ymd-abs (cdr end))
                           s-abs))))
         (cons (org-relay-ics--local-midnight s-abs local-tz)
               (org-relay-ics--local-midnight e-abs local-tz))))
      (`(:time . ,s-epoch)
       (cons s-epoch
             (if (and (consp end) (eq (car end) :time) (> (cdr end) s-epoch))
                 (cdr end)
               s-epoch))))))

;;; Section 5: Bounded-window RRULE, EXDATE, RECURRENCE-ID, and mapping

(defun org-relay-ics--parse-rrule (str)
  "Parse RFC 5545 `RRULE' string STR into a structured plist, or nil."
  (when (and (stringp str) (not (string-blank-p str)))
    (cl-flet ((parse-ints (s lo hi)
                (delq nil
                      (mapcar (lambda (tok)
                                (when (string-match-p "\\`[+-]?[0-9]+\\'" tok)
                                  (let ((n (string-to-number tok)))
                                    (when (and (<= lo n hi) (/= n 0)) n))))
                              (split-string s "," t "[ \t]+")))))
      (let ((rule (list :interval 1 :wkst 1)))
        (dolist (part (split-string (string-trim str) ";" t "[ \t]+"))
          (when-let* ((eq-pos (string-search "=" part)))
            (let ((k (upcase (substring part 0 eq-pos)))
                  (v (upcase (substring part (1+ eq-pos)))))
              (pcase k
                ("FREQ" (setq rule (plist-put rule :freq (intern v))))
                ("INTERVAL"
                 (when (string-match-p "\\`\\+?[0-9]+\\'" v)
                   (setq rule (plist-put rule :interval
                                         (max 1 (string-to-number v))))))
                ("COUNT"
                 (when (string-match-p "\\`[0-9]+\\'" v)
                   (setq rule (plist-put rule :count (string-to-number v)))))
                ("UNTIL"
                 (setq rule (plist-put rule :until (org-relay-ics--parse-dt v nil))))
                ("BYDAY"
                 (let ((days nil))
                   (dolist (tok (split-string v "," t "[ \t]+"))
                     (when (string-match
                            (rx bos (group (opt (opt (in "+-")) (+ digit)))
                                (group (or "SU" "MO" "TU" "WE" "TH" "FR" "SA"))
                                eos)
                            tok)
                       (let* ((ord-s (match-string 1 tok))
                              (dow (cdr (assoc (match-string 2 tok)
                                               org-relay-ics--dow-alist)))
                              (ord (unless (string-empty-p ord-s)
                                     (string-to-number ord-s))))
                         (when (and dow (or (null ord) (/= ord 0)))
                           (push (cons ord dow) days)))))
                   (setq rule (plist-put rule :byday (nreverse days)))))
                ("BYMONTHDAY"
                 (setq rule (plist-put rule :bymonthday (parse-ints v -31 31))))
                ("BYMONTH"
                 (setq rule (plist-put rule :bymonth (parse-ints v 1 12))))
                ("BYSETPOS"
                 (setq rule (plist-put rule :bysetpos (parse-ints v -366 366))))
                ("WKST"
                 (when-let* ((w (cdr (assoc v org-relay-ics--dow-alist))))
                   (setq rule (plist-put rule :wkst w))))))))
        (when (plist-get rule :freq) rule)))))

(defun org-relay-ics--range-byday-abs (start-abs end-abs byday)
  "Return calendar absolute days within START-ABS..END-ABS matching BYDAY."
  (let ((first-dow (mod start-abs 7))
        (last-dow (mod end-abs 7))
        (out nil))
    (pcase-dolist (`(,ord . ,dow) byday)
      (let ((first-a (+ start-abs (mod (- dow first-dow) 7)))
            (last-a (- end-abs (mod (- last-dow dow) 7))))
        (cond
         ((null ord)
          (let ((a first-a))
            (while (<= a end-abs)
              (push a out)
              (setq a (+ a 7)))))
         ((> ord 0)
          (let ((a (+ first-a (* (1- ord) 7))))
            (when (<= a end-abs) (push a out))))
         ((< ord 0)
          (let ((a (+ last-a (* (1+ ord) 7))))
            (when (>= a start-abs) (push a out)))))))
    out))

(defun org-relay-ics--month-days-abs (year month sd byday bymonthday)
  "Return candidate calendar absolute days for YEAR MONTH.
SD is `DTSTART''s day of month.  Intersects BYDAY and BYMONTHDAY when
both are present."
  (let* ((last-day (calendar-last-day-of-month month year))
         (start-abs (calendar-absolute-from-gregorian (list month 1 year)))
         (bmd-abs (when bymonthday
                    (delq nil
                          (mapcar (lambda (bmd)
                                    (let ((d (if (> bmd 0) bmd (+ last-day 1 bmd))))
                                      (when (<= 1 d last-day) (+ start-abs d -1))))
                                  bymonthday))))
         (byday-abs (when byday
                      (org-relay-ics--range-byday-abs
                       start-abs (+ start-abs last-day -1) byday))))
    (cond
     ((and byday bymonthday)
      (cl-remove-if-not (lambda (a) (memq a byday-abs)) bmd-abs))
     (bymonthday bmd-abs)
     (byday byday-abs)
     ((<= sd last-day) (list (+ start-abs sd -1))))))

(defun org-relay-ics--matches-month-day-p (abs-day bymonth bymonthday)
  "Return non-nil when ABS-DAY satisfies BYMONTH and BYMONTHDAY."
  (or (and (null bymonth) (null bymonthday))
      (pcase-let ((`(,m ,d ,y) (calendar-gregorian-from-absolute abs-day)))
        (and (or (null bymonth) (memq m bymonth))
             (or (null bymonthday)
                 (let ((last (calendar-last-day-of-month m y)))
                   (or (memq d bymonthday)
                       (memq (- d last 1) bymonthday))))))))

(defun org-relay-ics--rrule-period-dates
    (freq k interval sy sm sd dtstart-abs week0-start byday bymonthday bymonth bysetpos)
  "Generate chronologically sorted calendar absolute days for period K.
FREQ, INTERVAL, SY/SM/SD, DTSTART-ABS, WEEK0-START, BYDAY, BYMONTHDAY,
BYMONTH, and BYSETPOS define the recurrence rule."
  (let ((cands nil))
    (pcase freq
      ('DAILY
       (let ((a (+ dtstart-abs (* k interval))))
         (when (and (or (null byday) (rassq (mod a 7) byday))
                    (org-relay-ics--matches-month-day-p a bymonth bymonthday))
           (setq cands (list a)))))
      ('WEEKLY
       (let ((wstart (+ week0-start (* k interval 7)))
             (allowed-dows (if byday (mapcar #'cdr byday)
                             (list (mod dtstart-abs 7)))))
         (dotimes (off 7)
           (let ((a (+ wstart off)))
             (when (and (memq (mod a 7) allowed-dows)
                        (org-relay-ics--matches-month-day-p a bymonth bymonthday))
               (push a cands))))))
      ('MONTHLY
       (let* ((m-idx (+ (* sy 12) (1- sm) (* k interval)))
              (y (floor m-idx 12))
              (m (1+ (mod m-idx 12))))
         (when (or (null bymonth) (memq m bymonth))
           (setq cands (org-relay-ics--month-days-abs y m sd byday bymonthday)))))
      ('YEARLY
       (let ((y (+ sy (* k interval))))
         (cond
          (bymonth
           (dolist (m bymonth)
             (setq cands (nconc (org-relay-ics--month-days-abs
                                 y m sd byday bymonthday)
                                cands))))
          (byday
           (let ((abs-days (org-relay-ics--range-byday-abs
                            (calendar-absolute-from-gregorian (list 1 1 y))
                            (calendar-absolute-from-gregorian (list 12 31 y))
                            byday)))
             (setq cands
                   (if bymonthday
                       (cl-remove-if-not
                        (lambda (a)
                          (org-relay-ics--matches-month-day-p a nil bymonthday))
                        abs-days)
                     abs-days))))
          (bymonthday
           (setq cands (org-relay-ics--month-days-abs y sm sd nil bymonthday)))
          ((<= sd (calendar-last-day-of-month sm y))
           (setq cands (list (calendar-absolute-from-gregorian (list sm sd y)))))))))
    (let ((sorted (sort (delete-dups cands) #'<)))
      (if (null bysetpos)
          sorted
        (let ((len (length sorted)) (picked nil))
          (dolist (pos bysetpos)
            (let ((idx (if (> pos 0) (1- pos) (+ len pos))))
              (when (and (>= idx 0) (< idx len))
                (push (nth idx sorted) picked))))
          (sort (delete-dups picked) #'<))))))

(defun org-relay-ics--parse-exdates (cal vevent)
  "Parse all `EXDATE' lines on VEVENT under CAL.
Return `(EPOCHS-HT . DATES-HT)' holding timed UTC epochs and all-day
\"YYYYMMDD\" keys."
  (let ((epochs (make-hash-table :test #'eql))
        (dates (make-hash-table :test #'equal)))
    (dolist (pv (gethash "EXDATE" vevent))
      (dolist (tok (split-string (cdr pv) "," t "[ \t]+"))
        (when-let* ((dt (org-relay-ics--parse-dt tok (car pv))))
          (if (org-relay-ics--dt-all-day dt)
              (puthash (format "%04d%02d%02d"
                               (org-relay-ics--dt-year dt)
                               (org-relay-ics--dt-month dt)
                               (org-relay-ics--dt-day dt))
                       t dates)
            (puthash (org-relay-ics--encode-dt cal dt) t epochs)))))
    (cons epochs dates)))

(defun org-relay-ics--event-span-spec (cal vevent dtstart zone)
  "Precompute end-time spec for VEVENT under CAL from DTSTART and ZONE."
  (let* ((dtend-pv (gethash "DTEND" vevent))
         (dtend (and dtend-pv (org-relay-ics--parse-dt (cdr dtend-pv) (car dtend-pv))))
         (dur-pv (gethash "DURATION" vevent))
         (dur (and dur-pv (org-relay-ics--parse-duration (cdr dur-pv))))
         (all-day (org-relay-ics--dt-all-day dtstart)))
    (cond
     ;; Mismatched DTSTART/DTEND types drop DTEND to end = nil.
     ((and dtend (not (eq all-day (org-relay-ics--dt-all-day dtend))))
      (list :kind :none :max-secs (if all-day 86400 0)))
     ((and dtend all-day)
      (let ((days (- (org-relay-ics--dt-abs dtend)
                     (org-relay-ics--dt-abs dtstart))))
        (list :kind :all-day-days :days days :max-secs (* (max 1 days) 86400))))
     (dtend
      (let ((secs (- (org-relay-ics--encode-dt cal dtend)
                     (org-relay-ics--encode-dt cal dtstart (or zone :local)))))
        (list :kind :timed-secs :secs secs :max-secs (max 0 secs))))
     ((and dur (> (plist-get dur :sign) 0)
           (or (> (plist-get dur :days) 0) (> (plist-get dur :seconds) 0)))
      (let ((days (plist-get dur :days))
            (secs (plist-get dur :seconds)))
        (cond
         (all-day
          (let ((total (+ days (floor secs 86400))))
            (list :kind :all-day-days :days total
                  :max-secs (* (max 1 total) 86400))))
         ((zerop days)
          (list :kind :timed-secs :secs secs :max-secs secs))
         (t
          (list :kind :timed-days :days days :secs secs
                :max-secs (+ (* days 86400) secs 86400))))))
     (t
      (list :kind :none :max-secs (if all-day 86400 0))))))

(defun org-relay-ics--coarse-max-dur-secs (vevent dtstart)
  "Estimate upper bound in seconds for VEVENT from DTSTART without `encode-time'."
  (let* ((all-day (org-relay-ics--dt-all-day dtstart))
         (dtend-pv (gethash "DTEND" vevent))
         (dtend (and dtend-pv (org-relay-ics--parse-dt (cdr dtend-pv) (car dtend-pv))))
         (dur-pv (gethash "DURATION" vevent))
         (dur (and dur-pv (org-relay-ics--parse-duration (cdr dur-pv)))))
    (cond
     ((and dtend (eq all-day (org-relay-ics--dt-all-day dtend)))
      (max (if all-day 86400 0)
           (+ (- (org-relay-ics--dt-coarse-utc dtend)
                 (org-relay-ics--dt-coarse-utc dtstart))
              86400)))
     ((and dur (> (plist-get dur :sign) 0))
      (+ (* (plist-get dur :days) 86400) (plist-get dur :seconds) 86400))
     (t (if all-day 86400 0)))))

(defun org-relay-ics--compute-occ-end
    (occ-abs h mi s occ-start-epoch zone span-spec)
  "Compute canonical `org-relay-item' `end' value for one occurrence.
OCC-ABS, H, MI, S, OCC-START-EPOCH, ZONE, and SPAN-SPEC describe the
occurrence start and event span."
  (pcase (plist-get span-spec :kind)
    (:none nil)
    (:all-day-days
     (let ((days (plist-get span-spec :days)))
       (when (> days 1)
         (pcase-let ((`(,em ,ed ,ey)
                      (calendar-gregorian-from-absolute (+ occ-abs days -1))))
           (cons :date (format "%04d-%02d-%02d" ey em ed))))))
    (:timed-secs
     (let ((secs (plist-get span-spec :secs)))
       (when (> secs 0) (cons :time (+ occ-start-epoch secs)))))
    (:timed-days
     (pcase-let* ((`(,em ,ed ,ey)
                   (calendar-gregorian-from-absolute
                    (+ occ-abs (plist-get span-spec :days))))
                  (end-epoch (+ (org-relay-ics--encode-tuple ey em ed h mi s zone)
                                (plist-get span-spec :secs))))
       (when (> end-epoch occ-start-epoch) (cons :time end-epoch))))))

(defun org-relay-ics--vevent-status (vevent)
  "Map `STATUS' on VEVENT to `:cancelled', `:tentative', or `:open'."
  (pcase (and (gethash "STATUS" vevent)
              (upcase (string-trim (cdr (gethash "STATUS" vevent)))))
    ("CANCELLED" :cancelled)
    ("TENTATIVE" :tentative)
    (_ :open)))

(defun org-relay-ics--vevent->item (vevent remote-id start end)
  "Construct an `org-relay-item' from VEVENT with REMOTE-ID, START, and END."
  (cl-flet ((prop (k) (cdr (gethash k vevent))))
    (let* ((case-fold-search t)
           (title (or (org-relay-ics--sanitize-single-line
                       (org-relay-ics--unescape-text (prop "SUMMARY")) " ")
                      "(No title)"))
           (raw-desc (org-relay-ics--unescape-text (prop "DESCRIPTION")))
           (body (when (and (stringp raw-desc) (not (string-blank-p raw-desc)))
                   raw-desc))
           (revision (or (org-relay-ics--sanitize-single-line
                          (prop "LAST-MODIFIED") "")
                         (org-relay-ics--sanitize-single-line
                          (prop "SEQUENCE") "")))
           (location (org-relay-ics--sanitize-single-line
                      (org-relay-ics--unescape-text (prop "LOCATION")) ", "))
           (url (org-relay-ics--sanitize-single-line (prop "URL") ""))
           (confs (delq nil
                        (mapcar (lambda (pv)
                                  (org-relay-ics--sanitize-single-line (cdr pv) ""))
                                (reverse (gethash "CONFERENCE" vevent)))))
           (conf-url (or (cl-find-if (lambda (u) (string-match-p "\\`https?://" u))
                                     confs)
                         (org-relay-ics--sanitize-single-line
                          (prop "X-GOOGLE-CONFERENCE") "")
                         (car confs)))
           (tags (cl-delete-duplicates
                  (cl-mapcan (lambda (pv)
                               (org-relay-ics--split-categories (cdr pv)))
                             (reverse (gethash "CATEGORIES" vevent)))
                  :test #'equal :from-end t))
           (extras (delq nil
                         (list (when location (cons 'location location))
                               (when url (cons 'url url))
                               (when conf-url (cons 'conference-url conf-url))))))
      (org-relay-item-create
       :remote-id remote-id
       :revision revision
       :read-only-fields :all
       :title title
       :status (org-relay-ics--vevent-status vevent)
       :tags tags
       :start start
       :end end
       :body body
       :extras extras))))

(defun org-relay-ics--vevent-newer-p (candidate existing)
  "Return non-nil when CANDIDATE should replace EXISTING for the same key.
Prefers highest integer `SEQUENCE', tie-breaking on `LAST-MODIFIED',
then last-seen."
  (cl-flet ((seq (v)
              (let ((s (and (gethash "SEQUENCE" v)
                            (string-trim (cdr (gethash "SEQUENCE" v))))))
                (if (and s (string-match-p "\\`-?[0-9]+\\'" s))
                    (string-to-number s)
                  0)))
            (last-mod (v)
              (when-let* ((pv (gethash "LAST-MODIFIED" v))
                          (s (string-trim (cdr pv))))
                (unless (string-empty-p s) s))))
    (let ((c-seq (seq candidate)) (e-seq (seq existing)))
      (cond
       ((> c-seq e-seq) t)
       ((< c-seq e-seq) nil)
       (t (let ((c-lm (last-mod candidate)) (e-lm (last-mod existing)))
            (cond
             ((and c-lm e-lm) (not (string< c-lm e-lm)))
             (c-lm t)
             (e-lm nil)
             (t t))))))))

(defun org-relay-ics--group-events (cal)
  "Group parsed `VEVENT's in CAL by `UID' with `(UID, RECURRENCE-ID)' dedup."
  (let ((groups (make-hash-table :test #'equal))
        (order nil))
    (dolist (vevent (plist-get cal :events))
      (let* ((uid (org-relay-ics--sanitize-single-line
                   (cdr (gethash "UID" vevent)) ""))
             (dtstart-pv (gethash "DTSTART" vevent))
             (dtstart (and dtstart-pv
                           (org-relay-ics--parse-dt (cdr dtstart-pv)
                                                    (car dtstart-pv)))))
        (when (and uid dtstart)
          (puthash :dtstart-parsed dtstart vevent)
          (let ((group (or (gethash uid groups)
                           (let ((g (list :uid uid :master nil
                                          :overrides (make-hash-table :test #'equal)
                                          :override-order nil
                                          :override-date-keys
                                          (make-hash-table :test #'equal))))
                             (puthash uid g groups)
                             (push uid order)
                             g)))
                (recid-pv (gethash "RECURRENCE-ID" vevent)))
            (if recid-pv
                (when-let* ((recid-dt (org-relay-ics--parse-dt (cdr recid-pv)
                                                               (car recid-pv))))
                  (let* ((all-day-p (org-relay-ics--dt-all-day recid-dt))
                         (key (if all-day-p
                                  (format "%04d%02d%02d"
                                          (org-relay-ics--dt-year recid-dt)
                                          (org-relay-ics--dt-month recid-dt)
                                          (org-relay-ics--dt-day recid-dt))
                                (format-time-string
                                 "%Y%m%dT%H%M%SZ"
                                 (seconds-to-time
                                  (org-relay-ics--encode-dt cal recid-dt))
                                 t)))
                         (ov-tbl (plist-get group :overrides))
                         (existing (gethash key ov-tbl)))
                    (if existing
                        (when (org-relay-ics--vevent-newer-p vevent existing)
                          (puthash key vevent ov-tbl))
                      (puthash key vevent ov-tbl)
                      (push key (plist-get group :override-order)))
                    (when all-day-p
                      (puthash key t (plist-get group :override-date-keys)))))
              (let ((existing (plist-get group :master)))
                (when (or (null existing)
                          (org-relay-ics--vevent-newer-p vevent existing))
                  (plist-put group :master vevent))))))))
    (plist-put cal :uid-groups groups)
    (plist-put cal :uid-order (nreverse order))))

(defun org-relay-ics--standalone-group-p (group)
  "Return non-nil when UID GROUP is a standalone non-recurring event."
  (let ((master (plist-get group :master)))
    (and master
         (null (gethash "RRULE" master))
         (zerop (hash-table-count (plist-get group :overrides))))))

(defun org-relay-ics--build-single-event (cal vevent remote-id)
  "Build `(:item ITEM :bounds (S . E))' for VEVENT under CAL with REMOTE-ID."
  (let* ((dtstart (gethash :dtstart-parsed vevent))
         (all-day (org-relay-ics--dt-all-day dtstart))
         (local-tz (org-relay-ics--local-zone))
         (zone (unless all-day (org-relay-ics--resolve-dt-zone cal dtstart)))
         (span-spec (org-relay-ics--event-span-spec cal vevent dtstart zone))
         (y (org-relay-ics--dt-year dtstart))
         (m (org-relay-ics--dt-month dtstart))
         (d (org-relay-ics--dt-day dtstart))
         (h (org-relay-ics--dt-hour dtstart))
         (mi (org-relay-ics--dt-minute dtstart))
         (s (org-relay-ics--dt-second dtstart))
         (start-epoch (unless all-day
                        (org-relay-ics--encode-tuple y m d h mi s zone)))
         (start (if all-day
                    (cons :date (format "%04d-%02d-%02d" y m d))
                  (cons :time start-epoch)))
         (end (org-relay-ics--compute-occ-end
               (org-relay-ics--dt-abs dtstart) h mi s start-epoch zone span-spec)))
    (list :item (org-relay-ics--vevent->item vevent remote-id start end)
          :bounds (org-relay-ics--item-bounds start end local-tz))))

(defun org-relay-ics--coarse-may-overlap-p (dtstart max-dur-secs window-start window-end)
  "Return non-nil when DTSTART with MAX-DUR-SECS may overlap window.
Checks `[WINDOW-START, WINDOW-END)' with `+/- 2'-day coarse UTC bounds
before invoking `encode-time'."
  (let ((c-utc (org-relay-ics--dt-coarse-utc dtstart))
        (margin org-relay-ics--coarse-margin-secs))
    (and (<= (- c-utc margin) window-end)
         (>= (+ c-utc max-dur-secs margin) window-start))))

(defun org-relay-ics--expand-master
    (cal uid master overrides override-date-keys window-start window-end)
  "Expand active recurring MASTER for UID in CAL over `[WINDOW-START, WINDOW-END)'.
Applies O(1) `UNTIL' early-exit, fast-forward when `COUNT' is absent,
`EXDATE' exclusion, and OVERRIDES / OVERRIDE-DATE-KEYS suppression.
Return list of `(:item ITEM :bounds (S . E))'."
  (let* ((dtstart (gethash :dtstart-parsed master))
         (rrule-pv (gethash "RRULE" master))
         (rrule (and rrule-pv (org-relay-ics--parse-rrule (cdr rrule-pv))))
         (freq (and rrule (plist-get rrule :freq)))
         (supported-freq (memq freq '(DAILY WEEKLY MONTHLY YEARLY)))
         (all-day (org-relay-ics--dt-all-day dtstart))
         (coarse-dur (org-relay-ics--coarse-max-dur-secs master dtstart))
         (margin org-relay-ics--coarse-margin-secs)
         (until-dt (and supported-freq (plist-get rrule :until)))
         (until-abs (when until-dt (org-relay-ics--dt-abs until-dt)))
         (until-coarse
          (when until-dt
            (if (and (not all-day) (org-relay-ics--dt-utc-p until-dt))
                (org-relay-ics--dt-coarse-utc until-dt)
              (+ (* (- until-abs org-relay-ics--unix-epoch-abs) 86400) 86399)))))
    ;; O(1) early-exit before resolving IANA timezones or iterating.
    (unless (or (> (- (org-relay-ics--dt-coarse-utc dtstart) margin) window-end)
                (and (not supported-freq)
                     (not (org-relay-ics--coarse-may-overlap-p
                           dtstart coarse-dur window-start window-end)))
                (and until-coarse
                     (< (+ until-coarse coarse-dur margin) window-start)))
      (pcase-let*
          ((local-tz (org-relay-ics--local-zone))
           (zone (unless all-day (org-relay-ics--resolve-dt-zone cal dtstart)))
           (span-spec (org-relay-ics--event-span-spec cal master dtstart zone))
           (sy (org-relay-ics--dt-year dtstart))
           (sm (org-relay-ics--dt-month dtstart))
           (sd (org-relay-ics--dt-day dtstart))
           (h (org-relay-ics--dt-hour dtstart))
           (mi (org-relay-ics--dt-minute dtstart))
           (s (org-relay-ics--dt-second dtstart))
           (dtstart-abs (org-relay-ics--dt-abs dtstart))
           (`(,ex-epochs . ,ex-dates) (org-relay-ics--parse-exdates cal master))
           (results nil))
        (cl-flet ((emit-occ (cand-abs oy om od occ-start-ep)
                    (let* ((local-date (format "%04d%02d%02d" oy om od))
                           (key (if all-day
                                    local-date
                                  (format-time-string
                                   "%Y%m%dT%H%M%SZ"
                                   (seconds-to-time occ-start-ep) t))))
                      (unless (or (gethash key overrides)
                                  (and (not all-day)
                                       (gethash local-date override-date-keys))
                                  (gethash local-date ex-dates)
                                  (and occ-start-ep
                                       (gethash occ-start-ep ex-epochs)))
                        (let* ((start (if all-day
                                          (cons :date (format "%04d-%02d-%02d"
                                                              oy om od))
                                        (cons :time occ-start-ep)))
                               (end (org-relay-ics--compute-occ-end
                                     cand-abs h mi s occ-start-ep zone span-spec))
                               (bounds (org-relay-ics--item-bounds
                                        start end local-tz)))
                          (when (org-relay-ics--overlaps-window-p
                                 (car bounds) (cdr bounds)
                                 window-start window-end)
                            (push (list :item (org-relay-ics--vevent->item
                                               master (concat uid "_" key)
                                               start end)
                                        :bounds bounds)
                                  results)))))))
          (if (not supported-freq)
              (emit-occ dtstart-abs sy sm sd
                        (unless all-day
                          (org-relay-ics--encode-tuple sy sm sd h mi s zone)))
            (let* ((max-dur-days (ceiling (plist-get span-spec :max-secs) 86400))
                   (wkst (plist-get rrule :wkst))
                   (week0-start (- dtstart-abs (mod (- (mod dtstart-abs 7) wkst) 7)))
                   (interval (plist-get rrule :interval))
                   (count (plist-get rrule :count))
                   (until-epoch
                    (when (and until-dt (not all-day))
                      (cond
                       ((org-relay-ics--dt-utc-p until-dt)
                        (org-relay-ics--dt-coarse-utc until-dt))
                       ((org-relay-ics--dt-all-day until-dt)
                        (org-relay-ics--encode-tuple
                         (org-relay-ics--dt-year until-dt)
                         (org-relay-ics--dt-month until-dt)
                         (org-relay-ics--dt-day until-dt)
                         23 59 59 zone))
                       (t (org-relay-ics--encode-dt cal until-dt (or zone :local))))))
                   (w-start-abs (+ org-relay-ics--unix-epoch-abs
                                   (floor window-start 86400)))
                   (w-end-abs (+ org-relay-ics--unix-epoch-abs
                                 (floor window-end 86400)))
                   (target-abs (- w-start-abs max-dur-days 2))
                   (k (if (or count
                              (<= target-abs
                                  (if (eq freq 'WEEKLY) week0-start dtstart-abs)))
                          0
                        (pcase freq
                          ('DAILY (floor (- target-abs dtstart-abs) interval))
                          ('WEEKLY (max 0 (1- (floor (- target-abs week0-start)
                                                     (* interval 7)))))
                          ('MONTHLY
                           (pcase-let ((`(,tm ,_td ,ty)
                                        (calendar-gregorian-from-absolute target-abs)))
                             (max 0 (1- (floor (- (+ (* ty 12) tm)
                                                  (+ (* sy 12) sm))
                                               interval)))))
                          ('YEARLY
                           (max 0 (1- (floor (- (nth 2 (calendar-gregorian-from-absolute
                                                        target-abs))
                                                sy)
                                             interval)))))))
                   (emitted-count 0)
                   (iters 0)
                   (done (and count (<= count 0))))
              (while (and (not done) (< iters org-relay-ics--max-rrule-periods))
                (dolist (cand-abs (org-relay-ics--rrule-period-dates
                                   freq k interval sy sm sd dtstart-abs week0-start
                                   (plist-get rrule :byday)
                                   (plist-get rrule :bymonthday)
                                   (plist-get rrule :bymonth)
                                   (plist-get rrule :bysetpos)))
                  (unless (or done (< cand-abs dtstart-abs))
                    (if (or (and all-day until-abs (> cand-abs until-abs))
                            (and (not all-day) until-abs (> cand-abs (+ until-abs 2)))
                            (> cand-abs (+ w-end-abs 2)))
                        (setq done t)
                      (let* ((near-until (and (not all-day) until-epoch
                                              (>= cand-abs (- until-abs 2))))
                             (near-window (>= (+ cand-abs max-dur-days 2) w-start-abs))
                             (greg (when (or near-until near-window)
                                     (calendar-gregorian-from-absolute cand-abs)))
                             (occ-start-ep
                              (when (and (not all-day) greg)
                                (org-relay-ics--encode-tuple
                                 (nth 2 greg) (nth 0 greg) (nth 1 greg)
                                 h mi s zone))))
                        (if (and (not all-day) until-epoch occ-start-ep
                                 (> occ-start-ep until-epoch))
                            (setq done t)
                          ;; RFC 5545: COUNT counts before EXDATE exclusion.
                          (setq emitted-count (1+ emitted-count))
                          (when near-window
                            (emit-occ cand-abs (nth 2 greg) (nth 0 greg) (nth 1 greg)
                                      occ-start-ep))
                          (when (and count (>= emitted-count count))
                            (setq done t)))))))
                (unless done
                  (let ((period-start-abs
                         (pcase freq
                           ('DAILY (+ dtstart-abs (* k interval)))
                           ('WEEKLY (+ week0-start (* k interval 7)))
                           ('MONTHLY
                            (let ((mi (+ (* sy 12) (1- sm) (* k interval))))
                              (calendar-absolute-from-gregorian
                               (list (1+ (mod mi 12)) 1 (floor mi 12)))))
                           ('YEARLY
                            (calendar-absolute-from-gregorian
                             (list 1 1 (+ sy (* k interval))))))))
                    (when (or (> period-start-abs (+ w-end-abs 2))
                              (and until-abs (> period-start-abs (+ until-abs 2))))
                      (setq done t))))
                (setq k (1+ k) iters (1+ iters))))))
        (nreverse results)))))

(defun org-relay-ics--lookup-id (cal remote-id)
  "Resolve REMOTE-ID in parsed calendar CAL to an `org-relay-item' or `:not-found'.
Checks standalone exact `UID' match first before right-splitting
`<UID>_<YYYYMMDD[THHMMSSZ]>'."
  (let* ((groups (plist-get cal :uid-groups))
         (exact-group (and (stringp remote-id) (gethash remote-id groups))))
    (or
     (cond
      ;; Step 1: exact UID match accepted only when group is standalone & active.
      (exact-group
       (when (and (org-relay-ics--standalone-group-p exact-group)
                  (not (eq (org-relay-ics--vevent-status
                            (plist-get exact-group :master))
                           :cancelled)))
         (plist-get (org-relay-ics--build-single-event
                     cal (plist-get exact-group :master) remote-id)
                    :item)))
      ;; Step 2: right-split <UID>_<key> and check overrides then targeted master window.
      ((and (stringp remote-id)
            (string-match (rx bos (group (+ anychar)) "_"
                              (group (= 8 digit) (opt "T" (= 6 digit) "Z"))
                              eos)
                          remote-id))
       (let* ((uid (match-string 1 remote-id))
              (key (match-string 2 remote-id))
              (group (gethash uid groups))
              (ov (and group (gethash key (plist-get group :overrides))))
              (master (and group (plist-get group :master))))
         (cond
          (ov
           (unless (eq (org-relay-ics--vevent-status ov) :cancelled)
             (plist-get (org-relay-ics--build-single-event cal ov remote-id) :item)))
          ((and master
                (not (eq (org-relay-ics--vevent-status master) :cancelled)))
           (let ((all-day (org-relay-ics--dt-all-day
                           (gethash :dtstart-parsed master)))
                 (key-dt (org-relay-ics--parse-dt key nil)))
             (when (and key-dt (eq all-day (org-relay-ics--dt-all-day key-dt)))
               (let* ((local-tz (org-relay-ics--local-zone))
                      (w-pair (if all-day
                                  (let ((t-abs (org-relay-ics--dt-abs key-dt)))
                                    (cons (org-relay-ics--local-midnight
                                           (1- t-abs) local-tz)
                                          (org-relay-ics--local-midnight
                                           (+ t-abs 2) local-tz)))
                                (let ((t-ep (org-relay-ics--dt-coarse-utc key-dt)))
                                  (cons (- t-ep 86400) (+ t-ep 86400)))))
                      (hit (cl-find-if
                            (lambda (rec)
                              (equal (org-relay-item-remote-id (plist-get rec :item))
                                     remote-id))
                            (org-relay-ics--expand-master
                             cal uid master
                             (plist-get group :overrides)
                             (plist-get group :override-date-keys)
                             (car w-pair) (cdr w-pair)))))
                 (and hit (plist-get hit :item))))))))))
     :not-found)))

(defun org-relay-ics--expand-calendar (cal window-start window-end prior-seen-set)
  "Expand parsed CAL over `[WINDOW-START, WINDOW-END)' with PRIOR-SEEN-SET.
Return `(:items ITEMS :seen SEEN :deleted-ids DELETED-IDS)'."
  (let ((groups (plist-get cal :uid-groups))
        (items nil)
        (seen nil)
        (deleted-ids nil))
    (cl-flet ((collect-single (vevent id)
                (let* ((status (org-relay-ics--vevent-status vevent))
                       (dtstart (gethash :dtstart-parsed vevent))
                       (coarse-dur (org-relay-ics--coarse-max-dur-secs vevent dtstart))
                       (in-seen (and prior-seen-set (gethash id prior-seen-set))))
                  (when (or in-seen
                            (org-relay-ics--coarse-may-overlap-p
                             dtstart coarse-dur window-start window-end))
                    (let* ((built (org-relay-ics--build-single-event cal vevent id))
                           (bounds (plist-get built :bounds))
                           (overlaps (org-relay-ics--overlaps-window-p
                                      (car bounds) (cdr bounds)
                                      window-start window-end)))
                      (if (eq status :cancelled)
                          (when (or overlaps in-seen) (push id deleted-ids))
                        (when overlaps
                          (push (plist-get built :item) items)
                          (push (list id (car bounds) (cdr bounds)) seen))))))))
      (dolist (uid (plist-get cal :uid-order))
        (let* ((group (gethash uid groups))
               (master (plist-get group :master))
               (overrides (plist-get group :overrides)))
          (if (org-relay-ics--standalone-group-p group)
              (collect-single master uid)
            (when (and master
                       (not (eq (org-relay-ics--vevent-status master) :cancelled)))
              (dolist (rec (org-relay-ics--expand-master
                            cal uid master overrides
                            (plist-get group :override-date-keys)
                            window-start window-end))
                (let ((it (plist-get rec :item))
                      (bounds (plist-get rec :bounds)))
                  (push it items)
                  (push (list (org-relay-item-remote-id it)
                              (car bounds) (cdr bounds))
                        seen))))
            (dolist (key (reverse (plist-get group :override-order)))
              (collect-single (gethash key overrides) (concat uid "_" key)))))))
    (list :items (nreverse items)
          :seen (nreverse seen)
          :deleted-ids (delete-dups (nreverse deleted-ids)))))

;;; Section 6: `org-relay-backend' protocol methods

(cl-defmethod org-relay-backend-read-only-p ((_backend org-relay-ics))
  "Return t because `org-relay-ics' is a read-only calendar backend."
  t)

(cl-defmethod org-relay-backend-owned-fields ((_backend org-relay-ics))
  "Return default owned fields for read-only calendar events."
  '(title start end body))

(cl-defmethod org-relay-backend-supported-statuses ((_backend org-relay-ics))
  "Return nil because calendar events map to non-TODO Org headings."
  nil)

(defun org-relay-ics--pull-from-bytes
    (raw-bytes display url-hash days-back days-forward cursor now)
  "Parse RAW-BYTES for DISPLAY and reconcile against CURSOR at NOW.
URL-HASH identifies the feed, while DAYS-BACK and DAYS-FORWARD bound
the rolling window.  Return a `:delta' pull plist."
  (let* ((cal (org-relay-ics--parse-ics raw-bytes display))
         (tz (org-relay-ics--local-zone))
         (dec (decode-time (if (integerp now) (seconds-to-time now) now) tz))
         (today-abs (calendar-absolute-from-gregorian
                     (list (nth 4 dec) (nth 3 dec) (nth 5 dec))))
         (w-start (org-relay-ics--local-midnight (- today-abs days-back) tz))
         (w-end (org-relay-ics--local-midnight (+ today-abs days-forward 1) tz))
         (prior-seen (when (and (listp cursor)
                                (equal (plist-get cursor :url-hash) url-hash)
                                (listp (plist-get cursor :seen)))
                       (plist-get cursor :seen)))
         (prior-seen-set (when prior-seen
                           (let ((ht (make-hash-table :test #'equal)))
                             (dolist (entry prior-seen)
                               (when (and (consp entry) (stringp (car entry)))
                                 (puthash (car entry) t ht)))
                             ht)))
         (expanded (org-relay-ics--expand-calendar
                    cal w-start w-end prior-seen-set))
         (active-items (plist-get expanded :items))
         (deleted-ids (plist-get expanded :deleted-ids))
         (active-set (make-hash-table :test #'equal))
         (deleted-set (make-hash-table :test #'equal))
         (extra-items nil)
         (extra-deleted nil))
    (dolist (it active-items)
      (puthash (org-relay-item-remote-id it) t active-set))
    (dolist (did deleted-ids)
      (puthash did t deleted-set))
    (dolist (entry prior-seen)
      (pcase entry
        (`(,(and (pred stringp) id) ,(and (pred integerp) s) ,(and (pred integerp) e))
         (when (and (not (gethash id active-set))
                    (not (gethash id deleted-set))
                    (org-relay-ics--overlaps-window-p s e w-start w-end))
           (let ((found (org-relay-ics--lookup-id cal id)))
             (if (org-relay-item-p found)
                 (progn (puthash id t active-set) (push found extra-items))
               (puthash id t deleted-set)
               (push id extra-deleted)))))))
    (list :kind :delta
          :items (append active-items (nreverse extra-items))
          :deleted-ids (append deleted-ids (nreverse extra-deleted))
          :next-cursor (list :url-hash url-hash
                             :seen (plist-get expanded :seen)))))

(defun org-relay-ics--pull-from-fetched (backend fetched cursor)
  "Build a `:delta' pull plist for BACKEND from FETCHED and CURSOR."
  (org-relay-ics--pull-from-bytes
   (plist-get fetched :bytes)
   (plist-get fetched :display)
   (plist-get fetched :url-hash)
   (org-relay-ics-days-back backend)
   (org-relay-ics-days-forward backend)
   cursor
   (funcall (org-relay-ics-now-fn backend))))

(defun org-relay-ics--subprocess-load-dirs ()
  "Return deduplicated `load-path' directories for the batch worker, or nil.
Returns nil unless `org-relay-ics-async-parse-in-subprocess' is
enabled, Emacs is interactive (or
`org-relay-ics--force-subprocess-in-tests' is non-nil), the Emacs
executable is available, and `org-relay-model' and `org-relay-ics'
are locatable on `load-path'."
  (when (and org-relay-ics-async-parse-in-subprocess
             (or org-relay-ics--force-subprocess-in-tests (not noninteractive))
             (stringp invocation-name)
             (stringp invocation-directory)
             (file-executable-p
              (expand-file-name invocation-name invocation-directory)))
    (let ((model-lib (locate-library "org-relay-model"))
          (ics-lib (locate-library "org-relay-ics"))
          (backend-lib (locate-library "org-relay-backend")))
      (when (and model-lib ics-lib)
        (delete-dups
         (delq nil
               (list (file-name-directory (expand-file-name model-lib))
                     (and backend-lib
                          (file-name-directory (expand-file-name backend-lib)))
                     (file-name-directory (expand-file-name ics-lib)))))))))

(defun org-relay-ics--write-temp-bytes (bytes)
  "Write unibyte BYTES to a new `0600' temporary file and return its path."
  (let ((path (with-file-modes #o600
                (make-temp-file "org-relay-ics-feed-" nil ".ics"))))
    (condition-case err
        (let ((coding-system-for-write 'no-conversion))
          (with-temp-buffer
            (set-buffer-multibyte nil)
            (insert (org-relay-ics--to-unibyte bytes))
            (with-file-modes #o600
              (write-region (point-min) (point-max) path nil 'silent)))
          (set-file-modes path #o600)
          path)
      (error
       (ignore-errors (delete-file path))
       (signal (car err) (cdr err))))))

(defun org-relay-ics--write-temp-eld (payload)
  "Write Lisp PAYLOAD to a new `0600' temporary `.eld' file and return path."
  (let ((path (with-file-modes #o600
                (make-temp-file "org-relay-ics-req-" nil ".eld"))))
    (condition-case err
        (let ((coding-system-for-write 'utf-8-emacs-unix)
              (print-length nil)
              (print-level nil)
              (print-circle nil))
          (with-temp-buffer
            (prin1 payload (current-buffer))
            (insert "\n")
            (with-file-modes #o600
              (write-region (point-min) (point-max) path nil 'silent)))
          (set-file-modes path #o600)
          path)
      (error
       (ignore-errors (delete-file path))
       (signal (car err) (cdr err))))))

(defun org-relay-ics--cleanup-all-workers ()
  "Terminate live parse worker subprocesses and remove owned temp files."
  (let ((workers org-relay-ics--active-workers))
    (setq org-relay-ics--active-workers nil)
    (remove-hook 'kill-emacs-hook #'org-relay-ics--cleanup-all-workers)
    (dolist (fn workers)
      (ignore-errors (funcall fn)))))

(defun org-relay-ics--worker-pull-file (req-file)
  "Execute batch ICS pull described in REQ-FILE and print envelope to stdout.
Binds `org-relay-ics--timezone', `utf-8-emacs-unix' output coding,
and unbounded printer settings.  Writes `(:ok RESULT)' or
`(:error SYM DATA)' to standard output."
  (let ((coding-system-for-write 'utf-8-emacs-unix)
        (print-length nil)
        (print-level nil)
        (print-circle nil)
        (envelope nil))
    (setq envelope
          (condition-case err
              (let* ((req (let ((coding-system-for-read 'utf-8-emacs-unix))
                            (with-temp-buffer
                              (insert-file-contents req-file)
                              (goto-char (point-min))
                              (read (current-buffer)))))
                     (ics-file (plist-get req :ics-file))
                     (display (or (plist-get req :display) "<ics>"))
                     (url-hash (plist-get req :url-hash))
                     (days-back (plist-get req :days-back))
                     (days-forward (plist-get req :days-forward))
                     (cursor (plist-get req :cursor))
                     (now (plist-get req :now))
                     (org-relay-ics--timezone (plist-get req :timezone))
                     (raw-bytes
                      (org-relay-ics--read-local-file ics-file display)))
                (list :ok
                      (org-relay-ics--pull-from-bytes
                       raw-bytes display url-hash days-back days-forward
                       cursor now)))
            (error
             (list :error (car err) (cdr err)))))
    (prin1 envelope)
    (terpri)))

(defun org-relay-ics--dispatch-worker-output
    (proc-status exit-status output display on-success on-error)
  "Decode worker stdout OUTPUT for DISPLAY and call ON-SUCCESS or ON-ERROR.
PROC-STATUS and EXIT-STATUS are the finished worker process status."
  (if (not (and (eq proc-status 'exit) (eql exit-status 0)))
      (funcall on-error
               (list 'org-relay-source-error
                     (format "ICS parse worker failed (%s %s) for %s"
                             proc-status exit-status display)
                     :reason :subprocess-error
                     :target display))
    (let ((parsed nil)
          (read-ok nil))
      (condition-case nil
          (when (and (stringp output) (not (string-blank-p output)))
            (setq parsed (car (read-from-string output))
                  read-ok t))
        (error nil))
      (if (not read-ok)
          (funcall on-error
                   (list 'org-relay-source-error
                         (format "ICS parse worker returned unreadable output for %s"
                                 display)
                         :reason :subprocess-error
                         :target display))
        (pcase parsed
          (`(:ok ,res)
           (funcall on-success res))
          (`(:error ,(and (pred symbolp) sym) ,data)
           (funcall on-error (cons sym (if (listp data) data (list data)))))
          (_
           (funcall on-error
                    (list 'org-relay-source-error
                          (format "ICS parse worker returned invalid envelope for %s"
                                  display)
                          :reason :subprocess-error
                          :target display))))))))

(defun org-relay-ics--parse-in-subprocess
    (ics-file own-ics-file-p display url-hash days-back days-forward
              cursor now-epoch timezone load-dirs on-success on-error)
  "Parse ICS-FILE in a batch Emacs worker and report to ON-SUCCESS or ON-ERROR.
Deletes ICS-FILE on cleanup only when OWN-ICS-FILE-P is non-nil.
DISPLAY, URL-HASH, DAYS-BACK, DAYS-FORWARD, CURSOR, NOW-EPOCH,
TIMEZONE, and LOAD-DIRS configure the worker request.  Return a
zero-argument cancel thunk or nil."
  (let ((req-file nil)
        (stdout-buf nil)
        (stderr-buf nil)
        (stderr-proc nil)
        (proc nil)
        (timer nil)
        (finished nil)
        (cleanup nil))
    (setq cleanup
          (lambda ()
            (unless finished
              (setq finished t)
              (setq org-relay-ics--active-workers
                    (delq cleanup org-relay-ics--active-workers))
              (unless org-relay-ics--active-workers
                (remove-hook 'kill-emacs-hook #'org-relay-ics--cleanup-all-workers))
              (when timer
                (let ((tm timer))
                  (setq timer nil)
                  (ignore-errors (cancel-timer tm))))
              (when proc
                (let ((p proc))
                  (setq proc nil)
                  (ignore-errors (set-process-sentinel p #'ignore))
                  (when (process-live-p p)
                    (ignore-errors (delete-process p)))))
              (when stderr-proc
                (let ((sp stderr-proc))
                  (setq stderr-proc nil)
                  (ignore-errors (set-process-sentinel sp #'ignore))
                  (when (process-live-p sp)
                    (ignore-errors (delete-process sp)))))
              (when (and stdout-buf (buffer-live-p stdout-buf))
                (let (kill-buffer-query-functions)
                  (ignore-errors (kill-buffer stdout-buf))))
              (setq stdout-buf nil)
              (when (and stderr-buf (buffer-live-p stderr-buf))
                (let (kill-buffer-query-functions)
                  (ignore-errors (kill-buffer stderr-buf))))
              (setq stderr-buf nil)
              (when (and req-file (file-exists-p req-file))
                (ignore-errors (delete-file req-file)))
              (setq req-file nil)
              (when (and own-ics-file-p ics-file (file-exists-p ics-file))
                (ignore-errors (delete-file ics-file)))
              (setq ics-file nil))))
    (condition-case err
        (let* ((emacs-bin (expand-file-name invocation-name invocation-directory))
               (payload (list :ics-file ics-file
                              :display display
                              :url-hash url-hash
                              :days-back days-back
                              :days-forward days-forward
                              :cursor cursor
                              :timezone timezone
                              :now now-epoch)))
          (setq req-file (org-relay-ics--write-temp-eld payload)
                stdout-buf (generate-new-buffer " *org-relay-ics-worker*" t)
                stderr-buf (generate-new-buffer " *org-relay-ics-worker-stderr*" t)
                stderr-proc (make-pipe-process
                             :name "org-relay-ics-worker-stderr"
                             :buffer stderr-buf
                             :coding 'utf-8-emacs-unix
                             :noquery t
                             :sentinel #'ignore))
          (let ((cmd (append (list emacs-bin "--batch" "-Q")
                             (cl-mapcan (lambda (dir) (list "-L" dir)) load-dirs)
                             (list "-l" "org-relay-ics"
                                   "--eval"
                                   "(org-relay-ics--worker-pull-file (pop command-line-args-left))"
                                   req-file)))
                (default-directory temporary-file-directory))
            (push cleanup org-relay-ics--active-workers)
            (add-hook 'kill-emacs-hook #'org-relay-ics--cleanup-all-workers)
            (setq proc
                  (make-process
                   :name "org-relay-ics-worker"
                   :buffer stdout-buf
                   :command cmd
                   :coding 'utf-8-emacs-unix
                   :connection-type 'pipe
                   :noquery t
                   :stderr stderr-proc
                   :sentinel
                   (lambda (p _event)
                     (when (and (not finished)
                                (not (process-live-p p)))
                       (let ((exit-status (process-exit-status p))
                             (proc-status (process-status p))
                             (output (when (and stdout-buf
                                                (buffer-live-p stdout-buf))
                                       (with-current-buffer stdout-buf
                                         (buffer-string)))))
                         (funcall cleanup)
                         (org-relay-ics--dispatch-worker-output
                          proc-status exit-status output display
                          on-success on-error))))))
            (unless finished
              (setq timer
                    (run-at-time
                     org-relay-ics--subprocess-timeout nil
                     (lambda ()
                       (unless finished
                         (funcall cleanup)
                         (funcall
                          on-error
                          (list 'org-relay-source-error
                                (format "ICS parse worker timed out after %ss for %s"
                                        org-relay-ics--subprocess-timeout display)
                                :reason :timeout
                                :target display)))))))
            (unless finished
              cleanup)))
      (error
       (ignore err)
       (funcall cleanup)
       (funcall on-error
                (list 'org-relay-source-error
                      (format "Failed to start ICS parse worker for %s" display)
                      :reason :subprocess-error
                      :target display))
       nil))))

(cl-defmethod org-relay-backend-pull ((backend org-relay-ics) cursor)
  "Pull calendar occurrences for BACKEND within its rolling window.
Reconciles vanished in-window IDs from CURSOR in RAM with zero extra
HTTP requests and returns a `:delta' pull plist."
  (org-relay-ics--pull-from-fetched
   backend (org-relay-ics--fetch-raw backend) cursor))

(cl-defmethod org-relay-backend-pull-async
    ((backend org-relay-ics) cursor on-success on-error)
  "Asynchronously pull calendar occurrences for BACKEND using CURSOR.
Invokes ON-SUCCESS with the `:delta' pull plist or ON-ERROR with
error data.  Offloads ICS parsing to a batch Emacs worker when
`org-relay-ics-async-parse-in-subprocess' is enabled and libraries
are locatable, falling back cleanly to in-process parsing.  Return a
zero-argument cancel thunk or nil."
  (let ((cancelled nil)
        (active-cancel nil)
        (target nil)
        (target-ok nil))
    (condition-case err
        (setq target (org-relay-ics--resolve-target backend)
              target-ok t)
      (error (funcall on-error err)))
    (when target-ok
      (let* ((kind (plist-get target :kind))
             (display (plist-get target :display))
             (url-hash (secure-hash 'sha256 (plist-get target :canonical)))
             (days-back (org-relay-ics-days-back backend))
             (days-forward (org-relay-ics-days-forward backend))
             (timezone org-relay-ics--timezone)
             (load-dirs (org-relay-ics--subprocess-load-dirs)))
        (cl-flet
            ((finish-in-process (raw-bytes)
               (unless cancelled
                 (let ((res nil)
                       (ok nil))
                   (condition-case err
                       (setq res (org-relay-ics--pull-from-fetched
                                  backend
                                  (list :bytes raw-bytes
                                        :url-hash url-hash
                                        :display display)
                                  cursor)
                             ok t)
                     (error (funcall on-error err)))
                   (when (and ok (not cancelled))
                     (funcall on-success res)))))
             (launch-subprocess (ics-file own-ics-file-p)
               (unless cancelled
                 (let ((now-epoch nil)
                       (now-ok nil))
                   (condition-case err
                       (setq now-epoch (time-convert
                                        (funcall (org-relay-ics-now-fn backend))
                                        'integer)
                             now-ok t)
                     (error
                      (when (and own-ics-file-p ics-file (file-exists-p ics-file))
                        (ignore-errors (delete-file ics-file)))
                      (funcall on-error err)))
                   (when (and now-ok (not cancelled))
                     (let* ((parse-done nil)
                            (parse-c
                             (org-relay-ics--parse-in-subprocess
                              ics-file own-ics-file-p display url-hash
                              days-back days-forward cursor now-epoch timezone
                              load-dirs
                              (lambda (res)
                                (unless (or cancelled parse-done)
                                  (setq parse-done t
                                        active-cancel nil)
                                  (funcall on-success res)))
                              (lambda (err)
                                (unless (or cancelled parse-done)
                                  (setq parse-done t
                                        active-cancel nil)
                                  (funcall on-error err))))))
                       (cond
                        ((and cancelled (functionp parse-c))
                         (funcall parse-c))
                        ((and (not cancelled) (not parse-done))
                         (setq active-cancel parse-c)))))))))
          (pcase kind
            (:file
             (let ((path (plist-get target :path)))
               (if load-dirs
                   (launch-subprocess path nil)
                 (let ((raw-bytes nil)
                       (read-ok nil))
                   (condition-case err
                       (setq raw-bytes (org-relay-ics--read-local-file path display)
                             read-ok t)
                     (error (funcall on-error err)))
                   (when read-ok
                     (finish-in-process raw-bytes))))))
            (:http
             (let ((headers nil)
                   (hdr-ok nil))
               (condition-case err
                   (setq headers (org-relay-ics--resolve-headers backend display)
                         hdr-ok t)
                 (error (funcall on-error err)))
               (when hdr-ok
                 (let* ((http-done nil)
                        (http-c
                         (org-relay-ics--http-dispatch-async
                          backend (plist-get target :url) headers
                          (lambda (resp)
                            (unless (or cancelled http-done)
                              (setq http-done t
                                    active-cancel nil)
                              (let ((raw-bytes nil)
                                    (resp-ok nil))
                                (condition-case err
                                    (setq raw-bytes
                                          (org-relay-ics--classify-http-response
                                           resp display)
                                          resp-ok t)
                                  (error (funcall on-error err)))
                                (when (and resp-ok (not cancelled))
                                  (if load-dirs
                                      (let ((temp-ics nil)
                                            (write-ok nil))
                                        (condition-case err
                                            (setq temp-ics
                                                  (org-relay-ics--write-temp-bytes
                                                   raw-bytes)
                                                  write-ok t)
                                          (error
                                           (ignore err)
                                           (funcall
                                            on-error
                                            (list 'org-relay-source-error
                                                  (format "Failed to stage ICS payload for %s"
                                                          display)
                                                  :reason :subprocess-error
                                                  :target display))))
                                        (when write-ok
                                          (launch-subprocess temp-ics t)))
                                    (finish-in-process raw-bytes))))))
                          (lambda (err)
                            (unless (or cancelled http-done)
                              (setq http-done t
                                    active-cancel nil)
                              (funcall on-error err))))))
                   (cond
                    ((and cancelled (functionp http-c))
                     (funcall http-c))
                    ((and (not cancelled) (not http-done))
                     (setq active-cancel http-c))))))))))
      (lambda ()
        (unless cancelled
          (setq cancelled t)
          (let ((c active-cancel))
            (setq active-cancel nil)
            (when (functionp c)
              (funcall c))))))))

(cl-defmethod org-relay-backend-get ((backend org-relay-ics) remote-id)
  "Fetch BACKEND's feed once and resolve REMOTE-ID (even outside window)."
  (let* ((fetched (org-relay-ics--fetch-raw backend))
         (cal (org-relay-ics--parse-ics (plist-get fetched :bytes)
                                        (plist-get fetched :display))))
    (org-relay-ics--lookup-id cal remote-id)))

(provide 'org-relay-ics)

;;; org-relay-ics.el ends here
