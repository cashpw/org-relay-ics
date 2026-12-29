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

(defvar org-relay-ics--timezone nil
  "Timezone override for local window bounds and floating timestamps.
When nil, Emacs's current local timezone is used.  Bind dynamically
in tests for deterministic behavior.")

(defconst org-relay-ics--unix-epoch-abs 719163
  "Calendar absolute day number of 1970-01-01.")

(defconst org-relay-ics--http-timeout 30
  "HTTP timeout in seconds passed to `plz'.")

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
  (let ((ht (make-hash-table :test #'equal)))
    (dolist (name '("utc" "z" "gmt" "gmt+0" "gmt-0" "gmt0" "uct"
                    "universal" "zulu" "greenwich" "etc/utc" "etc/gmt"
                    "etc/gmt+0" "etc/gmt-0" "etc/gmt0" "etc/uct"
                    "etc/universal" "etc/zulu" "etc/greenwich"))
      (puthash name t ht))
    ht)
  "Downcased timezone names normalized directly to UTC.")

(defconst org-relay-ics--windows-tz-table
  (let ((ht (make-hash-table :test #'equal)))
    (pcase-dolist
        (`(,win . ,iana)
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
           ("Line Islands Standard Time" . "Pacific/Kiritimati")))
      (puthash (downcase win) iana ht))
    ht)
  "CLDR mapping from downcased Windows timezone names to IANA zones.")

(defvar org-relay-ics--tz-valid-cache (make-hash-table :test #'equal)
  "Memoized cache of OS timezone database validation probes.")

(defconst org-relay-ics--dow-alist
  '(("SU" . 0) ("MO" . 1) ("TU" . 2) ("WE" . 3)
    ("TH" . 4) ("FR" . 5) ("SA" . 6))
  "Alist mapping RFC 5545 weekday tokens to `calendar-day-of-week' integers.")

(defconst org-relay-ics--scheme-regexp
  (rx bos (group alpha (* (in alnum "+.-"))) "://")
  "Regexp matching a URL scheme prefix.")

(defconst org-relay-ics--duration-regexp
  (rx bos
      (group (opt (in "+-")))
      "P"
      (or (seq (group (+ digit)) "W")
          (seq (opt (group (+ digit)) "D")
               (opt "T"
                    (opt (group (+ digit)) "H")
                    (opt (group (+ digit)) "M")
                    (opt (group (+ digit)) "S"))))
      eos)
  "Regexp matching RFC 5545 DURATION values.")

(defconst org-relay-ics--date-only-regexp
  (rx bos (group (= 4 digit)) (group (= 2 digit)) (group (= 2 digit)) eos)
  "Regexp matching RFC 5545 YYYYMMDD date values.")

(defconst org-relay-ics--datetime-regexp
  (rx bos
      (group (= 4 digit)) (group (= 2 digit)) (group (= 2 digit))
      (in "Tt")
      (group (= 2 digit)) (group (= 2 digit)) (group (= 2 digit))
      (group (opt (in "Zz")))
      eos)
  "Regexp matching RFC 5545 YYYYMMDDTHHMMSS[Z] datetime values.")

(defconst org-relay-ics--tzoffset-regexp
  (rx bos (group (in "+-"))
      (group (= 2 digit)) (group (= 2 digit))
      (opt (group (= 2 digit)))
      eos)
  "Regexp matching RFC 5545 TZOFFSETTO values.")

(defconst org-relay-ics--byday-regexp
  (rx bos (group (opt (opt (in "+-")) (+ digit)))
      (group (or "SU" "MO" "TU" "WE" "TH" "FR" "SA"))
      eos)
  "Regexp matching one RFC 5545 BYDAY token.")

(defconst org-relay-ics--remote-id-split-regexp
  (rx bos (group (+ anychar)) "_"
      (group (= 8 digit) (opt "T" (= 6 digit) "Z"))
      eos)
  "Regexp right-splitting a recurring `remote-id' into UID and key.")

(cl-defstruct (org-relay-ics
               (:constructor org-relay-ics--make)
               (:copier nil))
  "Read-only ICS calendar backend struct for `org-relay'."
  url
  headers
  days-back
  days-forward
  http-fn
  now-fn)

(cl-defun org-relay-ics-create
    (&key url
          headers
          (days-back 7)
          (days-forward 30)
          (http-fn #'org-relay-ics--plz-request)
          (now-fn #'current-time))
  "Create a read-only `org-relay-ics' backend.
URL is a non-empty string or zero-argument function returning a feed
URL (`https://', `http://', `webcal://', `webcals://', `file://') or
local filesystem path.  HEADERS is an optional alist of HTTP header
string pairs or zero-argument function returning one.  DAYS-BACK and
DAYS-FORWARD are non-negative integers defining the rolling sync
window around now (defaults 7 and 30).  HTTP-FN overrides the HTTP
transport adapter for testing.  NOW-FN overrides `current-time'."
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
  (unless (functionp now-fn)
    (error "Option `:now-fn' must be a function"))
  (org-relay-ics--make
   :url url
   :headers headers
   :days-back days-back
   :days-forward days-forward
   :http-fn http-fn
   :now-fn now-fn))

;;; Section 2: URL normalization, secret redaction, and transport

(defun org-relay-ics--redact-url (url)
  "Format HTTP URL keeping only scheme, host, and non-default port.
Never includes userinfo, path, or query string."
  (let* ((parsed (ignore-errors (url-generic-parse-url url)))
         (scheme (and parsed (url-type parsed)))
         (host (and parsed (url-host parsed)))
         (port (and parsed (url-portspec parsed))))
    (if (and (stringp scheme) (stringp host) (not (string-empty-p host)))
        (let ((default-port (cond ((string= scheme "http") 80)
                                  ((string= scheme "https") 443))))
          (if (and (integerp port) (not (eql port default-port)))
              (format "%s://%s:%d" scheme host port)
            (format "%s://%s" scheme host)))
      "<redacted-url>")))

(defun org-relay-ics--decode-file-url-path (raw-path)
  "Unhex and decode `file://' RAW-PATH using the local filename coding system."
  (let* ((bytes (if (multibyte-string-p raw-path)
                    (encode-coding-string raw-path 'utf-8)
                  raw-path))
         (unhexed (url-unhex-string bytes)))
    (decode-coding-string unhexed (or file-name-coding-system 'utf-8))))

(defun org-relay-ics--resolve-target (backend)
  "Evaluate and validate `:url' on BACKEND into a target plist.
Return `(:kind :http :url URL :canonical URL :display DISPLAY)' or
`(:kind :file :path PATH :canonical PATH :display DISPLAY)'.  Signal
`org-relay-source-error' with `:reason :invalid-url' on invalid URLs."
  (let* ((raw-spec (org-relay-ics-url backend))
         (raw (if (functionp raw-spec) (funcall raw-spec) raw-spec)))
    (unless (and (stringp raw) (not (string-blank-p raw)))
      (signal 'org-relay-source-error
              (list "ICS source URL is missing or empty"
                    :reason :invalid-url)))
    (let ((trimmed (string-trim raw))
          (case-fold-search t))
      (cond
       ((string-match org-relay-ics--scheme-regexp trimmed)
        (let ((scheme (downcase (match-string 1 trimmed)))
              (rest (substring trimmed (match-end 0))))
          (pcase scheme
            ((or "http" "https" "webcal" "webcals")
             (when (string-match-p "[\r\n\"]" trimmed)
               (signal 'org-relay-source-error
                       (list "ICS URL contains forbidden characters"
                             :reason :invalid-url)))
             (let* ((norm-scheme (if (string= scheme "http") "http" "https"))
                    (norm-url (concat norm-scheme "://" rest))
                    (parsed (ignore-errors (url-generic-parse-url norm-url)))
                    (host (and parsed (url-host parsed))))
               (unless (and (stringp host) (not (string-empty-p host)))
                 (signal 'org-relay-source-error
                         (list "ICS URL is missing a valid host"
                               :reason :invalid-url)))
               (list :kind :http
                     :url norm-url
                     :canonical norm-url
                     :display (org-relay-ics--redact-url norm-url))))
            ("file"
             (when (string-match-p "[\r\n]" trimmed)
               (signal 'org-relay-source-error
                       (list "ICS file URL contains newline characters"
                             :reason :invalid-url)))
             (let* ((slash-pos (string-search "/" rest))
                    (host (and slash-pos (downcase (substring rest 0 slash-pos))))
                    (raw-path (and slash-pos (substring rest slash-pos))))
               (unless (and raw-path (member host '("" "localhost")))
                 (signal 'org-relay-source-error
                         (list "ICS `file://' URL must target localhost or empty host"
                               :reason :invalid-url)))
               (let ((expanded (expand-file-name
                                (org-relay-ics--decode-file-url-path raw-path))))
                 (list :kind :file
                       :path expanded
                       :canonical expanded
                       :display (file-name-nondirectory expanded)))))
            (_
             (signal 'org-relay-source-error
                     (list (format "Unsupported ICS URL scheme: %s" scheme)
                           :reason :invalid-url))))))
       (t
        (when (string-match-p "[\r\n]" trimmed)
          (signal 'org-relay-source-error
                  (list "ICS file path contains newline characters"
                        :reason :invalid-url)))
        (let ((expanded (expand-file-name trimmed)))
          (list :kind :file
                :path expanded
                :canonical expanded
                :display (file-name-nondirectory expanded))))))))

(defun org-relay-ics--resolve-headers (backend)
  "Evaluate and validate `:headers' on BACKEND.
Signal `org-relay-source-error' with `:reason :invalid-headers' on
malformed entries or forbidden control characters."
  (let* ((raw-spec (org-relay-ics-headers backend))
         (headers (if (functionp raw-spec) (funcall raw-spec) raw-spec)))
    (when headers
      (unless (proper-list-p headers)
        (signal 'org-relay-source-error
                (list "ICS `:headers' must be a list of (NAME . VALUE) pairs"
                      :reason :invalid-headers)))
      (dolist (pair headers)
        (unless (and (consp pair)
                     (stringp (car pair))
                     (not (string-blank-p (car pair)))
                     (not (string-match-p "[\r\n:]" (car pair)))
                     (stringp (cdr pair))
                     (not (string-match-p "[\r\n]" (cdr pair))))
          (signal 'org-relay-source-error
                  (list "ICS `:headers' contains an invalid header pair"
                        :reason :invalid-headers)))))
    headers))

(defun org-relay-ics--to-unibyte (raw)
  "Normalize RAW body string into a unibyte string of raw bytes."
  (cond
   ((null raw) "")
   ((not (multibyte-string-p raw)) raw)
   ((string-match-p "[\200-\377]" raw)
    (encode-coding-string raw 'no-conversion))
   (t (encode-coding-string raw 'utf-8-unix))))

(defun org-relay-ics--plz-request (url headers)
  "Fetch URL with optional HEADERS synchronously via lazy-loaded `plz'.
Return `(:status INT :body UNIBYTE-STRING)' or signal a sanitized
`org-relay-source-error' never exposing secret URL paths or headers."
  (unless (or (fboundp 'plz) (require 'plz nil t))
    (signal 'org-relay-source-error
            (list "Package `plz' is required for `org-relay-ics' HTTP feeds"
                  :reason :missing-dependency)))
  (let ((display (org-relay-ics--redact-url url))
        (args (append (when headers (list :headers headers))
                      (list :as 'response
                            :decode nil
                            :timeout org-relay-ics--http-timeout
                            :then 'sync))))
    (let ((resp
           (condition-case err
               (apply #'plz 'get url args)
             (plz-error
              (let ((err-obj (cl-find-if #'plz-error-p (cdr err))))
                (or (and err-obj (plz-error-response err-obj))
                    (let* ((curl-err (and err-obj (plz-error-curl-error err-obj)))
                           (code (and (consp curl-err) (integerp (car curl-err))
                                      (car curl-err)))
                           (desc (and code (stringp (cdr curl-err))
                                      (cdr curl-err)))
                           (detail (if code
                                       (if desc
                                           (format "curl error %d: %s" code desc)
                                         (format "curl error %d" code))
                                     "HTTP transport failure")))
                      (signal 'org-relay-source-error
                              (list (format "ICS HTTP transport error for %s: %s"
                                            display detail)
                                    :reason :transport
                                    :target display
                                    :curl-error (when code (cons code desc))))))))
             (error
              (ignore err)
              (signal 'org-relay-source-error
                      (list (format "ICS HTTP transport error for %s: transport failed"
                                    display)
                            :reason :transport
                            :target display))))))
      (list :status (plz-response-status resp)
            :body (org-relay-ics--to-unibyte (plz-response-body resp))))))

(defun org-relay-ics--read-local-file (path display)
  "Read local `.ics' file at PATH literally as unibyte bytes.
DISPLAY is the sanitized basename used in errors."
  (condition-case nil
      (with-temp-buffer
        (set-buffer-multibyte nil)
        (insert-file-contents-literally path)
        (buffer-string))
    (file-error
     (signal 'org-relay-source-error
             (list (format "Cannot read local ICS file: %s" display)
                   :reason :file-error
                   :target display)))))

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
             (let* ((headers (org-relay-ics--resolve-headers backend))
                    (resp (funcall (org-relay-ics-http-fn backend)
                                   (plist-get target :url)
                                   headers))
                    (status (and (listp resp) (plist-get resp :status)))
                    (body (and (listp resp) (plist-get resp :body))))
               (cond
                ((and (integerp status) (<= 200 status 299))
                 (or body ""))
                ((integerp status)
                 (let ((reason
                        (cond
                         ((memq status '(401 403)) :auth)
                         ((memq status '(404 410)) :not-found)
                         ((= status 429) :rate-limited)
                         ((<= 500 status 599) :server-error)
                         (t :http-error))))
                   (signal 'org-relay-source-error
                           (list (format "ICS HTTP error %d for %s" status display)
                                 :reason reason
                                 :status status
                                 :target display))))
                (t
                 (signal 'org-relay-source-error
                         (list (format "Invalid HTTP response for %s" display)
                               :reason :transport
                               :target display)))))))))
    (list :bytes (org-relay-ics--to-unibyte raw-body)
          :url-hash url-hash
          :display display)))

;;; Section 3: Binary-safe unfolding and RFC 5545 parser

(defun org-relay-ics--unescape-text (str)
  "Single-pass RFC 5545 TEXT unescaper for STR."
  (if (or (null str) (not (string-search "\\" str)))
      str
    (let ((len (length str))
          (i 0)
          (chunks nil)
          (seg-start 0))
      (while (< i len)
        (if (and (eq (aref str i) ?\\) (< (1+ i) len))
            (let* ((next (aref str (1+ i)))
                   (rep (pcase next
                          ((or ?n ?N) "\n")
                          (?, ",")
                          (?\; ";")
                          (?\\ "\\")
                          (_ nil))))
              (if rep
                  (progn
                    (when (> i seg-start)
                      (push (substring str seg-start i) chunks))
                    (push rep chunks)
                    (setq i (+ i 2)
                          seg-start i))
                (setq i (+ i 2))))
          (setq i (1+ i))))
      (when (> len seg-start)
        (push (substring str seg-start len) chunks))
      (apply #'concat (nreverse chunks)))))

(defun org-relay-ics--split-categories (str)
  "Split RFC 5545 `CATEGORIES' value STR on unescaped commas and unescape."
  (when (and (stringp str) (not (string-empty-p str)))
    (let ((len (length str))
          (i 0)
          (cur nil)
          (out nil))
      (cl-flet ((flush ()
                  (let* ((raw (apply #'concat (nreverse cur)))
                         (clean (string-trim
                                 (replace-regexp-in-string "[\r\n]+" " " raw))))
                    (unless (string-empty-p clean)
                      (push clean out)))
                  (setq cur nil)))
        (while (< i len)
          (let ((ch (aref str i)))
            (cond
             ((and (eq ch ?\\) (< (1+ i) len))
              (let ((next (aref str (1+ i))))
                (push (pcase next
                        ((or ?n ?N) "\n")
                        (?, ",")
                        (?\; ";")
                        (?\\ "\\")
                        (_ (string ?\\ next)))
                      cur)
                (setq i (+ i 2))))
             ((eq ch ?,)
              (flush)
              (setq i (1+ i)))
             (t
              (let ((start i))
                (while (and (< i len)
                            (not (eq (aref str i) ?\\))
                            (not (eq (aref str i) ?,)))
                  (setq i (1+ i)))
                (push (substring str start i) cur))))))
        (flush))
      (nreverse out))))

(defun org-relay-ics--sanitize-single-line (str replacement)
  "Replace newline runs in STR with REPLACEMENT and trim, returning nil if empty."
  (when (stringp str)
    (let ((clean (string-trim (replace-regexp-in-string "[\r\n]+" replacement str))))
      (unless (string-empty-p clean)
        clean))))

(defun org-relay-ics--parse-params-and-value (eol)
  "Parse RFC 5545 parameters and value from point up to EOL.
Point must sit at `;' or `:'.  Return `(PARAMS . VALUE)' or nil if
no unquoted `:' is found before EOL."
  (let ((params nil)
        (bad nil))
    (while (and (not bad) (< (point) eol) (eq (char-after) ?\;))
      (forward-char 1)
      (let ((pstart (point)))
        (skip-chars-forward "^=;:" eol)
        (let ((pname (upcase (buffer-substring-no-properties pstart (point)))))
          (if (and (< (point) eol) (eq (char-after) ?=))
              (progn
                (forward-char 1)
                (let ((in-quote nil)
                      (seg-start (point))
                      (parts nil)
                      (done nil))
                  (while (and (not done) (< (point) eol))
                    (let ((ch (char-after)))
                      (cond
                       ((eq ch ?\")
                        (when (> (point) seg-start)
                          (push (buffer-substring-no-properties seg-start (point))
                                parts))
                        (setq in-quote (not in-quote))
                        (forward-char 1)
                        (setq seg-start (point)))
                       ((and (not in-quote) (or (eq ch ?\;) (eq ch ?:)))
                        (setq done t))
                       (t
                        (forward-char 1)))))
                  (when (> (point) seg-start)
                    (push (buffer-substring-no-properties seg-start (point))
                          parts))
                  (if in-quote
                      (setq bad t)
                    (unless (string-empty-p pname)
                      (push (cons pname (apply #'concat (nreverse parts)))
                            params)))))
            ;; Skip malformed parameter lacking `='.
            (when (and (< (point) eol) (not (memq (char-after) '(?\; ?:))))
              (skip-chars-forward "^;:" eol))))))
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
      (while (search-forward "\r\n" nil t)
        (replace-match "\n" t t))
      (goto-char (point-min))
      (while (search-forward "\r" nil t)
        (replace-match "\n" t t))
      (goto-char (point-min))
      (while (not (eobp))
        (let ((bol (point))
              (eol (line-end-position)))
          (when (> eol bol)
            (skip-chars-forward "^;:" eol)
            (when (< (point) eol)
              (let ((name (upcase (buffer-substring-no-properties bol (point)))))
                (cond
                 ((string= name "BEGIN")
                  (when-let* ((pv (org-relay-ics--parse-params-and-value eol)))
                    (let ((comp (upcase (string-trim (cdr pv)))))
                      (push comp stack)
                      (cond
                       ((and (string= comp "VEVENT")
                             (equal (cadr stack) "VCALENDAR"))
                        (setq cur-vevent (make-hash-table :test #'equal)))
                       ((and (string= comp "VTIMEZONE")
                             (equal (cadr stack) "VCALENDAR"))
                        (setq cur-vtz (list :tzid nil
                                            :x-lic-location nil
                                            :standards nil)))
                       ((and (string= comp "STANDARD")
                             (equal (cadr stack) "VTIMEZONE")
                             cur-vtz)
                        (setq cur-std (list :dtstart "" :tzoffsetto nil)))))))
                 ((string= name "END")
                  (when-let* ((pv (org-relay-ics--parse-params-and-value eol)))
                    (let ((comp (upcase (string-trim (cdr pv)))))
                      (cond
                       ((equal (car stack) comp)
                        (pop stack)
                        (cond
                         ((and (string= comp "VEVENT") cur-vevent
                               (equal (car stack) "VCALENDAR"))
                          (push cur-vevent events)
                          (setq cur-vevent nil))
                         ((and (string= comp "STANDARD") cur-std cur-vtz
                               (equal (car stack) "VTIMEZONE"))
                          (when (plist-get cur-std :tzoffsetto)
                            (push cur-std (plist-get cur-vtz :standards)))
                          (setq cur-std nil))
                         ((and (string= comp "VTIMEZONE") cur-vtz
                               (equal (car stack) "VCALENDAR"))
                          (when-let* ((tzid (plist-get cur-vtz :tzid)))
                            (puthash tzid cur-vtz vtimezones)
                            (when (string-match "\\`/[^/]+/[^/]+/\\(.+\\)\\'" tzid)
                              (puthash (match-string 1 tzid) cur-vtz vtimezones)))
                          (setq cur-vtz nil
                                cur-std nil))
                         ((string= comp "VCALENDAR")
                          (setq closed-vcals (1+ closed-vcals)
                                cur-vevent nil
                                cur-vtz nil
                                cur-std nil))))
                       ((and (string= comp "VCALENDAR")
                             (member "VCALENDAR" stack))
                        (while (and stack (not (string= (car stack) "VCALENDAR")))
                          (pop stack))
                        (when (equal (car stack) "VCALENDAR")
                          (pop stack)
                          (setq closed-vcals (1+ closed-vcals)))
                        (setq cur-vevent nil
                              cur-vtz nil
                              cur-std nil))))))
                 ;; Consumed VEVENT properties (strictly direct child of VCALENDAR).
                 ((and cur-vevent
                       (equal (car stack) "VEVENT")
                       (equal (cadr stack) "VCALENDAR")
                       (gethash name org-relay-ics--vevent-props))
                  (when-let* ((pv (org-relay-ics--parse-params-and-value eol)))
                    (if (member name '("EXDATE" "CATEGORIES" "CONFERENCE"))
                        (puthash name (cons pv (gethash name cur-vevent))
                                 cur-vevent)
                      (puthash name pv cur-vevent))))
                 ;; Consumed VTIMEZONE properties.
                 ((and cur-vtz
                       (equal (car stack) "VTIMEZONE")
                       (equal (cadr stack) "VCALENDAR")
                       (member name '("TZID" "X-LIC-LOCATION")))
                  (when-let* ((pv (org-relay-ics--parse-params-and-value eol)))
                    (let ((val (string-trim (cdr pv))))
                      (unless (string-empty-p val)
                        (plist-put cur-vtz
                                   (if (string= name "TZID")
                                       :tzid
                                     :x-lic-location)
                                   val)))))
                 ;; Consumed STANDARD properties inside VTIMEZONE.
                 ((and cur-std
                       (equal (car stack) "STANDARD")
                       (equal (cadr stack) "VTIMEZONE")
                       (member name '("TZOFFSETTO" "DTSTART")))
                  (when-let* ((pv (org-relay-ics--parse-params-and-value eol)))
                    (let ((val (string-trim (cdr pv))))
                      (unless (string-empty-p val)
                        (plist-put cur-std
                                   (if (string= name "TZOFFSETTO")
                                       :tzoffsetto
                                     :dtstart)
                                   val)))))
                 ;; Top-level VCALENDAR X-WR-TIMEZONE.
                 ((and (equal (car stack) "VCALENDAR")
                       (null (cdr stack))
                       (string= name "X-WR-TIMEZONE"))
                  (when-let* ((pv (org-relay-ics--parse-params-and-value eol)))
                    (let ((val (string-trim (cdr pv))))
                      (unless (string-empty-p val)
                        (setq x-wr-timezone val))))))))))
        (forward-line 1)))
    (when (or (zerop closed-vcals) (member "VCALENDAR" stack))
      (signal 'org-relay-source-error
              (list (format "Invalid ICS content from %s: missing closed VCALENDAR"
                            display)
                    :reason :invalid-ics
                    :target display)))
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

(defun org-relay-ics--local-zone ()
  "Return normalized local timezone honoring `org-relay-ics--timezone'."
  (let ((tz org-relay-ics--timezone))
    (cond
     ((null tz) nil)
     ((eq tz t) t)
     ((integerp tz) tz)
     ((stringp tz)
      (let ((trimmed (string-trim tz)))
        (cond
         ((gethash (downcase trimmed) org-relay-ics--utc-aliases) t)
         ((string-match
           (rx bos (group (in "+-"))
               (group (= 2 digit)) (opt ":") (group (= 2 digit)) eos)
           trimmed)
          (let ((sign (if (string= (match-string 1 trimmed) "-") -1 1))
                (h (string-to-number (match-string 2 trimmed)))
                (m (string-to-number (match-string 3 trimmed))))
            (* sign (+ (* h 3600) (* m 60)))))
         (t trimmed))))
     (t nil))))

(defun org-relay-ics--utc-epoch (year month day hour minute second)
  "Compute UTC Unix epoch seconds for YEAR MONTH DAY HOUR MINUTE SECOND."
  (+ (* (- (calendar-absolute-from-gregorian (list month day year))
           org-relay-ics--unix-epoch-abs)
        86400)
     (* hour 3600)
     (* minute 60)
     second))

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

(defun org-relay-ics--parse-tzoffset (str)
  "Parse RFC 5545 `TZOFFSETTO' STR into integer seconds east of UTC, or nil."
  (when (and (stringp str)
             (string-match org-relay-ics--tzoffset-regexp (string-trim str)))
    (let ((sign (if (string= (match-string 1 str) "-") -1 1))
          (h (string-to-number (match-string 2 str)))
          (m (string-to-number (match-string 3 str)))
          (s (if (match-string 4 str) (string-to-number (match-string 4 str)) 0)))
      (* sign (+ (* h 3600) (* m 60) s)))))

(defun org-relay-ics--probe-os-tz (tz-name)
  "Return non-nil when TZ-NAME is recognized by the OS timezone database.
Uses a memoized Jan/Jul `%Z'/`%z' probe and rejects POSIX offset-like
strings so Emacs never silently falls back to UTC or inverted offsets."
  (when (and (stringp tz-name)
             (or (string-match-p
                  (rx bos alpha (* (in alnum "_+-")) "/"
                      (+ (in alnum "/_+-")) eos)
                  tz-name)
                 (string-match-p (rx bos alpha (+ alnum) eos) tz-name)))
    (let ((cached (gethash tz-name org-relay-ics--tz-valid-cache :miss)))
      (if (not (eq cached :miss))
          (eq cached t)
        (let* ((jan (seconds-to-time (org-relay-ics--utc-epoch 2026 1 15 12 0 0)))
               (jul (seconds-to-time (org-relay-ics--utc-epoch 2026 7 15 12 0 0)))
               (jan-off (format-time-string "%z" jan tz-name))
               (jul-off (format-time-string "%z" jul tz-name))
               (jan-abbr (format-time-string "%Z" jan tz-name))
               (jul-abbr (format-time-string "%Z" jul tz-name))
               (valid
                (or (not (string= jan-off "+0000"))
                    (not (string= jul-off "+0000"))
                    (and (not (string-empty-p jan-abbr))
                         (not (string-empty-p jul-abbr))
                         (not (string= jan-abbr "UTC"))
                         (not (string= jul-abbr "UTC"))
                         (not (string= jan-abbr tz-name))
                         (not (string= jul-abbr tz-name))))))
          (puthash tz-name (if valid t :invalid) org-relay-ics--tz-valid-cache)
          valid)))))

(defun org-relay-ics--resolve-direct-tz (name)
  "Resolve NAME via UTC aliases, Windows table, or OS tzdb probe.
Return t, a validated IANA string, or nil."
  (when (and (stringp name) (not (string-blank-p name)))
    (let* ((clean (string-trim name))
           (unquoted (if (and (>= (length clean) 2)
                              (eq (aref clean 0) ?\")
                              (eq (aref clean (1- (length clean))) ?\"))
                         (substring clean 1 -1)
                       clean))
           (stripped (if (string-match "\\`/[^/]+/[^/]+/\\(.+\\)\\'" unquoted)
                         (match-string 1 unquoted)
                       unquoted))
           (low-raw (downcase unquoted))
           (low-stripped (downcase stripped)))
      (cond
       ((or (gethash low-stripped org-relay-ics--utc-aliases)
            (gethash low-raw org-relay-ics--utc-aliases))
        t)
       ((when-let* ((iana (or (gethash low-stripped org-relay-ics--windows-tz-table)
                              (gethash low-raw org-relay-ics--windows-tz-table))))
          (cond
           ((gethash (downcase iana) org-relay-ics--utc-aliases) t)
           ((org-relay-ics--probe-os-tz iana) iana))))
       ((org-relay-ics--probe-os-tz stripped)
        stripped)
       ((and (not (string= unquoted stripped))
             (org-relay-ics--probe-os-tz unquoted))
        unquoted)
       (t nil)))))

(defun org-relay-ics--vtimezone-standard-offset (vtz)
  "Return integer seconds east of UTC from VTZ's latest `STANDARD' block."
  (let ((best-dt nil)
        (best-off nil))
    ;; `:standards' was pushed in reverse file order; iterate chronologically.
    (dolist (std (reverse (plist-get vtz :standards)))
      (when-let* ((off (org-relay-ics--parse-tzoffset
                        (plist-get std :tzoffsetto))))
        (let ((dt (or (plist-get std :dtstart) "")))
          (when (or (null best-dt) (not (string< dt best-dt)))
            (setq best-dt dt
                  best-off off)))))
    best-off))

(defun org-relay-ics--resolve-tzid-core (cal tzid)
  "Resolve TZID within CAL without `X-WR-TIMEZONE' fallback.
Return t, validated IANA string, integer offset seconds, or nil."
  (when (and (stringp tzid) (not (string-blank-p tzid)))
    (let* ((clean (string-trim tzid))
           (unquoted (if (and (>= (length clean) 2)
                              (eq (aref clean 0) ?\")
                              (eq (aref clean (1- (length clean))) ?\"))
                         (substring clean 1 -1)
                       clean))
           (stripped (if (string-match "\\`/[^/]+/[^/]+/\\(.+\\)\\'" unquoted)
                         (match-string 1 unquoted)
                       unquoted))
           (vtzs (plist-get cal :vtimezones))
           (vtz (and vtzs (or (gethash unquoted vtzs)
                              (gethash stripped vtzs)))))
      (or (org-relay-ics--resolve-direct-tz unquoted)
          (when-let* ((lic (and vtz (plist-get vtz :x-lic-location))))
            (org-relay-ics--resolve-direct-tz lic))
          (when vtz
            (org-relay-ics--vtimezone-standard-offset vtz))))))

(defun org-relay-ics--resolve-tzid (cal tzid)
  "Resolve TZID string against CAL's `VTIMEZONE' table and OS tzdb.
Falls back to `X-WR-TIMEZONE', then `org-relay-ics--local-zone'."
  (let* ((cache (plist-get cal :tz-cache))
         (cached (gethash tzid cache :miss)))
    (if (not (eq cached :miss))
        cached
      (let ((resolved
             (or (org-relay-ics--resolve-tzid-core cal tzid)
                 (let ((xwr (plist-get cal :x-wr-resolved)))
                   (when (eq xwr :uncomputed)
                     (setq xwr (org-relay-ics--resolve-tzid-core
                                cal (plist-get cal :x-wr-timezone)))
                     (plist-put cal :x-wr-resolved xwr))
                   xwr)
                 (org-relay-ics--local-zone))))
        (puthash tzid resolved cache)
        resolved))))

(cl-defstruct (org-relay-ics--dt
               (:type vector)
               (:constructor org-relay-ics--dt-make))
  "Lightweight parsed RFC 5545 date or datetime tuple."
  all-day year month day hour minute second utc-p tzid coarse-utc)

(defun org-relay-ics--parse-dt (val params)
  "Parse RFC 5545 date/datetime VAL with PARAMS alist into `org-relay-ics--dt'.
Return nil when VAL is malformed."
  (when (stringp val)
    (let* ((trimmed (string-trim val))
           (val-param (upcase (or (cdr (assoc "VALUE" params)) "")))
           (tzid (cdr (assoc "TZID" params))))
      (cond
       ((string-match org-relay-ics--date-only-regexp trimmed)
        (let ((y (string-to-number (match-string 1 trimmed)))
              (m (string-to-number (match-string 2 trimmed)))
              (d (string-to-number (match-string 3 trimmed))))
          (when (and (<= 1 m 12) (<= 1 d (calendar-last-day-of-month m y)))
            (org-relay-ics--dt-make
             :all-day t :year y :month m :day d
             :hour 0 :minute 0 :second 0
             :utc-p nil :tzid nil
             :coarse-utc (org-relay-ics--utc-epoch y m d 0 0 0)))))
       ((string-match org-relay-ics--datetime-regexp trimmed)
        (let ((y (string-to-number (match-string 1 trimmed)))
              (m (string-to-number (match-string 2 trimmed)))
              (d (string-to-number (match-string 3 trimmed)))
              (h (string-to-number (match-string 4 trimmed)))
              (mi (string-to-number (match-string 5 trimmed)))
              (s (min 59 (string-to-number (match-string 6 trimmed))))
              (z-str (match-string 7 trimmed)))
          (when (and (<= 1 m 12)
                     (<= 1 d (calendar-last-day-of-month m y))
                     (<= 0 h 23) (<= 0 mi 59) (<= 0 s 59))
            (if (string= val-param "DATE")
                (org-relay-ics--dt-make
                 :all-day t :year y :month m :day d
                 :hour 0 :minute 0 :second 0
                 :utc-p nil :tzid nil
                 :coarse-utc (org-relay-ics--utc-epoch y m d 0 0 0))
              (let ((utc-p (not (string-empty-p z-str))))
                (org-relay-ics--dt-make
                 :all-day nil :year y :month m :day d
                 :hour h :minute mi :second s
                 :utc-p utc-p
                 :tzid (unless utc-p tzid)
                 :coarse-utc (org-relay-ics--utc-epoch y m d h mi s)))))))
       (t nil)))))

(defun org-relay-ics--resolve-dt-zone (cal dt)
  "Resolve effective timezone for `org-relay-ics--dt' DT under CAL."
  (cond
   ((org-relay-ics--dt-utc-p dt) t)
   ((org-relay-ics--dt-tzid dt)
    (org-relay-ics--resolve-tzid cal (org-relay-ics--dt-tzid dt)))
   (t (org-relay-ics--local-zone))))

(defun org-relay-ics--encode-dt (cal dt &optional zone-override)
  "Encode `org-relay-ics--dt' DT under CAL in its resolved zone or ZONE-OVERRIDE."
  (let ((zone (if zone-override
                  (if (eq zone-override :local) nil zone-override)
                (org-relay-ics--resolve-dt-zone cal dt))))
    (org-relay-ics--encode-tuple
     (org-relay-ics--dt-year dt)
     (org-relay-ics--dt-month dt)
     (org-relay-ics--dt-day dt)
     (org-relay-ics--dt-hour dt)
     (org-relay-ics--dt-minute dt)
     (org-relay-ics--dt-second dt)
     zone)))

(defun org-relay-ics--parse-duration (str)
  "Parse RFC 5545 DURATION string STR into `(:sign S :days D :seconds N)'."
  (when (stringp str)
    (let ((trimmed (upcase (string-trim str))))
      (when (string-match org-relay-ics--duration-regexp trimmed)
        (let ((sign (if (string= (match-string 1 trimmed) "-") -1 1))
              (w (match-string 2 trimmed))
              (d (match-string 3 trimmed))
              (h (match-string 4 trimmed))
              (m (match-string 5 trimmed))
              (s (match-string 6 trimmed)))
          (when (or w d h m s)
            (list :sign sign
                  :days (+ (if w (* (string-to-number w) 7) 0)
                           (if d (string-to-number d) 0))
                  :seconds (+ (if h (* (string-to-number h) 3600) 0)
                              (if m (* (string-to-number m) 60) 0)
                              (if s (string-to-number s) 0)))))))))

(defun org-relay-ics--format-ymd (year month day)
  "Format integer YEAR MONTH DAY as \"YYYY-MM-DD\"."
  (format "%04d-%02d-%02d" year month day))

(defun org-relay-ics--parse-ymd-abs (ymd)
  "Convert \"YYYY-MM-DD\" string YMD to a calendar absolute day integer."
  (calendar-absolute-from-gregorian
   (list (string-to-number (substring ymd 5 7))
         (string-to-number (substring ymd 8 10))
         (string-to-number (substring ymd 0 4)))))

(defun org-relay-ics--local-midnight (abs-day local-tz)
  "Encode local 00:00:00 on calendar ABS-DAY in LOCAL-TZ to epoch seconds."
  (pcase-let ((`(,m ,d ,y) (calendar-gregorian-from-absolute abs-day)))
    (org-relay-ics--encode-tuple y m d 0 0 0 local-tz)))

(defun org-relay-ics--compute-window (now days-back days-forward)
  "Compute half-open `[WINDOW-START . WINDOW-END)' epoch bounds around NOW.
Uses calendar-day arithmetic in `org-relay-ics--local-zone' spanning
`today - DAYS-BACK' through `today + DAYS-FORWARD + 1' at 00:00:00."
  (let* ((tz (org-relay-ics--local-zone))
         (dec (decode-time now tz))
         (today-abs (calendar-absolute-from-gregorian
                     (list (nth 4 dec) (nth 3 dec) (nth 5 dec))))
         (w-start (org-relay-ics--local-midnight (- today-abs days-back) tz))
         (w-end (org-relay-ics--local-midnight (+ today-abs days-forward 1) tz)))
    (cons w-start w-end)))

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
  (pcase start
    (`(:date . ,s-ymd)
     (let* ((s-abs (org-relay-ics--parse-ymd-abs s-ymd))
            (e-abs (if (and (consp end) (eq (car end) :date))
                       (1+ (org-relay-ics--parse-ymd-abs (cdr end)))
                     (1+ s-abs))))
       (cons (org-relay-ics--local-midnight s-abs local-tz)
             (org-relay-ics--local-midnight e-abs local-tz))))
    (`(:time . ,s-epoch)
     (let ((e-epoch (if (and (consp end) (eq (car end) :time)
                             (> (cdr end) s-epoch))
                        (cdr end)
                      s-epoch)))
       (cons s-epoch e-epoch)))))

;;; Section 5: Bounded-window RRULE, EXDATE, RECURRENCE-ID, and mapping

(defun org-relay-ics--parse-int-list (str min-val max-val &optional allow-zero)
  "Parse comma-separated integers in STR bounded by MIN-VAL and MAX-VAL.
Excludes zero unless ALLOW-ZERO is non-nil."
  (let ((out nil))
    (dolist (tok (split-string str "," t "[ \t]+"))
      (when (string-match-p (rx bos (opt (in "+-")) (+ digit) eos) tok)
        (let ((n (string-to-number tok)))
          (when (and (<= min-val n max-val) (or allow-zero (/= n 0)))
            (push n out)))))
    (nreverse out)))

(defun org-relay-ics--parse-rrule (str)
  "Parse RFC 5545 `RRULE' string STR into a structured plist, or nil."
  (when (and (stringp str) (not (string-blank-p str)))
    (let ((freq nil)
          (interval 1)
          (count nil)
          (until-dt nil)
          (byday nil)
          (bymonthday nil)
          (bymonth nil)
          (bysetpos nil)
          (wkst 1))
      (dolist (part (split-string (string-trim str) ";" t "[ \t]+"))
        (when-let* ((eq-pos (string-search "=" part)))
          (let ((k (upcase (substring part 0 eq-pos)))
                (v (upcase (substring part (1+ eq-pos)))))
            (pcase k
              ("FREQ"
               (setq freq (intern v)))
              ("INTERVAL"
               (when (string-match-p (rx bos (opt "+") (+ digit) eos) v)
                 (setq interval (max 1 (string-to-number v)))))
              ("COUNT"
               (when (string-match-p (rx bos (+ digit) eos) v)
                 (setq count (string-to-number v))))
              ("UNTIL"
               (setq until-dt (org-relay-ics--parse-dt v nil)))
              ("BYDAY"
               (let ((days nil))
                 (dolist (tok (split-string v "," t "[ \t]+"))
                   (when (string-match org-relay-ics--byday-regexp tok)
                     (let* ((ord-s (match-string 1 tok))
                            (dow (cdr (assoc (match-string 2 tok)
                                             org-relay-ics--dow-alist)))
                            (ord (unless (string-empty-p ord-s)
                                   (string-to-number ord-s))))
                       (when (and dow (or (null ord) (/= ord 0)))
                         (push (cons ord dow) days)))))
                 (setq byday (nreverse days))))
              ("BYMONTHDAY"
               (setq bymonthday (org-relay-ics--parse-int-list v -31 31)))
              ("BYMONTH"
               (setq bymonth (org-relay-ics--parse-int-list v 1 12)))
              ("BYSETPOS"
               (setq bysetpos (org-relay-ics--parse-int-list v -366 366)))
              ("WKST"
               (when-let* ((w (cdr (assoc v org-relay-ics--dow-alist))))
                 (setq wkst w)))))))
      (when freq
        (list :freq freq
              :interval interval
              :count count
              :until until-dt
              :byday byday
              :bymonthday bymonthday
              :bymonth bymonth
              :bysetpos bysetpos
              :wkst wkst)))))

(defun org-relay-ics--month-byday-days (year month byday)
  "Return day-of-month integers in YEAR MONTH matching BYDAY specs."
  (let* ((last-day (calendar-last-day-of-month month year))
         (first-dow (calendar-day-of-week (list month 1 year)))
         (days nil))
    (pcase-dolist (`(,ord . ,dow) byday)
      (let* ((first-match (1+ (mod (- dow first-dow) 7)))
             (matches nil)
             (d first-match))
        (while (<= d last-day)
          (push d matches)
          (setq d (+ d 7)))
        (setq matches (nreverse matches))
        (cond
         ((null ord)
          (setq days (nconc matches days)))
         ((> ord 0)
          (when-let* ((picked (nth (1- ord) matches)))
            (push picked days)))
         ((< ord 0)
          (let ((idx (+ (length matches) ord)))
            (when (and (>= idx 0) (< idx (length matches)))
              (push (nth idx matches) days)))))))
    days))

(defun org-relay-ics--month-bymonthday-days (last-day bymonthday)
  "Return day-of-month integers within 1..LAST-DAY matching BYMONTHDAY."
  (let ((days nil))
    (dolist (bmd bymonthday)
      (let ((d (if (> bmd 0) bmd (+ last-day 1 bmd))))
        (when (and (<= 1 d) (<= d last-day))
          (push d days))))
    days))

(defun org-relay-ics--intersect-ints (xs ys)
  "Return elements of integer list XS also present in YS."
  (cl-remove-if-not (lambda (x) (memq x ys)) xs))

(defun org-relay-ics--month-days-combined (year month sd byday bymonthday)
  "Compute sorted candidate day-of-month list for YEAR MONTH.
SD is `DTSTART''s day of month.  Intersects BYDAY and BYMONTHDAY when
both are present."
  (let* ((last-day (calendar-last-day-of-month month year))
         (raw
          (cond
           ((and byday bymonthday)
            (org-relay-ics--intersect-ints
             (org-relay-ics--month-bymonthday-days last-day bymonthday)
             (org-relay-ics--month-byday-days year month byday)))
           (bymonthday
            (org-relay-ics--month-bymonthday-days last-day bymonthday))
           (byday
            (org-relay-ics--month-byday-days year month byday))
           (t
            (when (<= sd last-day) (list sd))))))
    (sort (delete-dups raw) #'<)))

(defun org-relay-ics--year-byday-abs (year byday)
  "Return calendar absolute days in YEAR matching BYDAY across the whole year."
  (let* ((jan1-abs (calendar-absolute-from-gregorian (list 1 1 year)))
         (dec31-abs (calendar-absolute-from-gregorian (list 12 31 year)))
         (jan1-dow (calendar-day-of-week (list 1 1 year)))
         (dec31-dow (calendar-day-of-week (list 12 31 year)))
         (out nil))
    (pcase-dolist (`(,ord . ,dow) byday)
      (let ((first-abs (+ jan1-abs (mod (- dow jan1-dow) 7)))
            (last-abs (- dec31-abs (mod (- dec31-dow dow) 7))))
        (cond
         ((null ord)
          (let ((a first-abs))
            (while (<= a dec31-abs)
              (push a out)
              (setq a (+ a 7)))))
         ((> ord 0)
          (let ((a (+ first-abs (* (1- ord) 7))))
            (when (<= a dec31-abs)
              (push a out))))
         ((< ord 0)
          (let ((a (+ last-abs (* (1+ ord) 7))))
            (when (>= a jan1-abs)
              (push a out)))))))
    out))

(defun org-relay-ics--day-matches-bymonthday-p (year month day bymonthday)
  "Return non-nil when YEAR MONTH DAY satisfies BYMONTHDAY."
  (let ((last-day (calendar-last-day-of-month month year)))
    (cl-some (lambda (bmd)
               (let ((target (if (> bmd 0) bmd (+ last-day 1 bmd))))
                 (= day target)))
             bymonthday)))

(defun org-relay-ics--apply-bysetpos (sorted-abs bysetpos)
  "Select BYSETPOS indices from chronologically SORTED-ABS day list."
  (if (null bysetpos)
      sorted-abs
    (let ((len (length sorted-abs))
          (picked nil))
      (dolist (pos bysetpos)
        (let ((idx (if (> pos 0) (1- pos) (+ len pos))))
          (when (and (>= idx 0) (< idx len))
            (push (nth idx sorted-abs) picked))))
      (sort (delete-dups picked) #'<))))

(defun org-relay-ics--rrule-period-dates
    (freq k interval sy sm sd dtstart-abs week0-start byday bymonthday bymonth bysetpos)
  "Generate chronologically sorted calendar absolute days for period K.
FREQ, INTERVAL, SY/SM/SD, DTSTART-ABS, WEEK0-START, BYDAY, BYMONTHDAY,
BYMONTH, and BYSETPOS define the recurrence rule."
  (let ((cands nil))
    (pcase freq
      ('DAILY
       (let* ((a (+ dtstart-abs (* k interval)))
              (greg (calendar-gregorian-from-absolute a))
              (m (nth 0 greg))
              (d (nth 1 greg))
              (y (nth 2 greg)))
         (when (and (or (null bymonth) (memq m bymonth))
                    (or (null bymonthday)
                        (org-relay-ics--day-matches-bymonthday-p
                         y m d bymonthday))
                    (or (null byday)
                        (let ((dow (calendar-day-of-week greg)))
                          (cl-some (lambda (bd) (= (cdr bd) dow)) byday))))
           (setq cands (list a)))))
      ('WEEKLY
       (let* ((wstart (+ week0-start (* k interval 7)))
              (allowed-dows
               (if byday
                   (delete-dups (mapcar #'cdr byday))
                 (list (calendar-day-of-week (list sm sd sy))))))
         (dotimes (off 7)
           (let* ((a (+ wstart off))
                  (greg (calendar-gregorian-from-absolute a))
                  (m (nth 0 greg))
                  (d (nth 1 greg))
                  (y (nth 2 greg)))
             (when (and (memq (calendar-day-of-week greg) allowed-dows)
                        (or (null bymonth) (memq m bymonth))
                        (or (null bymonthday)
                            (org-relay-ics--day-matches-bymonthday-p
                             y m d bymonthday)))
               (push a cands))))))
      ('MONTHLY
       (let* ((m-idx (+ (* sy 12) (1- sm) (* k interval)))
              (y (floor m-idx 12))
              (m (1+ (mod m-idx 12))))
         (when (or (null bymonth) (memq m bymonth))
           (dolist (d (org-relay-ics--month-days-combined
                       y m sd byday bymonthday))
             (push (calendar-absolute-from-gregorian (list m d y)) cands)))))
      ('YEARLY
       (let ((y (+ sy (* k interval))))
         (cond
          (bymonth
           (dolist (m (sort (delete-dups (copy-sequence bymonth)) #'<))
             (dolist (d (org-relay-ics--month-days-combined
                         y m sd byday bymonthday))
               (push (calendar-absolute-from-gregorian (list m d y)) cands))))
          (byday
           (let ((abs-days (org-relay-ics--year-byday-abs y byday)))
             (if bymonthday
                 (dolist (a abs-days)
                   (pcase-let ((`(,m ,d ,yy)
                                (calendar-gregorian-from-absolute a)))
                     (when (org-relay-ics--day-matches-bymonthday-p
                            yy m d bymonthday)
                       (push a cands))))
               (setq cands abs-days))))
          (bymonthday
           (dolist (d (org-relay-ics--month-days-combined
                       y sm sd nil bymonthday))
             (push (calendar-absolute-from-gregorian (list sm d y)) cands)))
          (t
           (when (<= sd (calendar-last-day-of-month sm y))
             (push (calendar-absolute-from-gregorian (list sm sd y)) cands)))))))
    (org-relay-ics--apply-bysetpos (sort (delete-dups cands) #'<) bysetpos)))

(defun org-relay-ics--parse-exdates (cal vevent)
  "Parse all `EXDATE' lines on VEVENT under CAL.
Return `(EPOCHS-HT . DATES-HT)' holding timed UTC epochs and all-day
\"YYYYMMDD\" keys."
  (let ((epochs (make-hash-table :test #'eql))
        (dates (make-hash-table :test #'equal)))
    (dolist (pv (gethash "EXDATE" vevent))
      (let ((params (car pv))
            (raw-val (cdr pv)))
        (dolist (tok (split-string raw-val "," t "[ \t]+"))
          (when-let* ((dt (org-relay-ics--parse-dt tok params)))
            (if (org-relay-ics--dt-all-day dt)
                (puthash (format "%04d%02d%02d"
                                 (org-relay-ics--dt-year dt)
                                 (org-relay-ics--dt-month dt)
                                 (org-relay-ics--dt-day dt))
                         t dates)
              (puthash (org-relay-ics--encode-dt cal dt) t epochs))))))
    (cons epochs dates)))

(defun org-relay-ics--event-span-spec (cal vevent dtstart zone)
  "Precompute end-time spec for VEVENT under CAL from DTSTART and ZONE.
Return `(:kind :none)', `(:kind :all-day-days :days N)',
`(:kind :timed-secs :secs N)', or `(:kind :duration :dur PLIST)'."
  (let* ((dtend-pv (gethash "DTEND" vevent))
         (dtend (and dtend-pv (org-relay-ics--parse-dt (cdr dtend-pv)
                                                       (car dtend-pv))))
         (dur-pv (gethash "DURATION" vevent))
         (dur (and dur-pv (org-relay-ics--parse-duration (cdr dur-pv))))
         (all-day (org-relay-ics--dt-all-day dtstart)))
    (cond
     ;; Mismatched DTSTART/DTEND types drop DTEND to end = nil.
     ((and dtend (not (eq all-day (org-relay-ics--dt-all-day dtend))))
      (list :kind :none :max-secs (if all-day 86400 0)))
     ((and dtend all-day)
      (let* ((s-abs (calendar-absolute-from-gregorian
                     (list (org-relay-ics--dt-month dtstart)
                           (org-relay-ics--dt-day dtstart)
                           (org-relay-ics--dt-year dtstart))))
             (e-abs (calendar-absolute-from-gregorian
                     (list (org-relay-ics--dt-month dtend)
                           (org-relay-ics--dt-day dtend)
                           (org-relay-ics--dt-year dtend))))
             (days (- e-abs s-abs)))
        (list :kind :all-day-days
              :days days
              :max-secs (* (max 1 days) 86400))))
     (dtend
      (let* ((s-ep (org-relay-ics--encode-dt cal dtstart (or zone :local)))
             (e-ep (org-relay-ics--encode-dt cal dtend))
             (secs (- e-ep s-ep)))
        (list :kind :timed-secs
              :secs secs
              :max-secs (max 0 secs))))
     (dur
      (let ((sign (plist-get dur :sign))
            (days (plist-get dur :days))
            (secs (plist-get dur :seconds)))
        (if (or (< sign 0) (and (zerop days) (zerop secs)))
            (list :kind :none :max-secs (if all-day 86400 0))
          (list :kind :duration
                :dur dur
                :max-secs (+ (* days 86400) secs 86400)))))
     (t
      (list :kind :none :max-secs (if all-day 86400 0))))))

(defun org-relay-ics--coarse-max-dur-secs (vevent dtstart)
  "Estimate upper bound in seconds for VEVENT from DTSTART without `encode-time'."
  (let* ((all-day (org-relay-ics--dt-all-day dtstart))
         (dtend-pv (gethash "DTEND" vevent))
         (dtend (and dtend-pv (org-relay-ics--parse-dt (cdr dtend-pv)
                                                       (car dtend-pv))))
         (dur-pv (gethash "DURATION" vevent))
         (dur (and dur-pv (org-relay-ics--parse-duration (cdr dur-pv)))))
    (cond
     ((and dtend (eq all-day (org-relay-ics--dt-all-day dtend)))
      (max (if all-day 86400 0)
           (+ (- (org-relay-ics--dt-coarse-utc dtend)
                 (org-relay-ics--dt-coarse-utc dtstart))
              86400)))
     ((and dur (> (plist-get dur :sign) 0))
      (+ (* (plist-get dur :days) 86400)
         (plist-get dur :seconds)
         86400))
     (t (if all-day 86400 0)))))

(defun org-relay-ics--compute-occ-end
    (all-day occ-abs h mi s occ-start-epoch zone span-spec)
  "Compute canonical `org-relay-item' `end' value for one occurrence.
ALL-DAY, OCC-ABS, H, MI, S, OCC-START-EPOCH, ZONE, and SPAN-SPEC
describe the occurrence start and event span."
  (pcase (plist-get span-spec :kind)
    (:none nil)
    (:all-day-days
     (let ((days (plist-get span-spec :days)))
       (when (> days 1)
         (pcase-let ((`(,em ,ed ,ey)
                      (calendar-gregorian-from-absolute (+ occ-abs days -1))))
           (cons :date (org-relay-ics--format-ymd ey em ed))))))
    (:timed-secs
     (let ((secs (plist-get span-spec :secs)))
       (when (> secs 0)
         (cons :time (+ occ-start-epoch secs)))))
    (:duration
     (let* ((dur (plist-get span-spec :dur))
            (days (plist-get dur :days))
            (secs (plist-get dur :seconds)))
       (if all-day
           (let ((total-days (+ days (floor secs 86400))))
             (when (> total-days 1)
               (pcase-let ((`(,em ,ed ,ey)
                            (calendar-gregorian-from-absolute
                             (+ occ-abs total-days -1))))
                 (cons :date (org-relay-ics--format-ymd ey em ed)))))
         (let* ((base-epoch
                 (if (> days 0)
                     (pcase-let ((`(,em ,ed ,ey)
                                  (calendar-gregorian-from-absolute
                                   (+ occ-abs days))))
                       (org-relay-ics--encode-tuple ey em ed h mi s zone))
                   occ-start-epoch))
                (end-epoch (+ base-epoch secs)))
           (when (> end-epoch occ-start-epoch)
             (cons :time end-epoch))))))))

(defun org-relay-ics--vevent-status (vevent)
  "Map `STATUS' on VEVENT to `:cancelled', `:tentative', or `:open'."
  (let* ((pv (gethash "STATUS" vevent))
         (val (and pv (upcase (string-trim (cdr pv))))))
    (cond
     ((string= val "CANCELLED") :cancelled)
     ((string= val "TENTATIVE") :tentative)
     (t :open))))

(defun org-relay-ics--vevent-conference-url (vevent)
  "Select scalar `conference-url' from VEVENT per RFC 7986 precedence."
  (let ((confs (delq nil
                     (mapcar (lambda (pv)
                               (org-relay-ics--sanitize-single-line
                                (cdr pv) ""))
                             (reverse (gethash "CONFERENCE" vevent)))))
        (gconf (when-let* ((pv (gethash "X-GOOGLE-CONFERENCE" vevent)))
                 (org-relay-ics--sanitize-single-line (cdr pv) "")))
        (case-fold-search t))
    (or (cl-find-if (lambda (u) (string-match-p "\\`https?://" u)) confs)
        gconf
        (car confs))))

(defun org-relay-ics--vevent-tags (vevent)
  "Extract deduplicated tag strings from all `CATEGORIES' lines on VEVENT."
  (let ((tags nil))
    (dolist (pv (reverse (gethash "CATEGORIES" vevent)))
      (setq tags (nconc tags (org-relay-ics--split-categories (cdr pv)))))
    (cl-delete-duplicates tags :test #'equal :from-end t)))

(defun org-relay-ics--vevent->item (vevent remote-id start end)
  "Construct an `org-relay-item' from VEVENT with REMOTE-ID, START, and END."
  (let* ((sum-pv (gethash "SUMMARY" vevent))
         (title (or (and sum-pv
                         (org-relay-ics--sanitize-single-line
                          (org-relay-ics--unescape-text (cdr sum-pv)) " "))
                    "(No title)"))
         (desc-pv (gethash "DESCRIPTION" vevent))
         (raw-desc (and desc-pv (org-relay-ics--unescape-text (cdr desc-pv))))
         (body (when (and (stringp raw-desc) (not (string-blank-p raw-desc)))
                 raw-desc))
         (lm-pv (gethash "LAST-MODIFIED" vevent))
         (seq-pv (gethash "SEQUENCE" vevent))
         (revision (or (and lm-pv
                            (org-relay-ics--sanitize-single-line
                             (cdr lm-pv) ""))
                       (and seq-pv
                            (org-relay-ics--sanitize-single-line
                             (cdr seq-pv) ""))))
         (loc-pv (gethash "LOCATION" vevent))
         (location (and loc-pv
                        (org-relay-ics--sanitize-single-line
                         (org-relay-ics--unescape-text (cdr loc-pv)) ", ")))
         (url-pv (gethash "URL" vevent))
         (url (and url-pv
                   (org-relay-ics--sanitize-single-line (cdr url-pv) "")))
         (conf-url (org-relay-ics--vevent-conference-url vevent))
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
     :tags (org-relay-ics--vevent-tags vevent)
     :start start
     :end end
     :body body
     :extras extras)))

(defun org-relay-ics--vevent-uid (vevent)
  "Return trimmed single-line `UID' of VEVENT, or nil if absent/blank."
  (when-let* ((pv (gethash "UID" vevent)))
    (org-relay-ics--sanitize-single-line (cdr pv) "")))

(defun org-relay-ics--vevent-seq (vevent)
  "Return integer `SEQUENCE' of VEVENT (default 0)."
  (let* ((pv (gethash "SEQUENCE" vevent))
         (s (and pv (string-trim (cdr pv)))))
    (if (and s (string-match-p (rx bos (opt "-") (+ digit) eos) s))
        (string-to-number s)
      0)))

(defun org-relay-ics--vevent-last-modified (vevent)
  "Return trimmed `LAST-MODIFIED' string of VEVENT, or nil."
  (when-let* ((pv (gethash "LAST-MODIFIED" vevent)))
    (let ((s (string-trim (cdr pv))))
      (unless (string-empty-p s) s))))

(defun org-relay-ics--vevent-newer-p (candidate existing)
  "Return non-nil when CANDIDATE should replace EXISTING for the same key.
Prefers highest integer `SEQUENCE', tie-breaking on `LAST-MODIFIED',
then last-seen."
  (let ((c-seq (org-relay-ics--vevent-seq candidate))
        (e-seq (org-relay-ics--vevent-seq existing)))
    (cond
     ((> c-seq e-seq) t)
     ((< c-seq e-seq) nil)
     (t
      (let ((c-lm (org-relay-ics--vevent-last-modified candidate))
            (e-lm (org-relay-ics--vevent-last-modified existing)))
        (cond
         ((and c-lm e-lm) (not (string< c-lm e-lm)))
         (c-lm t)
         (e-lm nil)
         (t t)))))))

(defun org-relay-ics--canonical-recid (cal vevent)
  "Return `(CANONICAL-KEY . ALL-DAY-P)' for VEVENT's `RECURRENCE-ID' under CAL."
  (when-let* ((pv (gethash "RECURRENCE-ID" vevent))
              (dt (org-relay-ics--parse-dt (cdr pv) (car pv))))
    (if (org-relay-ics--dt-all-day dt)
        (cons (format "%04d%02d%02d"
                      (org-relay-ics--dt-year dt)
                      (org-relay-ics--dt-month dt)
                      (org-relay-ics--dt-day dt))
              t)
      (let ((ep (org-relay-ics--encode-dt cal dt)))
        (cons (format-time-string "%Y%m%dT%H%M%SZ" (seconds-to-time ep) t)
              nil)))))

(defun org-relay-ics--group-events (cal)
  "Group parsed `VEVENT's in CAL by `UID' with `(UID, RECURRENCE-ID)' dedup."
  (let ((groups (make-hash-table :test #'equal))
        (order nil))
    (dolist (vevent (plist-get cal :events))
      (let* ((uid (org-relay-ics--vevent-uid vevent))
             (dtstart-pv (gethash "DTSTART" vevent))
             (dtstart (and dtstart-pv
                           (org-relay-ics--parse-dt (cdr dtstart-pv)
                                                    (car dtstart-pv)))))
        (when (and uid dtstart)
          (puthash :dtstart-parsed dtstart vevent)
          (let ((group (gethash uid groups)))
            (unless group
              (setq group (list :uid uid
                                :master nil
                                :overrides (make-hash-table :test #'equal)
                                :override-order nil
                                :override-date-keys (make-hash-table :test #'equal)))
              (puthash uid group groups)
              (push uid order))
            (if-let* ((recid-info (org-relay-ics--canonical-recid cal vevent)))
                (let* ((key (car recid-info))
                       (all-day-p (cdr recid-info))
                       (ov-tbl (plist-get group :overrides))
                       (existing (gethash key ov-tbl)))
                  (if existing
                      (when (org-relay-ics--vevent-newer-p vevent existing)
                        (puthash key vevent ov-tbl))
                    (puthash key vevent ov-tbl)
                    (push key (plist-get group :override-order)))
                  (when all-day-p
                    (puthash key t (plist-get group :override-date-keys))))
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

(defun org-relay-ics--dtstart-key (cal dtstart &optional zone-override)
  "Format canonical occurrence key for DTSTART under CAL."
  (if (org-relay-ics--dt-all-day dtstart)
      (format "%04d%02d%02d"
              (org-relay-ics--dt-year dtstart)
              (org-relay-ics--dt-month dtstart)
              (org-relay-ics--dt-day dtstart))
    (let ((ep (org-relay-ics--encode-dt cal dtstart zone-override)))
      (format-time-string "%Y%m%dT%H%M%SZ" (seconds-to-time ep) t))))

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
         (occ-abs (calendar-absolute-from-gregorian (list m d y)))
         (start-epoch (unless all-day
                        (org-relay-ics--encode-tuple y m d h mi s zone)))
         (start (if all-day
                    (cons :date (org-relay-ics--format-ymd y m d))
                  (cons :time start-epoch)))
         (end (org-relay-ics--compute-occ-end
               all-day occ-abs h mi s start-epoch zone span-spec))
         (bounds (org-relay-ics--item-bounds start end local-tz))
         (item (org-relay-ics--vevent->item vevent remote-id start end)))
    (list :item item :bounds bounds)))

(defun org-relay-ics--coarse-may-overlap-p (dtstart max-dur-secs window-start window-end)
  "Return non-nil when DTSTART with MAX-DUR-SECS may overlap window.
Checks `[WINDOW-START, WINDOW-END)' with `+/- 2'-day coarse UTC bounds
before invoking `encode-time'."
  (let ((c-utc (org-relay-ics--dt-coarse-utc dtstart))
        (margin org-relay-ics--coarse-margin-secs))
    (and (<= (- c-utc margin) window-end)
         (>= (+ c-utc max-dur-secs margin) window-start))))

(defun org-relay-ics--rrule-start-period
    (freq interval sy sm dtstart-abs week0-start target-abs)
  "Compute fast-forward starting period index for FREQ without `COUNT'.
INTERVAL, SY, SM, DTSTART-ABS, WEEK0-START, and TARGET-ABS determine
the aligned period index at or before TARGET-ABS."
  (pcase freq
    ('DAILY
     (if (> target-abs dtstart-abs)
         (floor (- target-abs dtstart-abs) interval)
       0))
    ('WEEKLY
     (if (> target-abs week0-start)
         (max 0 (1- (floor (- target-abs week0-start) (* interval 7))))
       0))
    ('MONTHLY
     (if (> target-abs dtstart-abs)
         (pcase-let* ((`(,tm ,_td ,ty)
                       (calendar-gregorian-from-absolute target-abs))
                      (start-mi (+ (* sy 12) (1- sm)))
                      (targ-mi (+ (* ty 12) (1- tm))))
           (if (> targ-mi start-mi)
               (max 0 (1- (floor (- targ-mi start-mi) interval)))
             0))
       0))
    ('YEARLY
     (if (> target-abs dtstart-abs)
         (let ((ty (nth 2 (calendar-gregorian-from-absolute target-abs))))
           (if (> ty sy)
               (max 0 (1- (floor (- ty sy) interval)))
             0))
       0))
    (_ 0)))

(defun org-relay-ics--rrule-period-start-abs
    (freq k interval sy sm dtstart-abs week0-start)
  "Return the earliest calendar absolute day covered by period K.
FREQ, INTERVAL, SY, SM, DTSTART-ABS, and WEEK0-START define period K."
  (pcase freq
    ('DAILY (+ dtstart-abs (* k interval)))
    ('WEEKLY (+ week0-start (* k interval 7)))
    ('MONTHLY
     (let* ((mi (+ (* sy 12) (1- sm) (* k interval)))
            (yy (floor mi 12))
            (mm (1+ (mod mi 12))))
       (calendar-absolute-from-gregorian (list mm 1 yy))))
    ('YEARLY
     (calendar-absolute-from-gregorian (list 1 1 (+ sy (* k interval)))))))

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
         (margin org-relay-ics--coarse-margin-secs))
    (cond
     ;; Master starts strictly past window-end (with 2-day margin).
     ((> (- (org-relay-ics--dt-coarse-utc dtstart) margin) window-end)
      nil)
     ;; Unsupported/sub-daily RRULE or non-recurring master with sibling overrides:
     ;; emit single occurrence at DTSTART if not suppressed and overlapping.
     ((not supported-freq)
      (when (org-relay-ics--coarse-may-overlap-p
             dtstart coarse-dur window-start window-end)
        (pcase-let* ((zone (unless all-day
                             (org-relay-ics--resolve-dt-zone cal dtstart)))
                     (`(,ex-epochs . ,ex-dates)
                      (org-relay-ics--parse-exdates cal master))
                     (key (org-relay-ics--dtstart-key cal dtstart (or zone :local)))
                     (local-date (format "%04d%02d%02d"
                                         (org-relay-ics--dt-year dtstart)
                                         (org-relay-ics--dt-month dtstart)
                                         (org-relay-ics--dt-day dtstart)))
                     (start-ep (unless all-day
                                 (org-relay-ics--encode-dt cal dtstart
                                                           (or zone :local)))))
          (unless (or (gethash key overrides)
                      (and (not all-day) (gethash local-date override-date-keys))
                      (gethash local-date ex-dates)
                      (and start-ep (gethash start-ep ex-epochs)))
            (let* ((built (org-relay-ics--build-single-event
                           cal master (concat uid "_" key)))
                   (bounds (plist-get built :bounds)))
              (when (org-relay-ics--overlaps-window-p
                     (car bounds) (cdr bounds) window-start window-end)
                (list built)))))))
     ;; Supported DAILY/WEEKLY/MONTHLY/YEARLY RRULE.
     (t
      (let* ((until-dt (plist-get rrule :until))
             (until-coarse
              (when until-dt
                (if (org-relay-ics--dt-utc-p until-dt)
                    (org-relay-ics--dt-coarse-utc until-dt)
                  (org-relay-ics--utc-epoch
                   (org-relay-ics--dt-year until-dt)
                   (org-relay-ics--dt-month until-dt)
                   (org-relay-ics--dt-day until-dt)
                   23 59 59)))))
        ;; O(1) UNTIL early-exit before resolving IANA timezones or iterating.
        (if (and until-coarse
                 (< (+ until-coarse coarse-dur margin) window-start))
            nil
          (let* ((local-tz (org-relay-ics--local-zone))
                 (zone (unless all-day
                         (org-relay-ics--resolve-dt-zone cal dtstart)))
                 (span-spec (org-relay-ics--event-span-spec
                             cal master dtstart zone))
                 (max-dur-days (ceiling (plist-get span-spec :max-secs) 86400))
                 (sy (org-relay-ics--dt-year dtstart))
                 (sm (org-relay-ics--dt-month dtstart))
                 (sd (org-relay-ics--dt-day dtstart))
                 (h (org-relay-ics--dt-hour dtstart))
                 (mi (org-relay-ics--dt-minute dtstart))
                 (s (org-relay-ics--dt-second dtstart))
                 (dtstart-abs (calendar-absolute-from-gregorian (list sm sd sy)))
                 (wkst (plist-get rrule :wkst))
                 (week0-start (- dtstart-abs
                                 (mod (- (calendar-day-of-week (list sm sd sy))
                                         wkst)
                                      7)))
                 (interval (plist-get rrule :interval))
                 (count (plist-get rrule :count))
                 (byday (plist-get rrule :byday))
                 (bymonthday (plist-get rrule :bymonthday))
                 (bymonth (plist-get rrule :bymonth))
                 (bysetpos (plist-get rrule :bysetpos))
                 (until-abs
                  (when until-dt
                    (calendar-absolute-from-gregorian
                     (list (org-relay-ics--dt-month until-dt)
                           (org-relay-ics--dt-day until-dt)
                           (org-relay-ics--dt-year until-dt)))))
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
                     (t
                      (org-relay-ics--encode-tuple
                       (org-relay-ics--dt-year until-dt)
                       (org-relay-ics--dt-month until-dt)
                       (org-relay-ics--dt-day until-dt)
                       (org-relay-ics--dt-hour until-dt)
                       (org-relay-ics--dt-minute until-dt)
                       (org-relay-ics--dt-second until-dt)
                       zone)))))
                 (w-start-abs (+ org-relay-ics--unix-epoch-abs
                                 (floor window-start 86400)))
                 (w-end-abs (+ org-relay-ics--unix-epoch-abs
                               (floor window-end 86400)))
                 (target-abs (- w-start-abs max-dur-days 2))
                 (k (if count
                        0
                      (org-relay-ics--rrule-start-period
                       freq interval sy sm dtstart-abs week0-start target-abs)))
                 (ex-pair (org-relay-ics--parse-exdates cal master))
                 (ex-epochs (car ex-pair))
                 (ex-dates (cdr ex-pair))
                 (emitted-count 0)
                 (iters 0)
                 (done (and count (<= count 0)))
                 (results nil))
            (while (and (not done) (< iters org-relay-ics--max-rrule-periods))
              (let ((period-abs (org-relay-ics--rrule-period-dates
                                 freq k interval sy sm sd dtstart-abs
                                 week0-start byday bymonthday bymonth
                                 bysetpos)))
                (dolist (cand-abs period-abs)
                  (unless (or done (< cand-abs dtstart-abs))
                    (cond
                     ;; Past all-day UNTIL date.
                     ((and all-day until-abs (> cand-abs until-abs))
                      (setq done t))
                     ;; Strictly past timed UNTIL (beyond 2-day margin).
                     ((and (not all-day) until-abs (> cand-abs (+ until-abs 2)))
                      (setq done t))
                     ;; Strictly past window end (beyond 2-day margin).
                     ((> cand-abs (+ w-end-abs 2))
                      (setq done t))
                     (t
                      (let* ((near-until (and (not all-day) until-epoch
                                              (>= cand-abs (- until-abs 2))))
                             (near-window (>= (+ cand-abs max-dur-days 2)
                                              w-start-abs))
                             (greg (when (or near-until near-window)
                                     (calendar-gregorian-from-absolute cand-abs)))
                             (oy (and greg (nth 2 greg)))
                             (om (and greg (nth 0 greg)))
                             (od (and greg (nth 1 greg)))
                             (occ-start-ep
                              (when (and (not all-day) (or near-until near-window))
                                (org-relay-ics--encode-tuple
                                 oy om od h mi s zone))))
                        (if (and (not all-day) until-epoch occ-start-ep
                                 (> occ-start-ep until-epoch))
                            (setq done t)
                          ;; RFC 5545: COUNT counts before EXDATE exclusion.
                          (setq emitted-count (1+ emitted-count))
                          (when (and count (> emitted-count count))
                            (setq done t))
                          (when (and (not done) near-window)
                            (let* ((local-date (format "%04d%02d%02d" oy om od))
                                   (key (if all-day
                                            local-date
                                          (format-time-string
                                           "%Y%m%dT%H%M%SZ"
                                           (seconds-to-time occ-start-ep)
                                           t))))
                              (unless (or (gethash key overrides)
                                          (and (not all-day)
                                               (gethash local-date
                                                        override-date-keys))
                                          (gethash local-date ex-dates)
                                          (and occ-start-ep
                                               (gethash occ-start-ep ex-epochs)))
                                (let* ((start (if all-day
                                                  (cons :date
                                                        (org-relay-ics--format-ymd
                                                         oy om od))
                                                (cons :time occ-start-ep)))
                                       (end (org-relay-ics--compute-occ-end
                                             all-day cand-abs h mi s
                                             occ-start-ep zone span-spec))
                                       (bounds (org-relay-ics--item-bounds
                                                start end local-tz)))
                                  (when (org-relay-ics--overlaps-window-p
                                         (car bounds) (cdr bounds)
                                         window-start window-end)
                                    (push (list :item
                                                (org-relay-ics--vevent->item
                                                 master
                                                 (concat uid "_" key)
                                                 start end)
                                                :bounds bounds)
                                          results))))))
                          (when (and count (>= emitted-count count))
                            (setq done t))))))))
                ;; Early stop when period itself moved past window-end or UNTIL.
                (unless done
                  (let ((period-start-abs
                         (org-relay-ics--rrule-period-start-abs
                          freq k interval sy sm dtstart-abs week0-start)))
                    (when (or (> period-start-abs (+ w-end-abs 2))
                              (and until-abs (> period-start-abs (+ until-abs 2))))
                      (setq done t)))))
              (setq k (1+ k)
                    iters (1+ iters)))
            (nreverse results))))))))

(defun org-relay-ics--lookup-id (cal remote-id)
  "Resolve REMOTE-ID in parsed calendar CAL to an `org-relay-item' or `:not-found'.
Checks standalone exact `UID' match first before right-splitting
`<UID>_<YYYYMMDD[THHMMSSZ]>'."
  (let* ((groups (plist-get cal :uid-groups))
         (exact-group (and (stringp remote-id) (gethash remote-id groups))))
    (cond
     ;; Step 1: exact UID match accepted only when group is standalone & active.
     (exact-group
      (if (and (org-relay-ics--standalone-group-p exact-group)
               (not (eq (org-relay-ics--vevent-status
                         (plist-get exact-group :master))
                        :cancelled)))
          (plist-get (org-relay-ics--build-single-event
                      cal (plist-get exact-group :master) remote-id)
                     :item)
        :not-found))
     ;; Step 2: right-split <UID>_<key> and check overrides then targeted master window.
     ((and (stringp remote-id)
           (string-match org-relay-ics--remote-id-split-regexp remote-id))
      (let* ((uid (match-string 1 remote-id))
             (key (match-string 2 remote-id))
             (group (gethash uid groups)))
        (if (null group)
            :not-found
          (let ((ov (gethash key (plist-get group :overrides))))
            (cond
             (ov
              (if (eq (org-relay-ics--vevent-status ov) :cancelled)
                  :not-found
                (plist-get (org-relay-ics--build-single-event
                            cal ov remote-id)
                           :item)))
             (t
              (let ((master (plist-get group :master)))
                (if (or (null master)
                        (eq (org-relay-ics--vevent-status master) :cancelled))
                    :not-found
                  (let* ((dtstart (gethash :dtstart-parsed master))
                         (all-day (org-relay-ics--dt-all-day dtstart))
                         (key-dt (org-relay-ics--parse-dt key nil)))
                    (if (or (null key-dt)
                            (not (eq all-day (org-relay-ics--dt-all-day key-dt))))
                        :not-found
                      (let* ((local-tz (org-relay-ics--local-zone))
                             (w-pair
                              (if all-day
                                  (let ((t-abs (calendar-absolute-from-gregorian
                                                (list (org-relay-ics--dt-month key-dt)
                                                      (org-relay-ics--dt-day key-dt)
                                                      (org-relay-ics--dt-year key-dt)))))
                                    (cons (org-relay-ics--local-midnight
                                           (1- t-abs) local-tz)
                                          (org-relay-ics--local-midnight
                                           (+ t-abs 2) local-tz)))
                                (let ((t-ep (org-relay-ics--dt-coarse-utc key-dt)))
                                  (cons (- t-ep 86400) (+ t-ep 86400)))))
                             (occs (org-relay-ics--expand-master
                                    cal uid master
                                    (plist-get group :overrides)
                                    (plist-get group :override-date-keys)
                                    (car w-pair) (cdr w-pair)))
                             (hit (cl-find-if
                                   (lambda (rec)
                                     (equal (org-relay-item-remote-id
                                             (plist-get rec :item))
                                            remote-id))
                                   occs)))
                        (if hit (plist-get hit :item) :not-found))))))))))))
     (t :not-found))))

(defun org-relay-ics--expand-calendar (cal window-start window-end prior-seen-set)
  "Expand parsed CAL over `[WINDOW-START, WINDOW-END)' with PRIOR-SEEN-SET.
Return `(:items ITEMS :seen SEEN :deleted-ids DELETED-IDS)'."
  (let ((groups (plist-get cal :uid-groups))
        (items nil)
        (seen nil)
        (deleted-ids nil))
    (dolist (uid (plist-get cal :uid-order))
      (let* ((group (gethash uid groups))
             (master (plist-get group :master))
             (overrides (plist-get group :overrides))
             (ov-date-keys (plist-get group :override-date-keys)))
        (if (org-relay-ics--standalone-group-p group)
            ;; Standalone VEVENT.
            (let* ((status (org-relay-ics--vevent-status master))
                   (dtstart (gethash :dtstart-parsed master))
                   (coarse-dur (org-relay-ics--coarse-max-dur-secs master dtstart))
                   (in-seen (and prior-seen-set (gethash uid prior-seen-set))))
              (when (or in-seen
                        (org-relay-ics--coarse-may-overlap-p
                         dtstart coarse-dur window-start window-end))
                (let* ((built (org-relay-ics--build-single-event cal master uid))
                       (bounds (plist-get built :bounds))
                       (overlaps (org-relay-ics--overlaps-window-p
                                  (car bounds) (cdr bounds)
                                  window-start window-end)))
                  (if (eq status :cancelled)
                      (when (or overlaps in-seen)
                        (push uid deleted-ids))
                    (when overlaps
                      (push (plist-get built :item) items)
                      (push (list uid (car bounds) (cdr bounds)) seen))))))
          ;; Recurring master (if active) + RECURRENCE-ID overrides.
          (when (and master
                     (not (eq (org-relay-ics--vevent-status master) :cancelled)))
            (dolist (rec (org-relay-ics--expand-master
                          cal uid master overrides ov-date-keys
                          window-start window-end))
              (let ((it (plist-get rec :item))
                    (bounds (plist-get rec :bounds)))
                (push it items)
                (push (list (org-relay-item-remote-id it)
                            (car bounds) (cdr bounds))
                      seen))))
          (dolist (key (reverse (plist-get group :override-order)))
            (let* ((ov (gethash key overrides))
                   (ov-id (concat uid "_" key))
                   (status (org-relay-ics--vevent-status ov))
                   (dtstart (gethash :dtstart-parsed ov))
                   (coarse-dur (org-relay-ics--coarse-max-dur-secs ov dtstart))
                   (in-seen (and prior-seen-set (gethash ov-id prior-seen-set))))
              (when (or in-seen
                        (org-relay-ics--coarse-may-overlap-p
                         dtstart coarse-dur window-start window-end))
                (let* ((built (org-relay-ics--build-single-event cal ov ov-id))
                       (bounds (plist-get built :bounds))
                       (overlaps (org-relay-ics--overlaps-window-p
                                  (car bounds) (cdr bounds)
                                  window-start window-end)))
                  (if (eq status :cancelled)
                      (when (or overlaps in-seen)
                        (push ov-id deleted-ids))
                    (when overlaps
                      (push (plist-get built :item) items)
                      (push (list ov-id (car bounds) (cdr bounds))
                            seen))))))))))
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

(cl-defmethod org-relay-backend-pull ((backend org-relay-ics) cursor)
  "Pull calendar occurrences for BACKEND within its rolling window.
Reconciles vanished in-window IDs from CURSOR in RAM with zero extra
HTTP requests and returns a `:delta' pull plist."
  (let* ((fetched (org-relay-ics--fetch-raw backend))
         (cal (org-relay-ics--parse-ics (plist-get fetched :bytes)
                                        (plist-get fetched :display)))
         (url-hash (plist-get fetched :url-hash))
         (window (org-relay-ics--compute-window
                  (funcall (org-relay-ics-now-fn backend))
                  (org-relay-ics-days-back backend)
                  (org-relay-ics-days-forward backend)))
         (w-start (car window))
         (w-end (cdr window))
         (cursor-valid (and (listp cursor)
                            (equal (plist-get cursor :url-hash) url-hash)
                            (listp (plist-get cursor :seen))))
         (prior-seen (when cursor-valid (plist-get cursor :seen)))
         (prior-seen-set (when prior-seen
                           (let ((ht (make-hash-table :test #'equal)))
                             (dolist (entry prior-seen)
                               (when (and (listp entry) (stringp (car entry)))
                                 (puthash (car entry) t ht)))
                             ht)))
         (expanded (org-relay-ics--expand-calendar
                    cal w-start w-end prior-seen-set))
         (active-items (plist-get expanded :items))
         (active-seen (plist-get expanded :seen))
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
      (when (and (listp entry) (= (length entry) 3)
                 (stringp (nth 0 entry))
                 (integerp (nth 1 entry))
                 (integerp (nth 2 entry)))
        (let ((id (nth 0 entry))
              (s (nth 1 entry))
              (e (nth 2 entry)))
          (when (and (not (gethash id active-set))
                     (not (gethash id deleted-set))
                     (org-relay-ics--overlaps-window-p s e w-start w-end))
            (let ((found (org-relay-ics--lookup-id cal id)))
              (if (org-relay-item-p found)
                  (progn
                    (puthash id t active-set)
                    (push found extra-items))
                (puthash id t deleted-set)
                (push id extra-deleted)))))))
    (list :kind :delta
          :items (append active-items (nreverse extra-items))
          :deleted-ids (append deleted-ids (nreverse extra-deleted))
          :next-cursor (list :url-hash url-hash
                             :seen active-seen))))

(cl-defmethod org-relay-backend-get ((backend org-relay-ics) remote-id)
  "Fetch BACKEND's feed once and resolve REMOTE-ID (even outside window)."
  (let* ((fetched (org-relay-ics--fetch-raw backend))
         (cal (org-relay-ics--parse-ics (plist-get fetched :bytes)
                                        (plist-get fetched :display))))
    (org-relay-ics--lookup-id cal remote-id)))

(provide 'org-relay-ics)

;;; org-relay-ics.el ends here
