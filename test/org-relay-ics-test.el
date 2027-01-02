;;; org-relay-ics-test.el --- ERT tests for org-relay-ics -*- lexical-binding: t; -*-

;; Copyright (C) 2026 Cash Prokop-Weaver

;; Author: Cash Prokop-Weaver <cashbweaver@gmail.com>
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

;; Literate ERT suite for `org-relay-ics' covering URL normalization,
;; secret redaction, binary-safe UTF-8 unfolding, RFC 5545 parsing,
;; timezone and DST resolution, bounded-window `RRULE'/`EXDATE'/
;; `RECURRENCE-ID' expansion, end-to-end `org-relay-sync-source' with
;; in-RAM `:seen' reconciliation, `org-relay-sync-item-at-point', and
;; gated `plz' adapter behavior.

;;; Code:

(require 'ert)
(require 'cl-lib)
(require 'subr-x)
(require 'org-relay)
(require 'org-relay-ics)
(require 'org-relay-test-helpers)

(declare-function make-plz-response "plz" (&rest rest))
(declare-function make-plz-error "plz" (&rest rest))

;;; Section 1: Inline RFC 5545 builders and scripted test harness

(defun org-relay-ics-test--utc (year month day &optional hour minute second)
  "Return an Emacs time value for UTC YEAR MONTH DAY HOUR MINUTE SECOND."
  (encode-time (list (or second 0) (or minute 0) (or hour 0)
                     day month year nil -1 t)))

(cl-defun org-relay-ics-test--vevent
    (&key uid dtstart dtstart-params dtend dtend-params duration rrule
          exdates recid recid-params summary description location
          x-google-conference status last-modified sequence)
  "Build an RFC 5545 VEVENT string with CRLF line endings."
  (let ((lines (list "BEGIN:VEVENT")))
    (pcase-dolist (`(,prop ,val ,params)
                   `(("UID" ,uid nil)
                     ("DTSTART" ,dtstart ,dtstart-params)
                     ("DTEND" ,dtend ,dtend-params)
                     ("DURATION" ,duration nil)
                     ("RRULE" ,rrule nil)
                     ("RECURRENCE-ID" ,recid ,recid-params)
                     ("SUMMARY" ,summary nil)
                     ("DESCRIPTION" ,description nil)
                     ("LOCATION" ,location nil)
                     ("X-GOOGLE-CONFERENCE" ,x-google-conference nil)
                     ("STATUS" ,status nil)
                     ("LAST-MODIFIED" ,last-modified nil)
                     ("SEQUENCE" ,(when sequence (format "%s" sequence)) nil)))
      (when val
        (push (concat prop (if params (concat ";" params) "") ":" val) lines)))
    (dolist (ex exdates)
      (push (if (string-prefix-p "EXDATE" ex) ex (concat "EXDATE:" ex)) lines))
    (push "END:VEVENT" lines)
    (string-join (nreverse lines) "\r\n")))

(cl-defun org-relay-ics-test--vcal (&key events vtimezones x-wr-timezone)
  "Wrap EVENTS and optional VTIMEZONES/X-WR-TIMEZONE into a VCALENDAR string."
  (concat
   (string-join
    (append '("BEGIN:VCALENDAR" "VERSION:2.0" "PRODID:-//org-relay-ics//test//EN")
            (when x-wr-timezone (list (concat "X-WR-TIMEZONE:" x-wr-timezone)))
            vtimezones
            events
            '("END:VCALENDAR"))
    "\r\n")
   "\r\n"))

(cl-defun org-relay-ics-test--mock-backend
    (handler &key (url "https://cal.example.com/private/secret-tok/basic.ics")
             headers (days-back 7) (days-forward 30)
             (now (org-relay-ics-test--utc 2026 5 10 12 0 0)))
  "Create `(BACKEND . GET-CALLS)' backed by recording HTTP HANDLER."
  (let ((calls nil))
    (cons
     (org-relay-ics-create
      :url url :headers headers
      :days-back days-back :days-forward days-forward
      :now-fn (lambda () now)
      :http-fn (lambda (req-url req-headers)
                 (push (list :method 'get :url req-url :headers req-headers) calls)
                 (funcall handler req-url req-headers)))
     (lambda () (reverse calls)))))

(defun org-relay-ics-test--pull (ics &rest args)
  "Pull full result plist from static ICS using mock backend ARGS."
  (org-relay-backend-pull
   (car (apply #'org-relay-ics-test--mock-backend
               (lambda (_u _h) (list :status 200 :body ics))
               args))
   nil))

(defun org-relay-ics-test--pull-items (ics &rest args)
  "Pull `:items' from static ICS using mock backend ARGS."
  (plist-get (apply #'org-relay-ics-test--pull ics args) :items))

(defun org-relay-ics-test--ids-with-prefix (items prefix)
  "Return `remote-id's in ITEMS starting with PREFIX."
  (cl-remove-if-not (lambda (id) (string-prefix-p prefix id))
                    (mapcar #'org-relay-item-remote-id items)))

(defun org-relay-ics-test--by-id (items)
  "Index ITEMS in an `equal' hash table keyed by `remote-id'."
  (let ((ht (make-hash-table :test #'equal)))
    (dolist (it items) (puthash (org-relay-item-remote-id it) it ht))
    ht))

(defun org-relay-ics-test--expect-error (fn reason &optional forbidden)
  "Call FN, assert `org-relay-source-error' with REASON, and check FORBIDDEN leaks."
  (let* ((err (should-error (funcall fn) :type 'org-relay-source-error))
         (rendered (format "%S" err)))
    (should (eq (plist-get (cddr err) :reason) reason))
    (dolist (secret forbidden)
      (should-not (string-search secret rendered)))
    err))

;;; Section 2: URL normalization, secret redaction, headers, and local files

(ert-deftest org-relay-ics-url-scheme-normalization-and-validation ()
  "Schemes normalize case-insensitively; forbidden chars and unknown schemes fail."
  (let ((org-relay-ics--timezone t)
        (empty-cal (org-relay-ics-test--vcal)))
    (pcase-dolist (`(,in . ,out)
                   '(("webcal://cal.example.com/feed.ics"
                      . "https://cal.example.com/feed.ics")
                     ("WEBCALS://cal.example.com/feed.ics"
                      . "https://cal.example.com/feed.ics")
                     ("HTTPS://cal.example.com/feed.ics"
                      . "https://cal.example.com/feed.ics")
                     ("HTTP://cal.example.com:8080/feed.ics"
                      . "http://cal.example.com:8080/feed.ics")))
      (pcase-let* ((`(,be . ,calls)
                    (org-relay-ics-test--mock-backend
                     (lambda (_u _h) (list :status 200 :body empty-cal))
                     :url in)))
        (org-relay-backend-pull be nil)
        (should (org-relay-test-calls-p (funcall calls)
                  :count 1 :nth (list 0 :url out)))))
    (dolist (bad (list "ftp://cal.example.com/feed.ics"
                       "https://cal.example.com/feed.ics\r\nX-Evil: 1"
                       "https://cal.example.com/feed.ics\nX-Evil: 1"
                       "https://cal.example.com/\"quoted\""
                       "https:///no-host.ics"
                       "file://remote.example.com/etc/passwd"
                       "file://localhost"
                       (lambda () "   ")))
      (let ((be (org-relay-ics-create
                 :url bad
                 :http-fn (lambda (&rest _) (error "Should not call HTTP")))))
        (org-relay-ics-test--expect-error
         (lambda () (org-relay-backend-pull be nil))
         :invalid-url '("X-Evil" "quoted"))))
    ;; Constructor validation rejects bad types, blank URLs, and negative windows.
    (dolist (bad-args '((:url "")
                        (:url "   ")
                        (:url 42)
                        (:url "https://cal.example.com/a.ics" :days-back -1)
                        (:url "https://cal.example.com/a.ics" :days-back "7")
                        (:url "https://cal.example.com/a.ics" :days-forward -3)
                        (:url "https://cal.example.com/a.ics" :headers "bad")
                        (:url "https://cal.example.com/a.ics" :http-fn "bad")
                        (:url "https://cal.example.com/a.ics" :now-fn 123)))
      (should-error (apply #'org-relay-ics-create bad-args) :type 'error))))

(ert-deftest org-relay-ics-secret-redaction-and-http-error-classification ()
  "Errors redact userinfo, path, query, body, and headers while classifying status."
  (let* ((process-environment
          (append
           '("ORG_RELAY_ICS_TEST_URL=https://alice:s3cr3tpass@cal.example.com:8443/private/magic-token-99/basic.ics?key=supersecret"
             "ORG_RELAY_ICS_TEST_AUTH=Bearer header-secret-77")
           process-environment))
         (status-to-return 401)
         (be (org-relay-ics-create
              :url (lambda () (getenv "ORG_RELAY_ICS_TEST_URL"))
              :headers (lambda ()
                         (list (cons "Authorization"
                                     (getenv "ORG_RELAY_ICS_TEST_AUTH"))))
              :http-fn (lambda (_u _h)
                         (list :status status-to-return
                               :body "LeakBodySecretToken")))))
    ;; Struct printing never exposes lazy secrets.
    (let ((printed (prin1-to-string be)))
      (dolist (s '("s3cr3tpass" "magic-token-99" "header-secret-77"))
        (should-not (string-search s printed))))
    ;; Status code classification + redaction (keeps non-default port 8443 only).
    (pcase-dolist (`(,code . ,reason)
                   '((401 . :auth) (403 . :auth)
                     (404 . :not-found) (410 . :not-found)
                     (429 . :rate-limited)
                     (500 . :server-error) (503 . :server-error)))
      (setq status-to-return code)
      (let ((err (org-relay-ics-test--expect-error
                  (lambda () (org-relay-backend-pull be nil))
                  reason
                  '("alice" "s3cr3tpass" "magic-token-99"
                    "supersecret" "header-secret-77" "LeakBodySecretToken"))))
        (should (string-search "https://cal.example.com:8443" (cadr err)))))
    ;; Default ports 443 and 80 are omitted from display URL.
    (should (equal (org-relay-ics--redact-url
                    "https://user:pw@cal.example.com:443/secret?x=1")
                   "https://cal.example.com"))
    (should (equal (org-relay-ics--redact-url "http://cal.example.com:80/secret")
                   "http://cal.example.com"))
    ;; Invalid headers reject CRLF and colon in name without leaking secret value.
    (dolist (bad-hdrs '((("Bad:Name" . "secret-hdr-val"))
                        (("Authorization" . "Bearer abc\r\nX-Inject: 1"))
                        (("" . "secret-hdr-val"))
                        (("X-Ok" . 123))))
      (let ((hdr-be (org-relay-ics-create
                     :url "https://cal.example.com/a.ics"
                     :headers bad-hdrs
                     :http-fn (lambda (&rest _) (error "Should not call HTTP")))))
        (org-relay-ics-test--expect-error
         (lambda () (org-relay-backend-pull hdr-be nil))
         :invalid-headers '("secret-hdr-val" "X-Inject"))))))

(ert-deftest org-relay-ics-local-file-and-file-url-without-plz ()
  "Local plain paths and UTF-8 `file://' URLs read bytes literally without `plz'."
  (let* ((org-relay-ics--timezone t)
         (dir (make-temp-file "org-relay-ics-local-" t))
         (path (expand-file-name "café cal.ics" dir))
         (ics-bytes
          (encode-coding-string
           (org-relay-ics-test--vcal
            :events (list (org-relay-ics-test--vevent
                           :uid "local-1"
                           :dtstart "20260510T100000Z"
                           :dtend "20260510T110000Z"
                           :summary "Local Café")))
           'utf-8)))
    (unwind-protect
        (progn
          (let ((coding-system-for-write 'binary))
            (with-temp-file path
              (set-buffer-multibyte nil)
              (insert ics-bytes)))
          ;; Plain path and UTF-8 `file:///' / `file://localhost/...' never load `plz'.
          (let* ((plz-loaded-before (featurep 'plz))
                 (encoded (replace-regexp-in-string
                           "café cal\\.ics" "caf%C3%A9%20cal.ics"
                           path t t))
                 (file-url (concat "FILE://LOCALHOST" encoded))
                 (empty-host-url (concat "file://" encoded)))
            (dolist (target (list path file-url empty-host-url))
              (let* ((be (org-relay-ics-create
                          :url target
                          :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12))
                          :http-fn (lambda (&rest _) (error "HTTP must not run"))))
                     (item (car (plist-get (org-relay-backend-pull be nil) :items))))
                (unless plz-loaded-before
                  (should-not (featurep 'plz)))
                (should (org-relay-test-item-p item
                          :remote-id "local-1" :title "Local Café")))))
          ;; Missing local file -> `:file-error' with basename only.
          (let* ((be-miss (org-relay-ics-create
                           :url (expand-file-name "missing-secret-cal.ics" dir)))
                 (err (org-relay-ics-test--expect-error
                       (lambda () (org-relay-backend-pull be-miss nil))
                       :file-error (list dir))))
            (should (string-search "missing-secret-cal.ics" (cadr err)))))
      (delete-directory dir t))))

;;; Section 3: Binary-safe UTF-8 unfolding, captive-portal guard, and parser

(ert-deftest org-relay-ics-unfolds-mid-utf8-raw-bytes-bom-and-plz-multibyte ()
  "UTF-8 BOM and folds splitting multi-byte UTF-8 decode cleanly from raw bytes."
  (let* ((org-relay-ics--timezone t)
         ;; Split 2-byte UTF-8 for é (\303\251) across CRLF+SP and LF+TAB!
         (raw-unibyte
          (concat "\357\273\277"
                  "BEGIN:VCALENDAR\r\nVERSION:2.0\r\n"
                  "BEGIN:VEVENT\r\nUID:utf8-fold\r\n"
                  "DTSTART:20260510T100000Z\r\n"
                  "SUMMARY:Caf\303\r\n \251 r\303\n\t\251sum\303\r\n \251\r\n"
                  "END:VEVENT\r\nEND:VCALENDAR\r\n"))
         ;; Simulate `plz' `:as response :decode nil' returning raw 8-bit multibyte.
         (plz-multibyte
          (with-temp-buffer
            (insert (decode-coding-string raw-unibyte 'no-conversion))
            (buffer-string))))
    (should (multibyte-string-p plz-multibyte))
    (should (string-match-p "[\200-\377]" plz-multibyte))
    (dolist (payload (list raw-unibyte plz-multibyte))
      (let ((items (org-relay-ics-test--pull-items payload)))
        (should (= (length items) 1))
        (should (org-relay-test-item-p (car items)
                  :remote-id "utf8-fold" :title "Café résumé"))))))

(ert-deftest org-relay-ics-captive-portal-and-truncated-feed-guard ()
  "HTML captive portals, empty bodies, and unclosed VCALENDAR signal `:invalid-ics'."
  (let ((org-relay-ics--timezone t))
    (dolist (bad '("<html><body>Sign in to Wi-Fi</body></html>"
                   ""
                   "BEGIN:VCALENDAR\r\nBEGIN:VEVENT\r\nUID:cut\r\nDTSTART:20260510T100000Z\r\n"))
      (org-relay-ics-test--expect-error
       (lambda () (org-relay-ics-test--pull bad))
       :invalid-ics))))

(ert-deftest org-relay-ics-quoted-params-valarm-isolation-unescape-and-extras ()
  "Parser handles quoted params, VALARM isolation, single-pass unescape, and extras."
  (let* ((org-relay-ics--timezone t)
         (ics
          (concat
           "begin:vcalendar\r\n"
           "begin:vevent\r\n"
           "uid:rich-1\r\n"
           "dtstart;tzid=\"America/Los_Angeles\":20260510T090000\r\n"
           "duration:PT1H\r\n"
           "summary;altrep=\"\";language=\"en\":Sync: Q2\\, Team\\; A\\\\nB\\nLine2\r\n"
           "description:Line 1\\nLine 2\\NComma\\, Semi\\; Slash\\\\Done\r\n"
           "location:Room 4B\\nBuilding 2\\, HQ\r\n"
           "url:https://example.com/event/rich-1\r\n"
           "conference;value=uri;label=\"Phone: +1;2,3\":tel:+1-555-0100\r\n"
           "conference;value=uri;feature=video;label=\"Room: A;1,2\":https://meet.example.com/r1\r\n"
           "x-google-conference:https://meet.google.com/fallback\r\n"
           "categories:Work\\, Inc,Ops\\\\,Team\r\n"
           "categories:Team,Planning\r\n"
           "status:TENTATIVE\r\n"
           "last-modified:20260509T180000Z\r\n"
           "sequence:3\r\n"
           "BEGIN:VALARM\r\nACTION:DISPLAY\r\n"
           "SUMMARY:Alarm title must not leak\r\n"
           "DESCRIPTION:Alarm body must not leak\r\n"
           "DURATION:PT15M\r\nEND:VALARM\r\n"
           "end:vevent\r\n"
           ;; X-GOOGLE-CONFERENCE fallback, blank summary -> "(No title)".
           "BEGIN:VEVENT\r\nUID:rich-2\r\nDTSTART:20260510T120000Z\r\n"
           "SUMMARY:   \r\nCONFERENCE:tel:+1-555-0199\r\n"
           "X-GOOGLE-CONFERENCE:https://meet.google.com/abc-defg-hij\r\n"
           "SEQUENCE:7\r\nEND:VEVENT\r\n"
           ;; Non-HTTP CONFERENCE fallback when X-GOOGLE-CONFERENCE absent.
           "BEGIN:VEVENT\r\nUID:rich-3\r\nDTSTART:20260510T130000Z\r\n"
           "SUMMARY:Dial-in only\r\nCONFERENCE:tel:+1-555-0199\r\nEND:VEVENT\r\n"
           ;; Malformed events (blank UID or missing DTSTART) are silently skipped.
           "BEGIN:VEVENT\r\nUID:   \r\nDTSTART:20260510T140000Z\r\nSUMMARY:No UID\r\nEND:VEVENT\r\n"
           "BEGIN:VEVENT\r\nUID:no-start\r\nSUMMARY:Missing DTSTART\r\nEND:VEVENT\r\n"
           "end:vcalendar\r\n"))
         (items (org-relay-ics-test--pull-items ics)))
    (should (= (length items) 3))
    (should (org-relay-test-item-p (nth 0 items)
              :remote-id "rich-1"
              :revision "20260509T180000Z"
              :read-only-fields :all
              :title "Sync: Q2, Team; A\\nB Line2"
              :status :tentative
              :start (org-relay-test-time 2026 5 10 16 0)
              :end (org-relay-test-time 2026 5 10 17 0)
              :body "Line 1\nLine 2\nComma, Semi; Slash\\Done"
              :tags '("Work, Inc" "Ops\\" "Team" "Planning")
              :extras '((location . "Room 4B, Building 2, HQ")
                        (url . "https://example.com/event/rich-1")
                        (conference-url . "https://meet.example.com/r1"))))
    (should (org-relay-test-item-p (nth 1 items)
              :remote-id "rich-2" :revision "7" :title "(No title)"
              :status :open :end nil :body nil
              :extras '((conference-url . "https://meet.google.com/abc-defg-hij"))))
    (should (org-relay-test-item-p (nth 2 items)
              :remote-id "rich-3"
              :extras '((conference-url . "tel:+1-555-0199"))))))

;;; Section 4: Timezones, DST, all-day/timed spans, DURATION, and window edges

(ert-deftest org-relay-ics-timezone-resolution-chain ()
  "Resolves Windows TZID, /vendor/version/, X-LIC-LOCATION, TZOFFSETTO, and X-WR-TIMEZONE."
  (let* ((org-relay-ics--timezone "America/New_York")
         (vtzs
          (list
           (string-join
            '("BEGIN:VTIMEZONE" "TZID:Custom-Chicago-Alias"
              "X-LIC-LOCATION:America/Chicago"
              "BEGIN:STANDARD" "DTSTART:19701101T020000"
              "TZOFFSETFROM:-0500" "TZOFFSETTO:-0600" "END:STANDARD"
              "END:VTIMEZONE")
            "\r\n")
           (string-join
            '("BEGIN:VTIMEZONE" "TZID:Custom-Offset-Zone"
              "BEGIN:STANDARD" "DTSTART:19700101T000000"
              "TZOFFSETFROM:+0400" "TZOFFSETTO:+0400" "END:STANDARD"
              "BEGIN:STANDARD" "DTSTART:20141026T020000"
              "TZOFFSETFROM:+0400" "TZOFFSETTO:+0300" "END:STANDARD"
              "END:VTIMEZONE")
            "\r\n")
           (string-join
            '("BEGIN:VTIMEZONE" "TZID:(UTC+03:00) Custom:Colon"
              "BEGIN:STANDARD" "DTSTART:19700101T000000"
              "TZOFFSETTO:+0300" "END:STANDARD" "END:VTIMEZONE")
            "\r\n")
           (string-join
            '("BEGIN:VTIMEZONE" "TZID:CustomZone2"
              "BEGIN:STANDARD" "DTSTART:19700101T000000"
              "TZOFFSETTO:+0530" "END:STANDARD" "END:VTIMEZONE")
            "\r\n")))
         (ics
          (org-relay-ics-test--vcal
           :x-wr-timezone "Asia/Tokyo"
           :vtimezones vtzs
           :events
           (list
            ;; Windows TZID -> America/Los_Angeles (PDT = UTC-7).
            (org-relay-ics-test--vevent
             :uid "tz-win" :dtstart "20260510T090000"
             :dtstart-params "TZID=\"Pacific Standard Time\"" :summary "Windows PST")
            ;; Generic /vendor/version/ prefix -> America/New_York (EDT = UTC-4).
            (org-relay-ics-test--vevent
             :uid "tz-vendor" :dtstart "20260510T090000"
             :dtstart-params "TZID=/mozilla.org/20050126_1/America/New_York"
             :summary "Vendor prefix")
            ;; VTIMEZONE X-LIC-LOCATION -> America/Chicago (CDT = UTC-5).
            (org-relay-ics-test--vevent
             :uid "tz-lic" :dtstart "20260510T090000"
             :dtstart-params "TZID=Custom-Chicago-Alias" :summary "X-LIC-LOCATION")
            ;; VTIMEZONE latest STANDARD TZOFFSETTO (+0300, NOT older +0400).
            (org-relay-ics-test--vevent
             :uid "tz-std" :dtstart "20260510T090000"
             :dtstart-params "TZID=Custom-Offset-Zone" :summary "Latest STANDARD")
            ;; Unknown TZID falls back to X-WR-TIMEZONE (Asia/Tokyo = UTC+9).
            (org-relay-ics-test--vevent
             :uid "tz-xwr" :dtstart "20260510T180000"
             :dtstart-params "TZID=Unknown/Mystery_Zone" :summary "X-WR-TIMEZONE")
            ;; Floating time uses local TZ (America/New_York = UTC-4).
            (org-relay-ics-test--vevent
             :uid "tz-float" :dtstart "20260510T090000" :summary "Floating local")
            ;; Quoted TZID containing literal `:' resolves via VTIMEZONE.
            (org-relay-ics-test--vevent
             :uid "tz-quoted-colon" :dtstart "20260510T090000"
             :dtstart-params "TZID=\"(UTC+03:00) Custom:Colon\""
             :summary "Quoted colon TZID")
            ;; UTC alias TZID=Etc/UTC and TZID=UTC+0.
            (org-relay-ics-test--vevent
             :uid "tz-utc" :dtstart "20260510T090000"
             :dtstart-params "TZID=Etc/UTC" :summary "UTC alias")
            (org-relay-ics-test--vevent
             :uid "tz-utc0" :dtstart "20260510T090000"
             :dtstart-params "TZID=UTC+0" :summary "UTC+0 alias")
            ;; Digit-suffixed custom TZID uses VTIMEZONE (+0530), not POSIX -0200.
            (org-relay-ics-test--vevent
             :uid "tz-digit" :dtstart "20260510T090000"
             :dtstart-params "TZID=CustomZone2" :summary "Digit custom TZID"))))
         (items (org-relay-ics-test--pull-items ics)))
    (should (equal (mapcar #'org-relay-item-start items)
                   (list (org-relay-test-time 2026 5 10 16 0)
                         (org-relay-test-time 2026 5 10 13 0)
                         (org-relay-test-time 2026 5 10 14 0)
                         (org-relay-test-time 2026 5 10 6 0)
                         (org-relay-test-time 2026 5 10 9 0)
                         (org-relay-test-time 2026 5 10 13 0)
                         (org-relay-test-time 2026 5 10 6 0)
                         (org-relay-test-time 2026 5 10 9 0)
                         (org-relay-test-time 2026 5 10 9 0)
                         (org-relay-test-time 2026 5 10 3 30))))))

(ert-deftest org-relay-ics-all-day-duration-dst-and-zero-duration-window ()
  "Handles all-day exclusive DTEND, DURATION DST semantics, and half-open boundaries."
  (let* ((org-relay-ics--timezone t)
         (now (org-relay-ics-test--utc 2026 3 8 12 0 0))
         (ics
          (org-relay-ics-test--vcal
           :events
           (list
            (org-relay-ics-test--vevent
             :uid "ad-1" :dtstart "20260308" :dtstart-params "VALUE=DATE"
             :dtend "20260309" :dtend-params "VALUE=DATE" :summary "One day")
            (org-relay-ics-test--vevent
             :uid "ad-3" :dtstart "20260308" :dtend "20260311" :summary "Three days")
            (org-relay-ics-test--vevent
             :uid "ad-mismatch" :dtstart "20260308"
             :dtend "20260309T120000Z" :summary "Mismatched")
            (org-relay-ics-test--vevent
             :uid "ad-dur" :dtstart "20260308" :duration "P1W" :summary "Week")
            ;; Timed DURATION:P2D across spring-forward preserves 09:00 wall clock.
            (org-relay-ics-test--vevent
             :uid "dur-dst-days"
             :dtstart "20260307T090000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "P2D" :summary "DST nominal days")
            ;; Timed DURATION:PT48H across spring-forward adds exact 48 hours.
            (org-relay-ics-test--vevent
             :uid "dur-dst-hours"
             :dtstart "20260307T090000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "PT48H" :summary "DST exact hours")
            (org-relay-ics-test--vevent
             :uid "dur-zero" :dtstart "20260308T000000Z" :duration "PT0S"
             :summary "Zero at window start")
            (org-relay-ics-test--vevent
             :uid "dur-neg" :dtstart "20260308T050000Z" :duration "-PT30M"
             :summary "Negative dur")
            ;; Zero-duration at exact window-end -> EXCLUDED.
            (org-relay-ics-test--vevent
             :uid "at-window-end" :dtstart "20260309T000000Z"
             :dtend "20260309T000000Z" :summary "Excluded at end")
            ;; Positive-duration ending at exact window-start -> EXCLUDED.
            (org-relay-ics-test--vevent
             :uid "ends-at-start" :dtstart "20260307T230000Z"
             :dtend "20260308T000000Z" :summary "Excluded before start"))))
         ;; Window [2026-03-08 00:00Z, 2026-03-09 00:00Z).
         (by-id (org-relay-ics-test--by-id
                 (org-relay-ics-test--pull-items
                  ics :now now :days-back 0 :days-forward 0))))
    (should (org-relay-test-item-p (gethash "ad-1" by-id)
              :start (org-relay-test-date "2026-03-08") :end nil))
    (should (org-relay-test-item-p (gethash "ad-3" by-id)
              :start (org-relay-test-date "2026-03-08")
              :end (org-relay-test-date "2026-03-10")))
    (should (org-relay-test-item-p (gethash "ad-mismatch" by-id)
              :start (org-relay-test-date "2026-03-08") :end nil))
    (should (org-relay-test-item-p (gethash "ad-dur" by-id)
              :start (org-relay-test-date "2026-03-08")
              :end (org-relay-test-date "2026-03-14")))
    ;; Mar 7 09:00 PST (17:00Z) + P2D -> Mar 9 09:00 PDT (16:00Z).
    (should (org-relay-test-item-p (gethash "dur-dst-days" by-id)
              :start (org-relay-test-time 2026 3 7 17 0)
              :end (org-relay-test-time 2026 3 9 16 0)))
    ;; Mar 7 09:00 PST (17:00Z) + PT48H -> Mar 9 10:00 PDT (17:00Z).
    (should (org-relay-test-item-p (gethash "dur-dst-hours" by-id)
              :start (org-relay-test-time 2026 3 7 17 0)
              :end (org-relay-test-time 2026 3 9 17 0)))
    (should (org-relay-test-item-p (gethash "dur-zero" by-id)
              :start (org-relay-test-time 2026 3 8 0 0) :end nil))
    (should (org-relay-test-item-p (gethash "dur-neg" by-id)
              :start (org-relay-test-time 2026 3 8 5 0) :end nil))
    (should-not (gethash "at-window-end" by-id))
    (should-not (gethash "ends-at-start" by-id))))

(ert-deftest org-relay-ics-rrule-dst-wall-clock-spring-and-fall ()
  "Recurring events preserve wall-clock time across DST spring-forward and fall-back."
  (let* ((org-relay-ics--timezone t)
         (ics
          (org-relay-ics-test--vcal
           :events
           (list
            (org-relay-ics-test--vevent
             :uid "spring"
             :dtstart "20260307T090000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "PT1H" :rrule "FREQ=DAILY;COUNT=3" :summary "Spring standup")
            (org-relay-ics-test--vevent
             :uid "fall"
             :dtstart "20261031T090000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "PT1H" :rrule "FREQ=DAILY;COUNT=3" :summary "Fall standup"))))
         (spring-items (org-relay-ics-test--pull-items
                        ics :now (org-relay-ics-test--utc 2026 3 8 12)
                        :days-back 2 :days-forward 3))
         (fall-items (org-relay-ics-test--pull-items
                      ics :now (org-relay-ics-test--utc 2026 11 1 12)
                      :days-back 2 :days-forward 3)))
    (should (equal (mapcar #'org-relay-item-start spring-items)
                   (list (org-relay-test-time 2026 3 7 17 0)
                         (org-relay-test-time 2026 3 8 16 0)
                         (org-relay-test-time 2026 3 9 16 0))))
    (should (equal (mapcar #'org-relay-item-start fall-items)
                   (list (org-relay-test-time 2026 10 31 16 0)
                         (org-relay-test-time 2026 11 1 17 0)
                         (org-relay-test-time 2026 11 2 17 0))))))

;;; Section 5: Bounded-window RRULE, EXDATE, RECURRENCE-ID, and lookup-id

(ert-deftest org-relay-ics-rrule-weekly-unsorted-byday-wkst-and-interval ()
  "WEEKLY sorts unsorted BYDAY chronologically and honors WKST with `mod' (not `%')."
  (let* ((org-relay-ics--timezone t)
         (ics
          (org-relay-ics-test--vcal
           :events
           (list
            (org-relay-ics-test--vevent
             :uid "unsorted" :dtstart "20260505T100000Z"
             :rrule "FREQ=WEEKLY;BYDAY=FR,MO,TH,TU,WE;COUNT=4"
             :summary "Unsorted weekdays")
            ;; Sunday DTSTART (2026-05-03) + INTERVAL=2 + BYDAY=MO,SU + WKST=MO vs SU.
            (org-relay-ics-test--vevent
             :uid "wkst-mo" :dtstart "20260503"
             :rrule "FREQ=WEEKLY;INTERVAL=2;BYDAY=MO,SU;WKST=MO;COUNT=3"
             :summary "WKST Monday")
            (org-relay-ics-test--vevent
             :uid "wkst-su" :dtstart "20260503"
             :rrule "FREQ=WEEKLY;INTERVAL=2;BYDAY=MO,SU;WKST=SU;COUNT=3"
             :summary "WKST Sunday"))))
         (items (org-relay-ics-test--pull-items
                 ics :now (org-relay-ics-test--utc 2026 5 10 12)
                 :days-back 10 :days-forward 20)))
    (should (equal (org-relay-ics-test--ids-with-prefix items "unsorted_")
                   '("unsorted_20260505T100000Z" "unsorted_20260506T100000Z"
                     "unsorted_20260507T100000Z" "unsorted_20260508T100000Z")))
    (should (equal (org-relay-ics-test--ids-with-prefix items "wkst-mo_")
                   '("wkst-mo_20260503" "wkst-mo_20260511" "wkst-mo_20260517")))
    (should (equal (org-relay-ics-test--ids-with-prefix items "wkst-su_")
                   '("wkst-su_20260503" "wkst-su_20260504" "wkst-su_20260517")))))

(ert-deftest org-relay-ics-rrule-monthly-yearly-bysetpos-and-intersections ()
  "MONTHLY/YEARLY support signed BYDAY, negative BYMONTHDAY, BYSETPOS, and intersections."
  (let* ((org-relay-ics--timezone t)
         (ics
          (org-relay-ics-test--vcal
           :events
           (list
            (org-relay-ics-test--vevent
             :uid "m-signed" :dtstart "20260501"
             :rrule "FREQ=MONTHLY;BYDAY=2TU,-1SU;COUNT=2" :summary "Signed")
            (org-relay-ics-test--vevent
             :uid "m-negday" :dtstart "20260201"
             :rrule "FREQ=MONTHLY;BYMONTHDAY=-1;COUNT=3" :summary "Month end")
            (org-relay-ics-test--vevent
             :uid "m-setpos" :dtstart "20260501"
             :rrule "FREQ=MONTHLY;BYDAY=MO,TU,WE,TH,FR;BYSETPOS=-1;COUNT=1"
             :summary "Last weekday")
            (org-relay-ics-test--vevent
             :uid "fri13" :dtstart "20260101"
             :rrule "FREQ=MONTHLY;BYDAY=FR;BYMONTHDAY=13;COUNT=3"
             :summary "Friday 13th")
            (org-relay-ics-test--vevent
             :uid "y-thx" :dtstart "20260101"
             :rrule "FREQ=YEARLY;BYMONTH=11;BYDAY=4TH;COUNT=1"
             :summary "Thanksgiving")
            (org-relay-ics-test--vevent
             :uid "y-whole" :dtstart "20260101"
             :rrule "FREQ=YEARLY;BYDAY=1MO,-1FR;COUNT=2"
             :summary "Whole year BYDAY")
            (org-relay-ics-test--vevent
             :uid "y-leap" :dtstart "20240229"
             :rrule "FREQ=YEARLY;COUNT=2" :summary "Leap day")
            (org-relay-ics-test--vevent
             :uid "m-31" :dtstart "20260131"
             :rrule "FREQ=MONTHLY;COUNT=3" :summary "Day 31")
            (org-relay-ics-test--vevent
             :uid "both-lim" :dtstart "20260501"
             :rrule "FREQ=DAILY;COUNT=10;UNTIL=20260503" :summary "Both limits"))))
         (items (org-relay-ics-test--pull-items
                 ics :now (org-relay-ics-test--utc 2026 6 1 12)
                 :days-back 200 :days-forward 250)))
    (pcase-dolist
        (`(,pfx . ,expected)
         '(("m-signed_" "m-signed_20260512" "m-signed_20260531")
           ("m-negday_" "m-negday_20260228" "m-negday_20260331" "m-negday_20260430")
           ("m-setpos_" "m-setpos_20260529")
           ("fri13_"    "fri13_20260213" "fri13_20260313" "fri13_20261113")
           ("y-thx_"    "y-thx_20261126")
           ("y-whole_"  "y-whole_20260105" "y-whole_20261225")
           ("m-31_"     "m-31_20260131" "m-31_20260331" "m-31_20260531")
           ("both-lim_" "both-lim_20260501" "both-lim_20260502" "both-lim_20260503")))
      (should (equal (org-relay-ics-test--ids-with-prefix items pfx) expected)))
    ;; Leap day: check 2028 via a window in Feb 2028.
    (let ((leap-items (org-relay-ics-test--pull-items
                       ics :now (org-relay-ics-test--utc 2028 2 28 12)
                       :days-back 2 :days-forward 5)))
      (should (member "y-leap_20280229"
                      (mapcar #'org-relay-item-remote-id leap-items))))))

(ert-deftest org-relay-ics-rrule-until-coercion-fast-forward-and-10k-cap ()
  "Handles VALUE=DATE + UTC_Z UNTIL, timed date-only UNTIL, fast-forward, and 10k cap."
  (let* ((org-relay-ics--timezone t)
         (ics
          (org-relay-ics-test--vcal
           :events
           (list
            (org-relay-ics-test--vevent
             :uid "u-date" :dtstart "20260510" :dtstart-params "VALUE=DATE"
             :rrule "FREQ=DAILY;UNTIL=20260512T235959Z" :summary "All-day UTC UNTIL")
            (org-relay-ics-test--vevent
             :uid "u-timed" :dtstart "20260510T180000"
             :dtstart-params "TZID=America/Los_Angeles"
             :rrule "FREQ=DAILY;UNTIL=20260511" :summary "Timed date-only UNTIL")
            (org-relay-ics-test--vevent
             :uid "ff-daily" :dtstart "19950101"
             :rrule "FREQ=DAILY;INTERVAL=7" :summary "Fast-forward")
            (org-relay-ics-test--vevent
             :uid "expired" :dtstart "20150101T090000"
             :dtstart-params "TZID=America/Los_Angeles"
             :rrule "FREQ=DAILY;UNTIL=20181231T235959Z" :summary "Expired")
            (org-relay-ics-test--vevent
             :uid "impossible" :dtstart "20260101"
             :rrule "FREQ=DAILY;BYMONTH=2;BYMONTHDAY=30" :summary "Never")
            (org-relay-ics-test--vevent
             :uid "hourly" :dtstart "20260510T100000Z"
             :rrule "FREQ=HOURLY;INTERVAL=0;COUNT=5" :summary "Hourly master"))))
         (items (org-relay-ics-test--pull-items
                 ics :now (org-relay-ics-test--utc 2026 5 10 12)
                 :days-back 0 :days-forward 3)))
    (should (equal (org-relay-ics-test--ids-with-prefix items "u-date_")
                   '("u-date_20260510" "u-date_20260511" "u-date_20260512")))
    ;; May 10 18:00 PDT = May 11 01:00Z; May 11 18:00 PDT = May 12 01:00Z.
    (should (equal (org-relay-ics-test--ids-with-prefix items "u-timed_")
                   '("u-timed_20260511T010000Z" "u-timed_20260512T010000Z")))
    (should (member "ff-daily_20260510" (mapcar #'org-relay-item-remote-id items)))
    (should-not (org-relay-ics-test--ids-with-prefix items "expired_"))
    (should-not (org-relay-ics-test--ids-with-prefix items "impossible_"))
    ;; Huge window (50,000 days) on unsatisfiable daily rule still terminates at 10k cap.
    (should (null (org-relay-ics-test--pull-items
                   (org-relay-ics-test--vcal
                    :events (list (org-relay-ics-test--vevent
                                   :uid "cap-hit" :dtstart "20260101"
                                   :rrule "FREQ=DAILY;BYMONTH=2;BYMONTHDAY=30")))
                   :now (org-relay-ics-test--utc 2026 5 10 12)
                   :days-back 0 :days-forward 50000)))
    (should (equal (org-relay-ics-test--ids-with-prefix items "hourly_")
                   '("hourly_20260510T100000Z")))))

(ert-deftest org-relay-ics-exdate-count-and-recurrence-id-overrides ()
  "COUNT precedes EXDATE; overrides dedup by integer SEQUENCE and handle orphans/cancellations."
  (let* ((org-relay-ics--timezone t)
         (ics
          (org-relay-ics-test--vcal
           :events
           (list
            ;; COUNT=4 -> May 10..13; EXDATE drops May 11 (UTC) and May 12 (VALUE=DATE).
            (org-relay-ics-test--vevent
             :uid "series-1"
             :dtstart "20260510T090000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "PT1H" :rrule "FREQ=DAILY;COUNT=4"
             :exdates '("EXDATE:20260511T160000Z" "EXDATE;VALUE=DATE:20260512")
             :summary "Standup")
            ;; Duplicate overrides for May 13: SEQUENCE=10 beats SEQUENCE=2.
            (org-relay-ics-test--vevent
             :uid "series-1"
             :recid "20260513T090000" :recid-params "TZID=America/Los_Angeles"
             :dtstart "20260513T110000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "PT1H" :sequence 2 :last-modified "20260509T120000Z"
             :summary "Stale override")
            (org-relay-ics-test--vevent
             :uid "series-1" :recid "20260513T160000Z"
             :dtstart "20260513T140000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "PT1H" :sequence 10 :last-modified "20260509T100000Z"
             :summary "Moved standup")
            ;; Malformed RECURRENCE-ID with higher SEQUENCE must NOT overwrite master.
            (org-relay-ics-test--vevent
             :uid "series-1" :recid "GARBAGE"
             :dtstart "20260510T090000Z" :sequence 99
             :summary "Corrupt override")
            ;; Cancelled master does NOT expand its RRULE.
            (org-relay-ics-test--vevent
             :uid "cancelled-master" :dtstart "20260510T100000Z"
             :rrule "FREQ=DAILY;COUNT=3" :status "CANCELLED" :summary "Dead series")
            ;; Orphan active override (no master) emits directly.
            (org-relay-ics-test--vevent
             :uid "orphan-uid" :recid "20260511T150000Z"
             :dtstart "20260511T160000Z" :duration "PT30M" :summary "Orphan meeting")
            ;; In-window cancelled override emits in :deleted-ids.
            (org-relay-ics-test--vevent
             :uid "cancel-ov" :dtstart "20260510T100000Z"
             :rrule "FREQ=DAILY;COUNT=3" :summary "Active series")
            (org-relay-ics-test--vevent
             :uid "cancel-ov" :recid "20260511T100000Z" :dtstart "20260511T100000Z"
             :status "CANCELLED" :summary "Cancelled Tuesday")
            ;; RECURRENCE-ID;VALUE=DATE suppresses timed master occurrence by local date.
            (org-relay-ics-test--vevent
             :uid "date-recid"
             :dtstart "20260510T090000" :dtstart-params "TZID=America/Los_Angeles"
             :rrule "FREQ=DAILY;COUNT=2" :summary "Master sync")
            (org-relay-ics-test--vevent
             :uid "date-recid" :recid "20260511" :recid-params "VALUE=DATE"
             :dtstart "20260511T150000" :dtstart-params "TZID=America/Los_Angeles"
             :summary "Date-keyed override")
            ;; Equal SEQUENCE tie-breaks on LAST-MODIFIED (newer wins regardless of order).
            (org-relay-ics-test--vevent
             :uid "lm-tie" :dtstart "20260510T120000Z"
             :sequence 2 :last-modified "20260509T200000Z"
             :summary "Newer LAST-MODIFIED")
            (org-relay-ics-test--vevent
             :uid "lm-tie" :dtstart "20260510T120000Z"
             :sequence 2 :last-modified "20260509T100000Z"
             :summary "Older LAST-MODIFIED")
            ;; Cancelled standalones: in-window emits in :deleted-ids; old unseen does not.
            (org-relay-ics-test--vevent
             :uid "cancel-standalone-in" :dtstart "20260512T100000Z"
             :status "CANCELLED" :summary "Cancelled now")
            (org-relay-ics-test--vevent
             :uid "cancel-standalone-old" :dtstart "20240101T100000Z"
             :status "CANCELLED" :summary "Cancelled years ago"))))
         (res (org-relay-ics-test--pull
               ics :now (org-relay-ics-test--utc 2026 5 10 12)
               :days-back 0 :days-forward 5))
         (items (plist-get res :items))
         (by-id (org-relay-ics-test--by-id items)))
    (should (org-relay-test-item-p (gethash "series-1_20260510T160000Z" by-id)
              :title "Standup"))
    (should-not (gethash "series-1_20260511T160000Z" by-id))
    (should-not (gethash "series-1_20260512T160000Z" by-id))
    (should-not (gethash "series-1_20260514T160000Z" by-id))
    (should (org-relay-test-item-p (gethash "series-1_20260513T160000Z" by-id)
              :title "Moved standup" :start (org-relay-test-time 2026 5 13 21 0)))
    (should-not (org-relay-ics-test--ids-with-prefix items "cancelled-master"))
    (should (org-relay-test-item-p (gethash "orphan-uid_20260511T150000Z" by-id)
              :title "Orphan meeting" :start (org-relay-test-time 2026 5 11 16 0)))
    (should (gethash "date-recid_20260510T160000Z" by-id))
    (should-not (gethash "date-recid_20260511T160000Z" by-id))
    (should (org-relay-test-item-p (gethash "date-recid_20260511" by-id)
              :title "Date-keyed override"))
    (should (org-relay-test-item-p (gethash "lm-tie" by-id)
              :title "Newer LAST-MODIFIED"))
    (should (gethash "cancel-ov_20260510T100000Z" by-id))
    (should-not (gethash "cancel-ov_20260511T100000Z" by-id))
    (should (gethash "cancel-ov_20260512T100000Z" by-id))
    (should (equal (plist-get res :deleted-ids)
                   '("cancel-ov_20260511T100000Z" "cancel-standalone-in")))))

(ert-deftest org-relay-ics-lookup-id-underscores-date-suffix-and-out-of-window ()
  "Lookup checks exact standalone UID before right-splitting and works out of window."
  (let* ((org-relay-ics--timezone t)
         (ics
          (org-relay-ics-test--vcal
           :events
           (list
            (org-relay-ics-test--vevent
             :uid "standup_20260501" :dtstart "20260820T100000Z"
             :summary "Standalone with date suffix")
            (org-relay-ics-test--vevent
             :uid "team_sync_weekly" :dtstart "20260105T150000Z"
             :rrule "FREQ=WEEKLY" :summary "Weekly team sync"))))
         (be (car (org-relay-ics-test--mock-backend
                   (lambda (_u _h) (list :status 200 :body ics))))))
    (should (org-relay-test-item-p (org-relay-backend-get be "standup_20260501")
              :remote-id "standup_20260501"
              :title "Standalone with date suffix"))
    ;; Dec 28, 2026 is a Monday (51 weeks after Jan 5), outside default 30d window.
    (should (org-relay-test-item-p
             (org-relay-backend-get be "team_sync_weekly_20261228T150000Z")
             :remote-id "team_sync_weekly_20261228T150000Z"
             :title "Weekly team sync"
             :start (org-relay-test-time 2026 12 28 15 0)))
    (should (eq (org-relay-backend-get be "team_sync_weekly_20261229T150000Z")
                :not-found))
    (should (eq (org-relay-backend-get be "team_sync_weekly") :not-found))))

;;; Section 6: End-to-end `org-relay-sync-source' & in-RAM `:seen' reconciliation

(ert-deftest org-relay-ics-e2e-sync-seen-reconciliation-and-sync-item-at-point ()
  "End-to-end sync imports, reconciles reschedules/deletions in 1 HTTP call, and supports item sync."
  (cl-flet ((dentist-ev (day summary)
              (org-relay-ics-test--vevent
               :uid "ev-move"
               :dtstart (concat day "T140000Z") :dtend (concat day "T150000Z")
               :summary summary :location "Downtown Clinic"
               :x-google-conference "https://meet.google.com/aaa-bbbb-ccc"
               :description "Bring insurance card")))
    (let* ((org-relay-ics--timezone "UTC")
           (current-now (org-relay-ics-test--utc 2026 5 10 12 0 0))
           (secret-url "https://cal.example.com/private/ultra-secret-url/basic.ics")
           (past-ev (org-relay-ics-test--vevent
                     :uid "ev-old" :dtstart "20260509" :dtend "20260510"
                     :summary "Past day event"))
           (current-ics
            (org-relay-ics-test--vcal
             :events
             (list (dentist-ev "20260512" "Dentist")
                   (org-relay-ics-test--vevent
                    :uid "ev-del" :dtstart "20260511T090000Z"
                    :dtend "20260511T093000Z" :rrule "FREQ=DAILY;COUNT=2"
                    :summary "Daily check-in")
                   past-ev)))
           (http-calls 0)
           (be (org-relay-ics-create
                :url (lambda () secret-url)
                :days-back 2 :days-forward 5
                :now-fn (lambda () current-now)
                :http-fn (lambda (_u _h)
                           (setq http-calls (1+ http-calls))
                           (list :status 200 :body current-ics)))))
      (should (org-relay-backend-read-only-p be))
      (should (equal (org-relay-backend-owned-fields be) '(title start end body)))
      (should (null (org-relay-backend-supported-statuses be)))
      (org-relay-test-with-scenario
          (:files '(("calendar.org" ""))
           :source-name 'cal :backend be
           :conflict-policy :prefer-remote
           :owned-fields '(title start end body location conference-url)
           :map '(:properties ((location . "LOCATION")
                               (conference-url . "CONFERENCE_URL"))))
        (let ((cal-file (org-relay-test-vault-file vault "calendar.org")))
          (setf (org-relay-source-target source) cal-file)
          (cl-flet ((sync-at (heading)
                      (with-current-buffer (find-file-noselect cal-file)
                        (goto-char (point-min))
                        (re-search-forward heading)
                        (beginning-of-line)
                        (prog1 (org-relay-sync-item-at-point)
                          (save-buffer)))))
            ;; Sync 1: imports 4 headings in 1 HTTP call; cursor hashes URL.
            (should (org-relay-test-report-p (org-relay-sync-source 'cal)
                      :source-name 'cal :clean t
                      :op-counts '(:import 4) :applied-count 4))
            (should (= http-calls 1))
            (should (file-exists-p org-relay-cursor-file))
            (let ((cursor-text (with-temp-buffer
                                 (insert-file-contents org-relay-cursor-file)
                                 (buffer-string))))
              (should (string-search ":url-hash" cursor-text))
              (should-not (string-search "ultra-secret-url" cursor-text)))
            (should (org-relay-test-heading-p (list cal-file :title "Dentist")
                      :todo nil :body "Bring insurance card"
                      :relay-ref "cal/ev-move"
                      :prop '("LOCATION" . "Downtown Clinic")
                      :prop '("CONFERENCE_URL" . "https://meet.google.com/aaa-bbbb-ccc")))
            ;; Sync 2: unchanged feed -> clean noop in 1 HTTP call.
            (should (org-relay-test-report-p (org-relay-sync-source 'cal)
                      :source-name 'cal :clean t
                      :op-counts '(:noop 4) :applied-count 0))
            (should (= http-calls 2))
            ;; Sync 3: reschedule ev-move out of window, delete ev-del, age out ev-old.
            (setq current-now (org-relay-ics-test--utc 2026 5 13 12 0 0)
                  current-ics (org-relay-ics-test--vcal
                               :events (list (dentist-ev "20260820"
                                                         "Dentist (rescheduled)")
                                             past-ev)))
            (should (org-relay-test-report-p (org-relay-sync-source 'cal)
                      :source-name 'cal :clean t
                      :op-counts '(:update 1 :remote-deleted 2 :noop 1)
                      :applied-count 3))
            (should (= http-calls 3))
            (should (org-relay-test-heading-p
                        (list cal-file :title "Dentist (rescheduled)")
                      :relay-ref "cal/ev-move"))
            (should (org-relay-test-heading-p (list cal-file :title "Past day event")
                      :relay-ref "cal/ev-old"))
            ;; Sync-item-at-point pulls remote rename via `get' outside window.
            (setq current-ics (org-relay-ics-test--vcal
                               :events (list (dentist-ev "20260820"
                                                         "Dentist (confirmed)"))))
            (should (org-relay-test-report-p (sync-at "Dentist (rescheduled)")
                      :source-name 'cal :clean t
                      :op-counts '(:update 1) :applied-count 1))
            (should (org-relay-test-heading-p
                        (list cal-file :title "Dentist (confirmed)")
                      :relay-ref "cal/ev-move"))
            ;; Sync-item-at-point after remote deletion -> :remote-deleted (unlinked).
            (setq current-ics (org-relay-ics-test--vcal))
            (should (org-relay-test-report-p (sync-at "Dentist (confirmed)")
                      :source-name 'cal :clean t
                      :op-counts '(:remote-deleted 1) :applied-count 1))
            (should (org-relay-test-heading-p
                        (list cal-file :title "Dentist (confirmed)")
                      :relay-ref nil))))))))

(ert-deftest org-relay-ics-standalone-to-recurring-conversion-reconciles-old-id ()
  "Converting a standalone UID to a recurring series deletes the old bare UID via `:seen'."
  (let* ((org-relay-ics--timezone t)
         (cur-ics (org-relay-ics-test--vcal
                   :events (list (org-relay-ics-test--vevent
                                  :uid "convert-me" :dtstart "20260511T100000Z"
                                  :summary "One-off"))))
         (be (car (org-relay-ics-test--mock-backend
                   (lambda (_u _h) (list :status 200 :body cur-ics))
                   :days-back 0 :days-forward 5)))
         (r1 (org-relay-backend-pull be nil)))
    (should (equal (mapcar #'org-relay-item-remote-id (plist-get r1 :items))
                   '("convert-me")))
    (setq cur-ics (org-relay-ics-test--vcal
                   :events (list (org-relay-ics-test--vevent
                                  :uid "convert-me" :dtstart "20260511T100000Z"
                                  :rrule "FREQ=DAILY;COUNT=2"
                                  :summary "Now recurring"))))
    (let ((r2 (org-relay-backend-pull be (plist-get r1 :next-cursor))))
      (should (equal (plist-get r2 :deleted-ids) '("convert-me")))
      (should (equal (mapcar #'org-relay-item-remote-id (plist-get r2 :items))
                     '("convert-me_20260511T100000Z"
                       "convert-me_20260512T100000Z"))))))

(ert-deftest org-relay-ics-timezone-travel-yields-noop-not-delete ()
  "All-day event slipping out of window on LA->Tokyo travel stays active via `:seen' lookup."
  (let* ((ics (org-relay-ics-test--vcal
               :events (list (org-relay-ics-test--vevent
                              :uid "tz-edge" :dtstart "20260510" :dtend "20260511"
                              :summary "All-day conference"))))
         (now (org-relay-ics-test--utc 2026 5 10 18 0 0))
         (be (org-relay-ics-create
              :url "https://cal.example.com/feed.ics"
              :days-back 0 :days-forward 0
              :now-fn (lambda () now)
              :http-fn (lambda (_u _h) (list :status 200 :body ics)))))
    ;; Pull 1 in LA: tz-edge bounds [May 10 07:00Z, May 11 07:00Z) overlap LA May 10.
    (let* ((org-relay-ics--timezone "America/Los_Angeles")
           (r1 (org-relay-backend-pull be nil))
           (cursor1 (plist-get r1 :next-cursor)))
      (should (equal (mapcar #'org-relay-item-remote-id (plist-get r1 :items))
                     '("tz-edge")))
      ;; Pull 2 in Tokyo: prior LA :seen overlaps Tokyo May 11 -> RAM lookup emits active item.
      (setq now (org-relay-ics-test--utc 2026 5 10 20 0 0))
      (let* ((org-relay-ics--timezone "Asia/Tokyo")
             (r2 (org-relay-backend-pull be cursor1)))
        (should (null (plist-get r2 :deleted-ids)))
        (should (equal (mapcar #'org-relay-item-remote-id (plist-get r2 :items))
                       '("tz-edge")))
        (should (null (plist-get (plist-get r2 :next-cursor) :seen))))
      ;; Cursor `:url-hash' mismatch skips stale reconciliation.
      (let* ((org-relay-ics--timezone "Asia/Tokyo")
             (bad-cursor (list :url-hash "different-hash"
                               :seen (list (list "ghost-id"
                                                 (org-relay-ics--utc-epoch 2026 5 10 16 0 0)
                                                 (org-relay-ics--utc-epoch 2026 5 10 17 0 0)))))
             (r3 (org-relay-backend-pull be bad-cursor)))
        (should (null (plist-get r3 :deleted-ids)))))))

(ert-deftest org-relay-ics-coarse-prefilter-skips-historical-iana-encoding ()
  "Coarse `+/- 2'-day UTC prefilter skips `encode-time' on out-of-window IANA events."
  (let* ((org-relay-ics--timezone t)
         (encode-calls 0)
         (old-events
          (cl-loop for i from 1 to 200
                   collect (org-relay-ics-test--vevent
                            :uid (format "hist-%d" i)
                            :dtstart "20200115T090000"
                            :dtstart-params "TZID=America/Los_Angeles"
                            :dtend "20200115T100000"
                            :dtend-params "TZID=America/Los_Angeles"
                            :summary (format "Old %d" i))))
         (live-event (org-relay-ics-test--vevent
                      :uid "live-1"
                      :dtstart "20260510T090000" :dtstart-params "TZID=America/Los_Angeles"
                      :dtend "20260510T100000" :dtend-params "TZID=America/Los_Angeles"
                      :summary "Current"))
         (ics (org-relay-ics-test--vcal :events (cons live-event old-events)))
         (orig-encode (symbol-function 'org-relay-ics--encode-tuple)))
    (cl-letf (((symbol-function 'org-relay-ics--encode-tuple)
               (lambda (&rest args)
                 (when (stringp (nth 6 args))
                   (setq encode-calls (1+ encode-calls)))
                 (apply orig-encode args))))
      (let ((items (org-relay-ics-test--pull-items ics)))
        (should (= (length items) 1))
        (should (equal (org-relay-item-remote-id (car items)) "live-1"))
        (should (<= encode-calls 4))))))

;;; Section 7: Gated real-`plz' adapter tests

(ert-deftest org-relay-ics-plz-adapter-binary-options-and-unibyte-body ()
  "Real `plz' adapter sends `:as response :decode nil :timeout 30 :then sync' and unibyte-converts body."
  (skip-unless (require 'plz nil t))
  (let* ((captured nil)
         (raw-bytes (concat "BEGIN:VCALENDAR\r\nBEGIN:VEVENT\r\nUID:p1\r\n"
                            "DTSTART:20260510T100000Z\r\n"
                            "SUMMARY:Caf\303\r\n \251\r\n"
                            "END:VEVENT\r\nEND:VCALENDAR\r\n"))
         (plz-raw-body (with-temp-buffer
                         (insert (decode-coding-string raw-bytes 'no-conversion))
                         (buffer-string))))
    (cl-letf (((symbol-function 'plz)
               (lambda (method url &rest args)
                 (setq captured (list :method method :url url :args args))
                 (make-plz-response :version 1.1 :status 200
                                    :headers nil :body plz-raw-body))))
      (let* ((org-relay-ics--timezone t)
             (be (org-relay-ics-create
                  :url "webcal://cal.example.com/private/feed.ics"
                  :headers '(("X-Auth" . "secret-val"))
                  :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12))))
             (res (org-relay-backend-pull be nil))
             (args (plist-get captured :args)))
        (should (eq (plist-get captured :method) 'get))
        (should (equal (plist-get captured :url)
                       "https://cal.example.com/private/feed.ics"))
        (should (eq (plist-get args :as) 'response))
        (should (plist-member args :decode))
        (should (null (plist-get args :decode)))
        (should (equal (plist-get args :timeout) 30))
        (should (eq (plist-get args :then) 'sync))
        (should (equal (plist-get args :headers) '(("X-Auth" . "secret-val"))))
        (should (org-relay-test-item-p (car (plist-get res :items))
                  :remote-id "p1" :title "Café"))))))

(ert-deftest org-relay-ics-plz-adapter-sanitizes-http-curl-and-sentinel-errors ()
  "Real `plz' adapter sanitizes `plz-http-error', `plz-curl-error', and sentinel `error'."
  (skip-unless (require 'plz nil t))
  (let ((be (org-relay-ics-create
             :url "https://user:pw@cal.example.com/private/secret-path/cal.ics?tok=999"
             :headers '(("Authorization" . "Bearer top-secret-hdr")))))
    ;; 1. `plz-http-error' 401 -> `:auth' without leaking URL path/body.
    (cl-letf (((symbol-function 'plz)
               (lambda (&rest _)
                 (signal 'plz-http-error
                         (list "HTTP error for secret-path"
                               (make-plz-error
                                :message "LeakedMsg secret-path"
                                :response (make-plz-response
                                           :status 401 :headers nil
                                           :body "LeakedBody tok=999")))))))
      (let ((err (org-relay-ics-test--expect-error
                  (lambda () (org-relay-backend-pull be nil))
                  :auth '("pw" "secret-path" "tok=999"
                          "LeakedMsg" "LeakedBody" "top-secret-hdr"))))
        (should (string-search "https://cal.example.com" (cadr err)))))
    ;; 2. `plz-curl-error' -> `:transport' with static curl code/description only.
    (cl-letf (((symbol-function 'plz)
               (lambda (&rest _)
                 (signal 'plz-curl-error
                         (list "Curl error"
                               (make-plz-error
                                :message "LeakedCurlMsg secret-path"
                                :curl-error '(28 . "Operation timeout.")))))))
      (let ((err (org-relay-ics-test--expect-error
                  (lambda () (org-relay-backend-pull be nil))
                  :transport '("secret-path" "LeakedCurlMsg"))))
        (should (equal (plist-get (cddr err) :curl-error)
                       '(28 . "Operation timeout.")))))
    ;; 3. Unexpected `plz' sentinel `error' embedding `:headers' -> sanitized `:transport'.
    (cl-letf (((symbol-function 'plz)
               (lambda (&rest _)
                 (error "Plz: NO RESULT FROM PROCESS:p ARGS:(:headers ((\"Authorization\" . \"Bearer top-secret-hdr\")))"))))
      (let ((err (org-relay-ics-test--expect-error
                  (lambda () (org-relay-backend-pull be nil))
                  :transport '("top-secret-hdr" "secret-path"))))
        (should (string-search "https://cal.example.com" (cadr err)))))))

(ert-deftest org-relay-ics-plz-adapter-sync-timeouts-and-non-2xx-decode-quirk ()
  "Sync `plz' adapter sets `:connect-timeout 5 :noquery t' and skips unibyte decode on non-2xx."
  (skip-unless (require 'plz nil t))
  (let ((captured nil)
        (to-unibyte-calls 0)
        (orig-to-unibyte (symbol-function 'org-relay-ics--to-unibyte)))
    ;; 1. Verify `:connect-timeout 5' and `:noquery t' on 2xx.
    (cl-letf (((symbol-function 'plz)
               (lambda (_method _url &rest args)
                 (setq captured args)
                 (make-plz-response :version 1.1 :status 200
                                    :headers nil
                                    :body (org-relay-ics-test--vcal)))))
      (let* ((org-relay-ics--timezone t)
             (be (org-relay-ics-create
                  :url "https://cal.example.com/private/feed.ics"
                  :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12)))))
        (should (listp (org-relay-backend-pull be nil)))
        (should (equal (plist-get captured :connect-timeout) 5))
        (should (equal (plist-get captured :timeout) 30))
        (should (eq (plist-get captured :noquery) t))))
    ;; 2. Non-2xx response with decoded multibyte UTF-8 body skips `--to-unibyte'.
    (cl-letf (((symbol-function 'org-relay-ics--to-unibyte)
               (lambda (raw)
                 (setq to-unibyte-calls (1+ to-unibyte-calls))
                 (funcall orig-to-unibyte raw)))
              ((symbol-function 'plz)
               (lambda (&rest _)
                 (signal 'plz-http-error
                         (list "HTTP error"
                               (make-plz-error
                                :response (make-plz-response
                                           :status 503 :headers nil
                                           :body "Erreur Café 日本語 secret-503")))))))
      (let ((be (org-relay-ics-create
                 :url "https://cal.example.com/private/secret-tok/feed.ics")))
        (org-relay-ics-test--expect-error
         (lambda () (org-relay-backend-pull be nil))
         :server-error '("secret-tok" "secret-503" "Café" "日本語"))
        (should (zerop to-unibyte-calls))))))

(ert-deftest org-relay-ics-plz-adapter-async-success-errors-and-cancel ()
  "Async `plz' adapter handles 2xx, `:else' HTTP/curl errors, and safe P0-6 cancel."
  (skip-unless (require 'plz nil t))
  (let* ((org-relay-ics--timezone t)
         (org-relay-ics-async-parse-in-subprocess nil)
         (raw-bytes (concat "BEGIN:VCALENDAR\r\nBEGIN:VEVENT\r\nUID:ap1\r\n"
                            "DTSTART:20260510T100000Z\r\n"
                            "SUMMARY:Caf\303\r\n \251 Async\r\n"
                            "END:VEVENT\r\nEND:VCALENDAR\r\n"))
         (plz-raw-body (with-temp-buffer
                         (insert (decode-coding-string raw-bytes 'no-conversion))
                         (buffer-string))))
    ;; 1. Async 2xx via `:then' forwards binary options, timeouts, and `:noquery t'.
    (let ((captured nil)
          (got-res nil)
          (got-err nil))
      (cl-letf (((symbol-function 'plz)
                 (lambda (method url &rest args)
                   (setq captured (list :method method :url url :args args))
                   (funcall (plist-get args :then)
                            (make-plz-response :version 1.1 :status 200
                                               :headers nil :body plz-raw-body))
                   nil)))
        (let ((be (org-relay-ics-create
                   :url "webcal://cal.example.com/private/feed.ics"
                   :headers '(("X-Auth" . "secret-val"))
                   :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12)))))
          (org-relay-backend-pull-async
           be nil
           (lambda (res) (setq got-res res))
           (lambda (err) (setq got-err err)))))
      (should-not got-err)
      (let ((args (plist-get captured :args)))
        (should (eq (plist-get captured :method) 'get))
        (should (equal (plist-get captured :url)
                       "https://cal.example.com/private/feed.ics"))
        (should (eq (plist-get args :as) 'response))
        (should (plist-member args :decode))
        (should (null (plist-get args :decode)))
        (should (equal (plist-get args :connect-timeout) 5))
        (should (equal (plist-get args :timeout) 30))
        (should (eq (plist-get args :noquery) t))
        (should (functionp (plist-get args :then)))
        (should (functionp (plist-get args :else))))
      (should (org-relay-test-item-p (car (plist-get got-res :items))
                :remote-id "ap1" :title "Café Async")))
    ;; 2. Async `:else' with `plz-error-response' (401 + multibyte body) skips `--to-unibyte'.
    (let ((got-res nil)
          (got-err nil)
          (to-unibyte-calls 0)
          (orig-to-unibyte (symbol-function 'org-relay-ics--to-unibyte)))
      (cl-letf (((symbol-function 'org-relay-ics--to-unibyte)
                 (lambda (raw)
                   (setq to-unibyte-calls (1+ to-unibyte-calls))
                   (funcall orig-to-unibyte raw)))
                ((symbol-function 'plz)
                 (lambda (_method _url &rest args)
                   (funcall (plist-get args :else)
                            (make-plz-error
                             :message "Leaked secret-path"
                             :response (make-plz-response
                                        :status 401 :headers nil
                                        :body "Non-2xx Café 日本語 secret-body")))
                   nil)))
        (let ((be (org-relay-ics-create
                   :url "https://user:pw@cal.example.com/private/secret-path/a.ics"
                   :headers '(("Authorization" . "Bearer top-secret-hdr")))))
          (org-relay-backend-pull-async
           be nil
           (lambda (res) (setq got-res res))
           (lambda (err) (setq got-err err)))))
      (should-not got-res)
      (should (eq (car got-err) 'org-relay-source-error))
      (should (eq (plist-get (cddr got-err) :reason) :auth))
      (should (zerop to-unibyte-calls))
      (let ((rendered (format "%S" got-err)))
        (dolist (s '("pw" "secret-path" "secret-body" "top-secret-hdr" "Café"))
          (should-not (string-search s rendered)))))
    ;; 3. Async `:else' curl error -> sanitized `:transport' with `:curl-error'.
    (let ((got-err nil))
      (cl-letf (((symbol-function 'plz)
                 (lambda (_method _url &rest args)
                   (funcall (plist-get args :else)
                            (make-plz-error
                             :message "LeakedCurlMsg secret-path"
                             :curl-error '(28 . "Operation timeout.")))
                   nil)))
        (let ((be (org-relay-ics-create
                   :url "https://cal.example.com/private/secret-path/a.ics")))
          (org-relay-backend-pull-async
           be nil #'ignore (lambda (err) (setq got-err err)))))
      (should (eq (car got-err) 'org-relay-source-error))
      (should (eq (plist-get (cddr got-err) :reason) :transport))
      (should (equal (plist-get (cddr got-err) :curl-error)
                     '(28 . "Operation timeout.")))
      (should-not (string-search "secret-path" (format "%S" got-err))))
    ;; 4. P0-6 cancel kills live process & its buffer after setting sentinel to `ignore'.
    (let* ((pbuf (generate-new-buffer " *org-relay-ics-test-plz-cancel*"))
           (sentinel-called nil)
           (live-proc (make-pipe-process
                       :name "org-relay-ics-test-plz-pipe"
                       :buffer pbuf
                       :noquery t
                       :sentinel (lambda (_p _e) (setq sentinel-called t))))
           (saved-then nil)
           (saved-else nil)
           (cb-called nil))
      (unwind-protect
          (progn
            (cl-letf (((symbol-function 'plz)
                       (lambda (_method _url &rest args)
                         (setq saved-then (plist-get args :then)
                               saved-else (plist-get args :else))
                         live-proc)))
              (let* ((be (org-relay-ics-create
                          :url "https://cal.example.com/private/feed.ics"))
                     (cancel (org-relay-backend-pull-async
                              be nil
                              (lambda (_) (setq cb-called :ok))
                              (lambda (_) (setq cb-called :err)))))
                (should (functionp cancel))
                (should (process-live-p live-proc))
                (should (buffer-live-p pbuf))
                (funcall cancel)
                ;; Second cancel is a safe no-op.
                (funcall cancel)
                (should-not (process-live-p live-proc))
                (should-not (buffer-live-p pbuf))
                (should (eq (process-sentinel live-proc) #'ignore))
                (should-not sentinel-called)
                ;; Late `:then' or `:else' firing after cancel is suppressed.
                (funcall saved-then
                         (make-plz-response :status 200 :body plz-raw-body))
                (funcall saved-else
                         (make-plz-error :curl-error '(28 . "Timeout")))
                (should-not cb-called))))
        (when (process-live-p live-proc)
          (set-process-sentinel live-proc #'ignore)
          (delete-process live-proc))
        (when (buffer-live-p pbuf)
          (let (kill-buffer-query-functions)
            (kill-buffer pbuf)))))))

;;; Section 8: Thunk redaction, async pull, and subprocess parse offload

(defun org-relay-ics-test--wait-until (pred &optional timeout-secs)
  "Pump process output until PRED returns non-nil or TIMEOUT-SECS elapses."
  (let ((deadline (+ (float-time) (or timeout-secs 10.0))))
    (while (and (not (funcall pred)) (< (float-time) deadline))
      (accept-process-output nil 0.05))
    (funcall pred)))

(ert-deftest org-relay-ics-thunk-error-redaction-sync-and-async ()
  "Failing `:url' and `:headers' thunks wrap into sanitized `:auth' errors."
  (let ((org-relay-ics-async-parse-in-subprocess nil))
    ;; 1. `:url' thunk error never leaks secret URL text (sync + async).
    (let ((be (org-relay-ics-create
               :url (lambda ()
                      (error "Failed reading https://alice:pw99@cal.example.com/secret-url-tok"))
               :http-fn (lambda (&rest _) (error "Should not call HTTP")))))
      (org-relay-ics-test--expect-error
       (lambda () (org-relay-backend-pull be nil))
       :auth '("alice" "pw99" "secret-url-tok"))
      (let ((got-err nil))
        (org-relay-backend-pull-async be nil #'ignore (lambda (e) (setq got-err e)))
        (should (eq (car got-err) 'org-relay-source-error))
        (should (eq (plist-get (cddr got-err) :reason) :auth))
        (dolist (s '("alice" "pw99" "secret-url-tok"))
          (should-not (string-search s (format "%S" got-err))))))
    ;; 2. `:headers' thunk error never leaks secret header values (sync + async).
    (let ((be (org-relay-ics-create
               :url "https://cal.example.com/private/secret-path/feed.ics"
               :headers (lambda ()
                          (error "Cannot read Bearer super-secret-hdr-42"))
               :http-fn (lambda (&rest _) (error "Should not call HTTP")))))
      (let ((err (org-relay-ics-test--expect-error
                  (lambda () (org-relay-backend-pull be nil))
                  :auth '("super-secret-hdr-42" "secret-path"))))
        (should (equal (plist-get (cddr err) :target) "https://cal.example.com")))
      (let ((got-err nil))
        (org-relay-backend-pull-async be nil #'ignore (lambda (e) (setq got-err e)))
        (should (eq (car got-err) 'org-relay-source-error))
        (should (eq (plist-get (cddr got-err) :reason) :auth))
        (dolist (s '("super-secret-hdr-42" "secret-path"))
          (should-not (string-search s (format "%S" got-err))))))
    ;; 3. Explicit `org-relay-source-error' from thunk passes through intact.
    (let ((be (org-relay-ics-create
               :url (lambda ()
                      (signal 'org-relay-source-error
                              (list "Vault locked" :reason :missing-token))))))
      (org-relay-ics-test--expect-error
       (lambda () (org-relay-backend-pull be nil))
       :missing-token))
    ;; 4. Constructor rejects non-function `:async-http-fn'.
    (should-error
     (org-relay-ics-create :url "https://cal.example.com/a.ics"
                           :async-http-fn "not-a-fn")
     :type 'error)))

(ert-deftest org-relay-ics-pull-async-in-process-fallback-and-http-cancel ()
  "Async pull supports `:async-http-fn', sync `:http-fn' fallback, library fallback, and cancel."
  (let* ((org-relay-ics--timezone t)
         (now (org-relay-ics-test--utc 2026 5 10 12))
         (ics (org-relay-ics-test--vcal
               :events (list (org-relay-ics-test--vevent
                              :uid "ev-async-1"
                              :dtstart "20260511T100000Z"
                              :dtend "20260511T110000Z"
                              :summary "Async In-Process")))))
    ;; 1. `:async-http-fn' with subprocess disabled matches sync `pull'.
    (let* ((org-relay-ics-async-parse-in-subprocess nil)
           (sync-be (org-relay-ics-create
                     :url "https://cal.example.com/private/feed.ics"
                     :now-fn (lambda () now)
                     :http-fn (lambda (_u _h) (list :status 200 :body ics))))
           (async-be (org-relay-ics-create
                      :url "https://cal.example.com/private/feed.ics"
                      :now-fn (lambda () now)
                      :async-http-fn
                      (lambda (_u _h ok _err)
                        (funcall ok (list :status 200 :body ics))
                        nil)))
           (sync-res (org-relay-backend-pull sync-be nil))
           (async-res nil)
           (async-err nil))
      (org-relay-backend-pull-async
       async-be nil
       (lambda (r) (setq async-res r))
       (lambda (e) (setq async-err e)))
      (should-not async-err)
      (should (equal async-res sync-res))
      ;; 2. Custom sync `:http-fn' works cleanly under `pull-async'.
      (let ((fallback-res nil))
        (org-relay-backend-pull-async
         sync-be nil (lambda (r) (setq fallback-res r)) #'ignore)
        (should (equal fallback-res sync-res))))
    ;; 3. Missing `locate-library' falls back to in-process even when forced.
    (let ((org-relay-ics-async-parse-in-subprocess t)
          (org-relay-ics--force-subprocess-in-tests t)
          (got-res nil))
      (cl-letf (((symbol-function 'locate-library) (lambda (&rest _) nil))
                ((symbol-function 'make-process)
                 (lambda (&rest _) (error "Subprocess must not spawn"))))
        (let ((be (org-relay-ics-create
                   :url "https://cal.example.com/private/feed.ics"
                   :now-fn (lambda () now)
                   :async-http-fn
                   (lambda (_u _h ok _err)
                     (funcall ok (list :status 200 :body ics))
                     nil))))
          (org-relay-backend-pull-async
           be nil (lambda (r) (setq got-res r)) #'ignore)))
      (should (org-relay-test-item-p (car (plist-get got-res :items))
                :remote-id "ev-async-1" :title "Async In-Process")))
    ;; 4. Cancelling during in-flight `:async-http-fn' invokes transport cancel and suppresses callbacks.
    (let* ((org-relay-ics-async-parse-in-subprocess nil)
           (saved-ok nil)
           (transport-cancelled nil)
           (cb-called nil)
           (be (org-relay-ics-create
                :url "https://cal.example.com/private/feed.ics"
                :now-fn (lambda () now)
                :async-http-fn
                (lambda (_u _h ok _err)
                  (setq saved-ok ok)
                  (lambda () (setq transport-cancelled t)))))
           (cancel (org-relay-backend-pull-async
                    be nil
                    (lambda (_) (setq cb-called :ok))
                    (lambda (_) (setq cb-called :err)))))
      (should (functionp cancel))
      (funcall cancel)
      (should transport-cancelled)
      (funcall saved-ok (list :status 200 :body ics))
      (should-not cb-called))))

(ert-deftest org-relay-ics-pull-async-subprocess-utf8-roundtrip-and-permissions ()
  "Real subprocess worker round-trips UTF-8 (`Café'/`日本語'), `:seen', and `0600' temp files."
  (let* ((org-relay-ics-async-parse-in-subprocess t)
         (org-relay-ics--force-subprocess-in-tests t)
         (org-relay-ics--timezone "America/Los_Angeles")
         (now (org-relay-ics-test--utc 2026 5 10 12 0 0))
         (secret-url "https://alice:pw@cal.example.com/private/super-secret-subproc/feed.ics")
         (raw-ics
          (concat "\357\273\277"
                  "BEGIN:VCALENDAR\r\nVERSION:2.0\r\n"
                  "BEGIN:VEVENT\r\nUID:utf8-1\r\n"
                  "DTSTART;TZID=America/Los_Angeles:20260511T090000\r\n"
                  "DTEND;TZID=America/Los_Angeles:20260511T100000\r\n"
                  "SUMMARY:Caf\303\r\n \251 Standup\r\n"
                  "DESCRIPTION:" (encode-coding-string "日本語メモ" 'utf-8) "\r\n"
                  "END:VEVENT\r\n"
                  "BEGIN:VEVENT\r\nUID:utf8-jp\r\n"
                  "DTSTART:20260512T100000Z\r\n"
                  "DTEND:20260512T110000Z\r\n"
                  "SUMMARY:" (encode-coding-string "日本語ミーティング" 'utf-8) "\r\n"
                  "END:VEVENT\r\n"
                  "END:VCALENDAR\r\n"))
         (url-hash (secure-hash 'sha256 secret-url))
         (prior-cursor
          (list :url-hash url-hash
                :seen (list (list "vanished-ev"
                                  (org-relay-ics--utc-epoch 2026 5 11 16 0 0)
                                  (org-relay-ics--utc-epoch 2026 5 11 17 0 0)))))
         (sync-be (org-relay-ics-create
                   :url secret-url :now-fn (lambda () now)
                   :http-fn (lambda (_u _h) (list :status 200 :body raw-ics))))
         (async-be (org-relay-ics-create
                    :url secret-url :now-fn (lambda () now)
                    :async-http-fn
                    (lambda (_u _h ok _err)
                      (funcall ok (list :status 200 :body raw-ics))
                      nil)))
         (expected (org-relay-backend-pull sync-be prior-cursor))
         (observed-cmd nil)
         (observed-req-file nil)
         (observed-req-modes nil)
         (observed-ics-file nil)
         (observed-ics-modes nil)
         (observed-stdout-buf nil)
         (observed-stderr-buf nil)
         (orig-make-process (symbol-function 'make-process))
         (got-res nil)
         (got-err nil))
    (cl-letf (((symbol-function 'make-process)
               (lambda (&rest args)
                 (setq observed-cmd (plist-get args :command)
                       observed-req-file (car (last observed-cmd))
                       observed-req-modes (file-modes observed-req-file)
                       observed-stdout-buf (plist-get args :buffer)
                       observed-stderr-buf (process-buffer (plist-get args :stderr)))
                 (let ((req (let ((coding-system-for-read 'utf-8-emacs-unix))
                              (with-temp-buffer
                                (insert-file-contents observed-req-file)
                                (goto-char (point-min))
                                (read (current-buffer))))))
                   (setq observed-ics-file (plist-get req :ics-file)
                         observed-ics-modes (file-modes observed-ics-file)))
                 (apply orig-make-process args))))
      (org-relay-backend-pull-async
       async-be prior-cursor
       (lambda (res) (setq got-res res))
       (lambda (err) (setq got-err err)))
      (should (org-relay-ics-test--wait-until (lambda () (or got-res got-err)))))
    (should-not got-err)
    (should observed-cmd)
    ;; Secret URL must never appear on subprocess argv.
    (dolist (arg observed-cmd)
      (should-not (string-search "super-secret-subproc" arg))
      (should-not (string-search "alice" arg)))
    ;; Both staged temp files must be mode 0600 and deleted after completion.
    (should (eql (logand observed-req-modes #o777) #o600))
    (should (eql (logand observed-ics-modes #o777) #o600))
    (should-not (file-exists-p observed-req-file))
    (should-not (file-exists-p observed-ics-file))
    ;; Worker buffers, active registry, and `kill-emacs-hook' are cleaned up.
    (should-not (buffer-live-p observed-stdout-buf))
    (should-not (buffer-live-p observed-stderr-buf))
    (should (null org-relay-ics--active-workers))
    (should-not (memq #'org-relay-ics--cleanup-all-workers kill-emacs-hook))
    ;; Output matches sync pull exactly, including UTF-8 titles/bodies and vanished IDs.
    (should (equal got-res expected))
    (let ((by-id (org-relay-ics-test--by-id (plist-get got-res :items))))
      (should (org-relay-test-item-p (gethash "utf8-1" by-id)
                :title "Café Standup" :body "日本語メモ"))
      (should (org-relay-test-item-p (gethash "utf8-jp" by-id)
                :title "日本語ミーティング")))
    (should (equal (plist-get got-res :deleted-ids) '("vanished-ev")))))

(ert-deftest org-relay-ics-pull-async-subprocess-structured-error-propagation ()
  "Real subprocess worker propagates structured `org-relay-source-error' cleanly."
  (let* ((org-relay-ics-async-parse-in-subprocess t)
         (org-relay-ics--force-subprocess-in-tests t)
         (org-relay-ics--timezone t)
         (now (org-relay-ics-test--utc 2026 5 10 12))
         (be (org-relay-ics-create
              :url "https://alice:pw@cal.example.com/private/secret-err-tok/feed.ics"
              :now-fn (lambda () now)
              :async-http-fn
              (lambda (_u _h ok _err)
                (funcall ok (list :status 200
                                  :body "<html><body>Captive Portal</body></html>"))
                nil)))
         (observed-req nil)
         (observed-ics nil)
         (orig-make-process (symbol-function 'make-process))
         (got-res nil)
         (got-err nil))
    (cl-letf (((symbol-function 'make-process)
               (lambda (&rest args)
                 (setq observed-req (car (last (plist-get args :command))))
                 (let ((req (with-temp-buffer
                              (insert-file-contents observed-req)
                              (goto-char (point-min))
                              (read (current-buffer)))))
                   (setq observed-ics (plist-get req :ics-file)))
                 (apply orig-make-process args))))
      (org-relay-backend-pull-async
       be nil
       (lambda (res) (setq got-res res))
       (lambda (err) (setq got-err err)))
      (should (org-relay-ics-test--wait-until (lambda () (or got-res got-err)))))
    (should-not got-res)
    (should (eq (car got-err) 'org-relay-source-error))
    (should (eq (plist-get (cddr got-err) :reason) :invalid-ics))
    (should (equal (plist-get (cddr got-err) :target) "https://cal.example.com"))
    (dolist (s '("alice" "pw" "secret-err-tok"))
      (should-not (string-search s (format "%S" got-err))))
    (should-not (file-exists-p observed-req))
    (should-not (file-exists-p observed-ics))
    (should (null org-relay-ics--active-workers))
    (should-not (memq #'org-relay-ics--cleanup-all-workers kill-emacs-hook))))

(ert-deftest org-relay-ics-pull-async-subprocess-local-file-never-deleted ()
  "Local `:file' path passes directly to worker with `own-ics-file-p' nil and is never deleted."
  (let* ((org-relay-ics-async-parse-in-subprocess t)
         (org-relay-ics--force-subprocess-in-tests t)
         (org-relay-ics--timezone t)
         (dir (make-temp-file "org-relay-ics-subproc-file-" t))
         (path (expand-file-name "local-café.ics" dir))
         (ics-bytes
          (encode-coding-string
           (org-relay-ics-test--vcal
            :events (list (org-relay-ics-test--vevent
                           :uid "local-sub-1"
                           :dtstart "20260510T100000Z"
                           :dtend "20260510T110000Z"
                           :summary "Local Café 日本語")))
           'utf-8)))
    (unwind-protect
        (progn
          (let ((coding-system-for-write 'no-conversion))
            (with-temp-file path
              (set-buffer-multibyte nil)
              (insert ics-bytes)))
          ;; 1. Successful pull parses local file directly without deleting it.
          (let* ((be (org-relay-ics-create
                      :url path
                      :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12))
                      :http-fn (lambda (&rest _) (error "HTTP must not run"))))
                 (observed-req nil)
                 (observed-ics-file nil)
                 (orig-make-process (symbol-function 'make-process))
                 (got-res nil)
                 (got-err nil))
            (cl-letf (((symbol-function 'make-process)
                       (lambda (&rest args)
                         (setq observed-req (car (last (plist-get args :command))))
                         (let ((req (let ((coding-system-for-read 'utf-8-emacs-unix))
                                      (with-temp-buffer
                                        (insert-file-contents observed-req)
                                        (goto-char (point-min))
                                        (read (current-buffer))))))
                           (setq observed-ics-file (plist-get req :ics-file)))
                         (apply orig-make-process args))))
              (org-relay-backend-pull-async
               be nil
               (lambda (r) (setq got-res r))
               (lambda (e) (setq got-err e)))
              (should (org-relay-ics-test--wait-until (lambda () (or got-res got-err)))))
            (should-not got-err)
            (should (equal observed-ics-file path))
            (should (file-exists-p path))
            (should-not (file-exists-p observed-req))
            (should (org-relay-test-item-p (car (plist-get got-res :items))
                      :remote-id "local-sub-1" :title "Local Café 日本語")))
          ;; 2. Cancelling a local `:file' subprocess pull never deletes the user's file.
          (let* ((be (org-relay-ics-create
                      :url path
                      :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12))))
                 (cancel (org-relay-backend-pull-async be nil #'ignore #'ignore)))
            (should (functionp cancel))
            (funcall cancel)
            (should (file-exists-p path))
            (should (null org-relay-ics--active-workers)))
          ;; 3. Missing local file propagates `:file-error' without leaking directory.
          (let* ((missing (expand-file-name "missing-local.ics" dir))
                 (be-miss (org-relay-ics-create
                           :url missing
                           :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12))))
                 (got-err nil))
            (org-relay-backend-pull-async
             be-miss nil #'ignore (lambda (e) (setq got-err e)))
            (should (org-relay-ics-test--wait-until (lambda () got-err)))
            (should (eq (car got-err) 'org-relay-source-error))
            (should (eq (plist-get (cddr got-err) :reason) :file-error))
            (should-not (string-search dir (format "%S" got-err)))))
      (delete-directory dir t))))

(ert-deftest org-relay-ics-pull-async-subprocess-cancel-timeout-and-kill-emacs ()
  "Subprocess cancel, timeout, and `kill-emacs-hook' clean up proc, buffers, timer, and temp files."
  (let* ((org-relay-ics-async-parse-in-subprocess t)
         (org-relay-ics--force-subprocess-in-tests t)
         (org-relay-ics--timezone t)
         (now (org-relay-ics-test--utc 2026 5 10 12))
         (ics (org-relay-ics-test--vcal
               :events (list (org-relay-ics-test--vevent
                              :uid "ev-cancel" :dtstart "20260510T100000Z"
                              :summary "Cancel me")))))
    (cl-flet ((make-holding-proc (&rest args)
                ;; Keep worker alive via a pipe process so cancel/timeout/shutdown run while live.
                (make-pipe-process
                 :name (plist-get args :name)
                 :buffer (plist-get args :buffer)
                 :coding (plist-get args :coding)
                 :noquery t
                 :sentinel (plist-get args :sentinel))))
      ;; 1. Explicit cancel cleans up proc, stderr, buffers, owned temp files, and hook.
      (let ((observed-proc nil)
            (observed-stderr nil)
            (observed-stdout-buf nil)
            (observed-stderr-buf nil)
            (observed-req nil)
            (observed-ics nil)
            (cb-called nil))
        (cl-letf (((symbol-function 'make-process)
                   (lambda (&rest args)
                     (setq observed-req (car (last (plist-get args :command)))
                           observed-stdout-buf (plist-get args :buffer)
                           observed-stderr (plist-get args :stderr)
                           observed-stderr-buf (process-buffer observed-stderr))
                     (let ((req (with-temp-buffer
                                  (insert-file-contents observed-req)
                                  (goto-char (point-min))
                                  (read (current-buffer)))))
                       (setq observed-ics (plist-get req :ics-file)))
                     (setq observed-proc
                           (apply #'make-holding-proc args)))))
          (let* ((be (org-relay-ics-create
                      :url "https://cal.example.com/private/feed.ics"
                      :now-fn (lambda () now)
                      :async-http-fn
                      (lambda (_u _h ok _err)
                        (funcall ok (list :status 200 :body ics))
                        nil)))
                 (cancel (org-relay-backend-pull-async
                          be nil
                          (lambda (_) (setq cb-called :ok))
                          (lambda (_) (setq cb-called :err)))))
            (should (functionp cancel))
            (should (process-live-p observed-proc))
            (should (file-exists-p observed-req))
            (should (file-exists-p observed-ics))
            (should (memq #'org-relay-ics--cleanup-all-workers kill-emacs-hook))
            (funcall cancel)
            (should-not (process-live-p observed-proc))
            (should-not (process-live-p observed-stderr))
            (should-not (buffer-live-p observed-stdout-buf))
            (should-not (buffer-live-p observed-stderr-buf))
            (should-not (file-exists-p observed-req))
            (should-not (file-exists-p observed-ics))
            (should (null org-relay-ics--active-workers))
            (should-not (memq #'org-relay-ics--cleanup-all-workers kill-emacs-hook))
            (should-not cb-called))))
      ;; 2. Timeout callback cleans up and reports `:timeout' error.
      (let ((captured-timeout-fn nil)
            (observed-proc nil)
            (observed-req nil)
            (observed-ics nil)
            (got-err nil)
            (orig-rat (symbol-function 'run-at-time)))
        (cl-letf (((symbol-function 'make-process)
                   (lambda (&rest args)
                     (setq observed-req (car (last (plist-get args :command))))
                     (let ((req (with-temp-buffer
                                  (insert-file-contents observed-req)
                                  (goto-char (point-min))
                                  (read (current-buffer)))))
                       (setq observed-ics (plist-get req :ics-file)))
                     (setq observed-proc
                           (apply #'make-holding-proc args))))
                  ((symbol-function 'run-at-time)
                   (lambda (time repeat fn &rest fn-args)
                     (setq captured-timeout-fn (lambda () (apply fn fn-args)))
                     (funcall orig-rat time repeat #'ignore))))
          (let ((be (org-relay-ics-create
                     :url "https://cal.example.com/private/feed.ics"
                     :now-fn (lambda () now)
                     :async-http-fn
                     (lambda (_u _h ok _err)
                       (funcall ok (list :status 200 :body ics))
                       nil))))
            (org-relay-backend-pull-async
             be nil #'ignore (lambda (e) (setq got-err e)))
            (should (functionp captured-timeout-fn))
            (funcall captured-timeout-fn)))
        (should (eq (car got-err) 'org-relay-source-error))
        (should (eq (plist-get (cddr got-err) :reason) :timeout))
        (should-not (process-live-p observed-proc))
        (should-not (file-exists-p observed-req))
        (should-not (file-exists-p observed-ics))
        (should (null org-relay-ics--active-workers))
        (should-not (memq #'org-relay-ics--cleanup-all-workers kill-emacs-hook)))
      ;; 3. `kill-emacs-hook' handler cleans up live worker and owned temp files.
      (let ((observed-proc nil)
            (observed-req nil)
            (observed-ics nil)
            (cb-called nil))
        (cl-letf (((symbol-function 'make-process)
                   (lambda (&rest args)
                     (setq observed-req (car (last (plist-get args :command))))
                     (let ((req (with-temp-buffer
                                  (insert-file-contents observed-req)
                                  (goto-char (point-min))
                                  (read (current-buffer)))))
                       (setq observed-ics (plist-get req :ics-file)))
                     (setq observed-proc
                           (apply #'make-holding-proc args)))))
          (let ((be (org-relay-ics-create
                     :url "https://cal.example.com/private/feed.ics"
                     :now-fn (lambda () now)
                     :async-http-fn
                     (lambda (_u _h ok _err)
                       (funcall ok (list :status 200 :body ics))
                       nil))))
            (org-relay-backend-pull-async
             be nil
             (lambda (_) (setq cb-called :ok))
             (lambda (_) (setq cb-called :err)))
            (should (memq #'org-relay-ics--cleanup-all-workers kill-emacs-hook))
            (org-relay-ics--cleanup-all-workers)))
        (should-not (process-live-p observed-proc))
        (should-not (file-exists-p observed-req))
        (should-not (file-exists-p observed-ics))
        (should (null org-relay-ics--active-workers))
        (should-not (memq #'org-relay-ics--cleanup-all-workers kill-emacs-hook))
        (should-not cb-called)))))

(provide 'org-relay-ics-test)

;;; org-relay-ics-test.el ends here
