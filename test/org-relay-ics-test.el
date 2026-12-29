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

(defun org-relay-ics-test--utc-epoch (year month day &optional hour minute second)
  "Return integer UTC epoch seconds for YEAR MONTH DAY HOUR MINUTE SECOND."
  (time-convert (org-relay-ics-test--utc year month day hour minute second)
                'integer))

(cl-defun org-relay-ics-test--vevent
    (&key uid dtstart dtstart-params dtend dtend-params duration rrule
          exdates recid recid-params summary description location url
          conferences x-google-conference status categories
          last-modified sequence valarm extra-lines)
  "Build an RFC 5545 VEVENT string with CRLF line endings."
  (let ((lines (list "BEGIN:VEVENT")))
    (when uid (push (concat "UID:" uid) lines))
    (when dtstart
      (push (concat "DTSTART" (if dtstart-params (concat ";" dtstart-params) "")
                    ":" dtstart)
            lines))
    (when dtend
      (push (concat "DTEND" (if dtend-params (concat ";" dtend-params) "")
                    ":" dtend)
            lines))
    (when duration (push (concat "DURATION:" duration) lines))
    (when rrule (push (concat "RRULE:" rrule) lines))
    (dolist (ex exdates)
      (push (if (string-prefix-p "EXDATE" ex) ex (concat "EXDATE:" ex)) lines))
    (when recid
      (push (concat "RECURRENCE-ID"
                    (if recid-params (concat ";" recid-params) "")
                    ":" recid)
            lines))
    (when summary (push (concat "SUMMARY:" summary) lines))
    (when description (push (concat "DESCRIPTION:" description) lines))
    (when location (push (concat "LOCATION:" location) lines))
    (when url (push (concat "URL:" url) lines))
    (dolist (c conferences)
      (push (if (string-prefix-p "CONFERENCE" c) c (concat "CONFERENCE:" c))
            lines))
    (when x-google-conference
      (push (concat "X-GOOGLE-CONFERENCE:" x-google-conference) lines))
    (when status (push (concat "STATUS:" status) lines))
    (dolist (cat categories)
      (push (concat "CATEGORIES:" cat) lines))
    (when last-modified (push (concat "LAST-MODIFIED:" last-modified) lines))
    (when sequence (push (concat "SEQUENCE:" (format "%s" sequence)) lines))
    (dolist (ln extra-lines)
      (push ln lines))
    (when valarm
      (push valarm lines))
    (push "END:VEVENT" lines)
    (string-join (nreverse lines) "\r\n")))

(cl-defun org-relay-ics-test--vcal (&key events vtimezones x-wr-timezone)
  "Wrap EVENTS and optional VTIMEZONES/X-WR-TIMEZONE into a VCALENDAR string."
  (let ((lines (list "BEGIN:VCALENDAR"
                     "VERSION:2.0"
                     "PRODID:-//org-relay-ics//test//EN")))
    (when x-wr-timezone
      (push (concat "X-WR-TIMEZONE:" x-wr-timezone) lines))
    (dolist (vtz vtimezones)
      (push vtz lines))
    (dolist (ev events)
      (push ev lines))
    (push "END:VCALENDAR" lines)
    (concat (string-join (nreverse lines) "\r\n") "\r\n")))

(cl-defun org-relay-ics-test--mock-backend
    (handler &key (url "https://cal.example.com/private/secret-tok/basic.ics")
             headers (days-back 7) (days-forward 30)
             (now (org-relay-ics-test--utc 2026 5 10 12 0 0)))
  "Create `(BACKEND . GET-CALLS)' backed by recording HTTP HANDLER."
  (let ((calls nil))
    (cons
     (org-relay-ics-create
      :url url
      :headers headers
      :days-back days-back
      :days-forward days-forward
      :now-fn (lambda () now)
      :http-fn (lambda (req-url req-headers)
                 (push (list :method 'get :url req-url :headers req-headers) calls)
                 (funcall handler req-url req-headers)))
     (lambda () (reverse calls)))))

(defun org-relay-ics-test--pull-items (ics &rest args)
  "Pull items from ICS string using `org-relay-ics-test--mock-backend' ARGS."
  (pcase-let* ((`(,be . ,_calls)
                (apply #'org-relay-ics-test--mock-backend
                       (lambda (_u _h) (list :status 200 :body ics))
                       args))
               (res (org-relay-backend-pull be nil)))
    (plist-get res :items)))

;;; Section 2: URL normalization, secret redaction, headers, and local files

(ert-deftest org-relay-ics-url-scheme-normalization-and-validation ()
  "Schemes normalize case-insensitively; forbidden chars and unknown schemes fail."
  (let ((org-relay-ics--timezone t)
        (empty-cal (org-relay-ics-test--vcal)))
    (dolist (pair '(("webcal://cal.example.com/feed.ics"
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
                     :url (car pair))))
        (org-relay-backend-pull be nil)
        (should (org-relay-test-calls-p (funcall calls)
                  :count 1
                  :nth (list 0 :url (cdr pair))))))
    (dolist (bad '("ftp://cal.example.com/feed.ics"
                   "https://cal.example.com/feed.ics\r\nX-Evil: 1"
                   "https://cal.example.com/feed.ics\nX-Evil: 1"
                   "https://cal.example.com/\"quoted\""
                   "https:///no-host.ics"
                   "file://remote.example.com/etc/passwd"
                   "file://localhost"))
      (let* ((be (org-relay-ics-create
                  :url bad
                  :http-fn (lambda (&rest _) (error "Should not call HTTP"))))
             (err (should-error (org-relay-backend-pull be nil)
                                :type 'org-relay-source-error)))
        (should (eq (plist-get (cddr err) :reason) :invalid-url))
        (should-not (string-search "X-Evil" (cadr err)))
        (should-not (string-search "quoted" (cadr err)))))
    ;; Empty lambda URL signals `:invalid-url'.
    (let* ((be (org-relay-ics-create :url (lambda () "   ")))
           (err (should-error (org-relay-backend-pull be nil)
                              :type 'org-relay-source-error)))
      (should (eq (plist-get (cddr err) :reason) :invalid-url)))))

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
      (should-not (string-search "s3cr3tpass" printed))
      (should-not (string-search "magic-token-99" printed))
      (should-not (string-search "header-secret-77" printed)))
    ;; Status code classification + redaction (keeps non-default port 8443 only).
    (pcase-dolist (`(,code . ,reason)
                   '((401 . :auth) (403 . :auth)
                     (404 . :not-found) (410 . :not-found)
                     (429 . :rate-limited)
                     (500 . :server-error) (503 . :server-error)))
      (setq status-to-return code)
      (let* ((err (should-error (org-relay-backend-pull be nil)
                                :type 'org-relay-source-error))
             (rendered (format "%S" err)))
        (should (eq (plist-get (cddr err) :reason) reason))
        (should (string-search "https://cal.example.com:8443" (cadr err)))
        (dolist (secret '("alice" "s3cr3tpass" "magic-token-99"
                          "supersecret" "header-secret-77"
                          "LeakBodySecretToken"))
          (should-not (string-search secret rendered)))))
    ;; Default port 443 is omitted from display URL.
    (should (equal (org-relay-ics--redact-url
                    "https://user:pw@cal.example.com:443/secret?x=1")
                   "https://cal.example.com"))
    (should (equal (org-relay-ics--redact-url
                    "http://cal.example.com:80/secret")
                   "http://cal.example.com"))
    ;; Invalid headers reject CRLF and colon in name without leaking secret value.
    (dolist (bad-hdrs '((("Bad:Name" . "secret-hdr-val"))
                        (("Authorization" . "Bearer abc\r\nX-Inject: 1"))
                        (("" . "secret-hdr-val"))
                        (("X-Ok" . 123))))
      (let* ((hdr-be (org-relay-ics-create
                      :url "https://cal.example.com/a.ics"
                      :headers bad-hdrs
                      :http-fn (lambda (&rest _) (error "Should not call HTTP"))))
             (err (should-error (org-relay-backend-pull hdr-be nil)
                                :type 'org-relay-source-error))
             (rendered (format "%S" err)))
        (should (eq (plist-get (cddr err) :reason) :invalid-headers))
        (should-not (string-search "secret-hdr-val" rendered))
        (should-not (string-search "X-Inject" rendered))))))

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
          ;; Plain local path (never calls http-fn and never loads `plz').
          (let* ((plz-loaded-before (featurep 'plz))
                 (be-plain (org-relay-ics-create
                            :url path
                            :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12))
                            :http-fn (lambda (&rest _) (error "HTTP must not run"))))
                 (res (org-relay-backend-pull be-plain nil))
                 (item (car (plist-get res :items))))
            (unless plz-loaded-before
              (should-not (featurep 'plz)))
            (should (org-relay-test-item-p item
                      :remote-id "local-1"
                      :title "Local Café")))
          ;; Percent-encoded UTF-8 `file://localhost/...' URL.
          (let* ((encoded-path (replace-regexp-in-string
                                "café cal\\.ics" "caf%C3%A9%20cal.ics" path t t))
                 (file-url (concat "FILE://LOCALHOST" encoded-path))
                 (be-url (org-relay-ics-create
                          :url file-url
                          :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12))
                          :http-fn (lambda (&rest _) (error "HTTP must not run"))))
                 (res (org-relay-backend-pull be-url nil)))
            (should (org-relay-test-item-p (car (plist-get res :items))
                      :remote-id "local-1"
                      :title "Local Café")))
          ;; Missing local file -> `:file-error' with basename only.
          (let* ((missing (expand-file-name "missing-secret-cal.ics" dir))
                 (be-miss (org-relay-ics-create :url missing))
                 (err (should-error (org-relay-backend-pull be-miss nil)
                                    :type 'org-relay-source-error)))
            (should (eq (plist-get (cddr err) :reason) :file-error))
            (should (string-search "missing-secret-cal.ics" (cadr err)))
            (should-not (string-search dir (cadr err)))))
      (delete-directory dir t))))

;;; Section 3: Binary-safe UTF-8 unfolding, captive-portal guard, and parser

(ert-deftest org-relay-ics-unfolds-mid-utf8-raw-bytes-bom-and-plz-multibyte ()
  "UTF-8 BOM and folds splitting multi-byte UTF-8 decode cleanly from raw bytes."
  (let* ((org-relay-ics--timezone t)
         ;; Split 2-byte UTF-8 for é (\303\251) across CRLF+SP and LF+TAB!
         (raw-unibyte
          (concat "\357\273\277"
                  "BEGIN:VCALENDAR\r\n"
                  "VERSION:2.0\r\n"
                  "BEGIN:VEVENT\r\n"
                  "UID:utf8-fold\r\n"
                  "DTSTART:20260510T100000Z\r\n"
                  "SUMMARY:Caf\303\r\n \251 r\303\n\t\251sum\303\r\n \251\r\n"
                  "END:VEVENT\r\n"
                  "END:VCALENDAR\r\n"))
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
                  :remote-id "utf8-fold"
                  :title "Café résumé"))))))

(ert-deftest org-relay-ics-captive-portal-and-truncated-feed-guard ()
  "HTML captive portals, empty bodies, and unclosed VCALENDAR signal `:invalid-ics'."
  (let ((org-relay-ics--timezone t))
    (dolist (bad '("<html><body>Sign in to Wi-Fi</body></html>"
                   ""
                   "BEGIN:VCALENDAR\r\nBEGIN:VEVENT\r\nUID:cut\r\nDTSTART:20260510T100000Z\r\n"))
      (let* ((be (org-relay-ics-create
                  :url "https://cal.example.com/feed.ics"
                  :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12))
                  :http-fn (lambda (_u _h) (list :status 200 :body bad))))
             (err (should-error (org-relay-backend-pull be nil)
                                :type 'org-relay-source-error)))
        (should (eq (plist-get (cddr err) :reason) :invalid-ics))))))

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
           "BEGIN:VALARM\r\n"
           "ACTION:DISPLAY\r\n"
           "SUMMARY:Alarm title must not leak\r\n"
           "DESCRIPTION:Alarm body must not leak\r\n"
           "DURATION:PT15M\r\n"
           "END:VALARM\r\n"
           "end:vevent\r\n"
           ;; Second event: X-GOOGLE-CONFERENCE fallback, blank summary -> "(No title)".
           "BEGIN:VEVENT\r\n"
           "UID:rich-2\r\n"
           "DTSTART:20260510T120000Z\r\n"
           "SUMMARY:   \r\n"
           "CONFERENCE:tel:+1-555-0199\r\n"
           "X-GOOGLE-CONFERENCE:https://meet.google.com/abc-defg-hij\r\n"
           "SEQUENCE:7\r\n"
           "END:VEVENT\r\n"
           ;; Third event: non-HTTP CONFERENCE fallback when X-GOOGLE-CONFERENCE absent.
           "BEGIN:VEVENT\r\n"
           "UID:rich-3\r\n"
           "DTSTART:20260510T130000Z\r\n"
           "SUMMARY:Dial-in only\r\n"
           "CONFERENCE:tel:+1-555-0199\r\n"
           "END:VEVENT\r\n"
           ;; Malformed events (missing UID or missing DTSTART) are silently skipped.
           "BEGIN:VEVENT\r\n"
           "UID:   \r\n"
           "DTSTART:20260510T140000Z\r\n"
           "SUMMARY:No UID\r\n"
           "END:VEVENT\r\n"
           "BEGIN:VEVENT\r\n"
           "UID:no-start\r\n"
           "SUMMARY:Missing DTSTART\r\n"
           "END:VEVENT\r\n"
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
              :remote-id "rich-2"
              :revision "7"
              :title "(No title)"
              :status :open
              :end nil
              :body nil
              :extras '((conference-url . "https://meet.google.com/abc-defg-hij"))))
    (should (org-relay-test-item-p (nth 2 items)
              :remote-id "rich-3"
              :extras '((conference-url . "tel:+1-555-0199"))))))

;;; Section 4: Timezones, DST, all-day/timed spans, DURATION, and window edges

(ert-deftest org-relay-ics-timezone-resolution-chain ()
  "Resolves Windows TZID, /vendor/version/, X-LIC-LOCATION, TZOFFSETTO, and X-WR-TIMEZONE."
  (let* ((org-relay-ics--timezone "America/New_York")
         (vtz-lic
          (string-join
           '("BEGIN:VTIMEZONE"
             "TZID:Custom-Chicago-Alias"
             "X-LIC-LOCATION:America/Chicago"
             "BEGIN:STANDARD"
             "DTSTART:19701101T020000"
             "TZOFFSETFROM:-0500"
             "TZOFFSETTO:-0600"
             "END:STANDARD"
             "END:VTIMEZONE")
           "\r\n"))
         (vtz-offset
          (string-join
           '("BEGIN:VTIMEZONE"
             "TZID:Custom-Offset-Zone"
             "BEGIN:STANDARD"
             "DTSTART:19700101T000000"
             "TZOFFSETFROM:+0400"
             "TZOFFSETTO:+0400"
             "END:STANDARD"
             "BEGIN:STANDARD"
             "DTSTART:20141026T020000"
             "TZOFFSETFROM:+0400"
             "TZOFFSETTO:+0300"
             "END:STANDARD"
             "END:VTIMEZONE")
           "\r\n"))
         (vtz-colon
          (string-join
           '("BEGIN:VTIMEZONE"
             "TZID:(UTC+03:00) Custom:Colon"
             "BEGIN:STANDARD"
             "DTSTART:19700101T000000"
             "TZOFFSETTO:+0300"
             "END:STANDARD"
             "END:VTIMEZONE")
           "\r\n"))
         (ics
          (org-relay-ics-test--vcal
           :x-wr-timezone "Asia/Tokyo"
           :vtimezones (list vtz-lic vtz-offset vtz-colon)
           :events
           (list
            ;; Windows TZID -> America/Los_Angeles (PDT = UTC-7 in May).
            (org-relay-ics-test--vevent
             :uid "tz-win"
             :dtstart "20260510T090000"
             :dtstart-params "TZID=\"Pacific Standard Time\""
             :summary "Windows PST")
            ;; Generic /vendor/version/ prefix strip -> America/New_York (EDT = UTC-4).
            (org-relay-ics-test--vevent
             :uid "tz-vendor"
             :dtstart "20260510T090000"
             :dtstart-params "TZID=/mozilla.org/20050126_1/America/New_York"
             :summary "Vendor prefix")
            ;; VTIMEZONE X-LIC-LOCATION -> America/Chicago (CDT = UTC-5 in May).
            (org-relay-ics-test--vevent
             :uid "tz-lic"
             :dtstart "20260510T090000"
             :dtstart-params "TZID=Custom-Chicago-Alias"
             :summary "X-LIC-LOCATION")
            ;; VTIMEZONE latest STANDARD TZOFFSETTO (+0300, NOT older +0400).
            (org-relay-ics-test--vevent
             :uid "tz-std"
             :dtstart "20260510T090000"
             :dtstart-params "TZID=Custom-Offset-Zone"
             :summary "Latest STANDARD offset")
            ;; Unknown TZID falls back to VCALENDAR X-WR-TIMEZONE (Asia/Tokyo = UTC+9).
            (org-relay-ics-test--vevent
             :uid "tz-xwr"
             :dtstart "20260510T180000"
             :dtstart-params "TZID=Unknown/Mystery_Zone"
             :summary "X-WR-TIMEZONE fallback")
            ;; Floating time (no Z, no TZID) uses local TZ (America/New_York = UTC-4).
            (org-relay-ics-test--vevent
             :uid "tz-float"
             :dtstart "20260510T090000"
             :summary "Floating local")
            ;; Quoted TZID containing literal `:' resolves via VTIMEZONE.
            (org-relay-ics-test--vevent
             :uid "tz-quoted-colon"
             :dtstart "20260510T090000"
             :dtstart-params "TZID=\"(UTC+03:00) Custom:Colon\""
             :summary "Quoted colon TZID")
            ;; UTC alias TZID=Etc/UTC.
            (org-relay-ics-test--vevent
             :uid "tz-utc"
             :dtstart "20260510T090000"
             :dtstart-params "TZID=Etc/UTC"
             :summary "UTC alias"))))
         (items (org-relay-ics-test--pull-items ics)))
    (should (= (length items) 8))
    (should (equal (org-relay-item-start (nth 0 items))
                   (org-relay-test-time 2026 5 10 16 0)))
    (should (equal (org-relay-item-start (nth 1 items))
                   (org-relay-test-time 2026 5 10 13 0)))
    (should (equal (org-relay-item-start (nth 2 items))
                   (org-relay-test-time 2026 5 10 14 0)))
    (should (equal (org-relay-item-start (nth 3 items))
                   (org-relay-test-time 2026 5 10 6 0)))
    (should (equal (org-relay-item-start (nth 4 items))
                   (org-relay-test-time 2026 5 10 9 0)))
    (should (equal (org-relay-item-start (nth 5 items))
                   (org-relay-test-time 2026 5 10 13 0)))
    (should (equal (org-relay-item-start (nth 6 items))
                   (org-relay-test-time 2026 5 10 6 0)))
    (should (equal (org-relay-item-start (nth 7 items))
                   (org-relay-test-time 2026 5 10 9 0)))))

(ert-deftest org-relay-ics-all-day-duration-dst-and-zero-duration-window ()
  "Handles all-day exclusive DTEND, DURATION DST semantics, and half-open boundaries."
  (let* ((org-relay-ics--timezone t)
         (now (org-relay-ics-test--utc 2026 3 8 12 0 0))
         (ics
          (org-relay-ics-test--vcal
           :events
           (list
            ;; 1-day all-day -> end = nil.
            (org-relay-ics-test--vevent
             :uid "ad-1" :dtstart "20260308" :dtstart-params "VALUE=DATE"
             :dtend "20260309" :dtend-params "VALUE=DATE" :summary "One day")
            ;; 3-day all-day -> inclusive end 2026-03-10.
            (org-relay-ics-test--vevent
             :uid "ad-3" :dtstart "20260308" :dtend "20260311" :summary "Three days")
            ;; Mismatched DTSTART all-day + DTEND timed -> end = nil.
            (org-relay-ics-test--vevent
             :uid "ad-mismatch" :dtstart "20260308"
             :dtend "20260309T120000Z" :summary "Mismatched")
            ;; All-day DURATION:P1W -> 7 inclusive days (Mar 8..14).
            (org-relay-ics-test--vevent
             :uid "ad-dur" :dtstart "20260308" :duration "P1W" :summary "Week")
            ;; Timed DURATION:P2D across US spring-forward preserves 09:00 wall clock.
            (org-relay-ics-test--vevent
             :uid "dur-dst-days"
             :dtstart "20260307T090000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "P2D" :summary "DST nominal days")
            ;; Timed DURATION:PT48H across US spring-forward adds exact 48 hours.
            (org-relay-ics-test--vevent
             :uid "dur-dst-hours"
             :dtstart "20260307T090000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "PT48H" :summary "DST exact hours")
            ;; Zero and negative durations -> end = nil.
            (org-relay-ics-test--vevent
             :uid "dur-zero" :dtstart "20260308T000000Z" :duration "PT0S"
             :summary "Zero at window start")
            (org-relay-ics-test--vevent
             :uid "dur-neg" :dtstart "20260308T050000Z" :duration "-PT30M"
             :summary "Negative dur")
            ;; Zero-duration at exact window-end (2026-03-09T00:00:00Z) -> EXCLUDED.
            (org-relay-ics-test--vevent
             :uid "at-window-end" :dtstart "20260309T000000Z"
             :dtend "20260309T000000Z" :summary "Excluded at end")
            ;; Positive-duration ending at exact window-start -> EXCLUDED.
            (org-relay-ics-test--vevent
             :uid "ends-at-start" :dtstart "20260307T230000Z"
             :dtend "20260308T000000Z" :summary "Excluded before start"))))
         ;; Window [2026-03-08 00:00Z, 2026-03-09 00:00Z) (days-back=0, days-forward=0).
         (items (org-relay-ics-test--pull-items
                 ics :now now :days-back 0 :days-forward 0))
         (by-id (let ((ht (make-hash-table :test #'equal)))
                  (dolist (it items) (puthash (org-relay-item-remote-id it) it ht))
                  ht)))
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
             :duration "PT1H"
             :rrule "FREQ=DAILY;COUNT=3"
             :summary "Spring standup")
            (org-relay-ics-test--vevent
             :uid "fall"
             :dtstart "20261031T090000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "PT1H"
             :rrule "FREQ=DAILY;COUNT=3"
             :summary "Fall standup"))))
         (spring-items (org-relay-ics-test--pull-items
                        ics :now (org-relay-ics-test--utc 2026 3 8 12)
                        :days-back 2 :days-forward 3))
         (fall-items (org-relay-ics-test--pull-items
                      ics :now (org-relay-ics-test--utc 2026 11 1 12)
                      :days-back 2 :days-forward 3)))
    ;; Mar 7: 09:00 PST = 17:00Z; Mar 8 & 9: 09:00 PDT = 16:00Z.
    (should (equal (mapcar #'org-relay-item-start spring-items)
                   (list (org-relay-test-time 2026 3 7 17 0)
                         (org-relay-test-time 2026 3 8 16 0)
                         (org-relay-test-time 2026 3 9 16 0))))
    ;; Oct 31: 09:00 PDT = 16:00Z; Nov 1 & 2: 09:00 PST = 17:00Z.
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
            ;; Unsorted BYDAY=FR,MO,TH,TU,WE with COUNT=4 from Tue May 5.
            (org-relay-ics-test--vevent
             :uid "unsorted"
             :dtstart "20260505T100000Z"
             :rrule "FREQ=WEEKLY;BYDAY=FR,MO,TH,TU,WE;COUNT=4"
             :summary "Unsorted weekdays")
            ;; Sunday DTSTART (2026-05-03) + INTERVAL=2 + BYDAY=MO,SU + WKST=MO.
            ;; Week 0 starts Mon Apr 27 -> Sun May 3; Week 1 starts Mon May 11 -> May 11, May 17.
            (org-relay-ics-test--vevent
             :uid "wkst-mo"
             :dtstart "20260503"
             :rrule "FREQ=WEEKLY;INTERVAL=2;BYDAY=MO,SU;WKST=MO;COUNT=3"
             :summary "WKST Monday")
            ;; Same rule with WKST=SU: Week 0 starts Sun May 3 -> May 3, May 4; Week 1 -> May 17.
            (org-relay-ics-test--vevent
             :uid "wkst-su"
             :dtstart "20260503"
             :rrule "FREQ=WEEKLY;INTERVAL=2;BYDAY=MO,SU;WKST=SU;COUNT=3"
             :summary "WKST Sunday"))))
         (items (org-relay-ics-test--pull-items
                 ics :now (org-relay-ics-test--utc 2026 5 10 12)
                 :days-back 10 :days-forward 20)))
    (should (equal (mapcar #'org-relay-item-remote-id
                           (cl-remove-if-not
                            (lambda (i) (string-prefix-p "unsorted_" (org-relay-item-remote-id i)))
                            items))
                   '("unsorted_20260505T100000Z"
                     "unsorted_20260506T100000Z"
                     "unsorted_20260507T100000Z"
                     "unsorted_20260508T100000Z")))
    (should (equal (mapcar #'org-relay-item-remote-id
                           (cl-remove-if-not
                            (lambda (i) (string-prefix-p "wkst-mo_" (org-relay-item-remote-id i)))
                            items))
                   '("wkst-mo_20260503" "wkst-mo_20260511" "wkst-mo_20260517")))
    (should (equal (mapcar #'org-relay-item-remote-id
                           (cl-remove-if-not
                            (lambda (i) (string-prefix-p "wkst-su_" (org-relay-item-remote-id i)))
                            items))
                   '("wkst-su_20260503" "wkst-su_20260504" "wkst-su_20260517")))))

(ert-deftest org-relay-ics-rrule-monthly-yearly-bysetpos-and-intersections ()
  "MONTHLY/YEARLY support signed BYDAY, negative BYMONTHDAY, BYSETPOS, and intersections."
  (let* ((org-relay-ics--timezone t)
         (ics
          (org-relay-ics-test--vcal
           :events
           (list
            ;; Signed BYDAY: 2nd Tuesday and last Sunday of month.
            (org-relay-ics-test--vevent
             :uid "m-signed" :dtstart "20260501"
             :rrule "FREQ=MONTHLY;BYDAY=2TU,-1SU;COUNT=2" :summary "Signed")
            ;; Negative BYMONTHDAY: last day of each month (Feb 28, Mar 31, Apr 30).
            (org-relay-ics-test--vevent
             :uid "m-negday" :dtstart "20260201"
             :rrule "FREQ=MONTHLY;BYMONTHDAY=-1;COUNT=3" :summary "Month end")
            ;; BYSETPOS=-1 on weekdays -> last weekday of May 2026 (Fri May 29).
            (org-relay-ics-test--vevent
             :uid "m-setpos" :dtstart "20260501"
             :rrule "FREQ=MONTHLY;BYDAY=MO,TU,WE,TH,FR;BYSETPOS=-1;COUNT=1"
             :summary "Last weekday")
            ;; Intersection: Friday the 13th in 2026 (Feb 13, Mar 13, Nov 13).
            (org-relay-ics-test--vevent
             :uid "fri13" :dtstart "20260101"
             :rrule "FREQ=MONTHLY;BYDAY=FR;BYMONTHDAY=13;COUNT=3"
             :summary "Friday 13th")
            ;; YEARLY with BYMONTH + signed BYDAY (US Thanksgiving = 4th Thu Nov).
            (org-relay-ics-test--vevent
             :uid "y-thx" :dtstart "20260101"
             :rrule "FREQ=YEARLY;BYMONTH=11;BYDAY=4TH;COUNT=1"
             :summary "Thanksgiving")
            ;; YEARLY with signed BYDAY and NO BYMONTH (1st Mon & last Fri of 2026).
            (org-relay-ics-test--vevent
             :uid "y-whole" :dtstart "20260101"
             :rrule "FREQ=YEARLY;BYDAY=1MO,-1FR;COUNT=2"
             :summary "Whole year BYDAY")
            ;; YEARLY default Feb 29 skips non-leap years (2024 -> 2028).
            (org-relay-ics-test--vevent
             :uid "y-leap" :dtstart "20240229"
             :rrule "FREQ=YEARLY;COUNT=2" :summary "Leap day")
            ;; MONTHLY default day Jan 31 skips Feb (28 days) and hits Mar 31, May 31.
            (org-relay-ics-test--vevent
             :uid "m-31" :dtstart "20260131"
             :rrule "FREQ=MONTHLY;COUNT=3" :summary "Day 31")
            ;; Both COUNT and UNTIL present: enforce both (smaller limit wins).
            (org-relay-ics-test--vevent
             :uid "both-lim" :dtstart "20260501"
             :rrule "FREQ=DAILY;COUNT=10;UNTIL=20260503" :summary "Both limits"))))
         (items (org-relay-ics-test--pull-items
                 ics :now (org-relay-ics-test--utc 2026 6 1 12)
                 :days-back 200 :days-forward 250))
         (ids-for (lambda (pfx)
                    (mapcar #'org-relay-item-remote-id
                            (cl-remove-if-not
                             (lambda (i) (string-prefix-p pfx (org-relay-item-remote-id i)))
                             items)))))
    (should (equal (funcall ids-for "m-signed_")
                   '("m-signed_20260512" "m-signed_20260531")))
    (should (equal (funcall ids-for "m-negday_")
                   '("m-negday_20260228" "m-negday_20260331" "m-negday_20260430")))
    (should (equal (funcall ids-for "m-setpos_")
                   '("m-setpos_20260529")))
    (should (equal (funcall ids-for "fri13_")
                   '("fri13_20260213" "fri13_20260313" "fri13_20261113")))
    (should (equal (funcall ids-for "y-thx_")
                   '("y-thx_20261126")))
    (should (equal (funcall ids-for "y-whole_")
                   '("y-whole_20260105" "y-whole_20261225")))
    (should (equal (funcall ids-for "m-31_")
                   '("m-31_20260131" "m-31_20260331" "m-31_20260531")))
    (should (equal (funcall ids-for "both-lim_")
                   '("both-lim_20260501" "both-lim_20260502" "both-lim_20260503")))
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
            ;; VALUE=DATE master with UTC_Z UNTIL -> coerces to inclusive calendar date 20260512.
            (org-relay-ics-test--vevent
             :uid "u-date" :dtstart "20260510" :dtstart-params "VALUE=DATE"
             :rrule "FREQ=DAILY;UNTIL=20260512T235959Z" :summary "All-day UTC UNTIL")
            ;; Timed master with date-only UNTIL -> coerces to 23:59:59 in DTSTART zone.
            (org-relay-ics-test--vevent
             :uid "u-timed" :dtstart "20260510T180000"
             :dtstart-params "TZID=America/Los_Angeles"
             :rrule "FREQ=DAILY;UNTIL=20260511" :summary "Timed date-only UNTIL")
            ;; 30-year-old daily rule without COUNT fast-forwards directly to May 2026.
            (org-relay-ics-test--vevent
             :uid "ff-daily" :dtstart "19950101"
             :rrule "FREQ=DAILY;INTERVAL=7" :summary "Fast-forward")
            ;; Expired master with UNTIL in 2018 exits O(1).
            (org-relay-ics-test--vevent
             :uid "expired" :dtstart "20150101T090000"
             :dtstart-params "TZID=America/Los_Angeles"
             :rrule "FREQ=DAILY;UNTIL=20181231T235959Z" :summary "Expired")
            ;; Unsatisfiable rule with huge window hits 10,000 period cap cleanly.
            (org-relay-ics-test--vevent
             :uid "impossible" :dtstart "20260101"
             :rrule "FREQ=DAILY;BYMONTH=2;BYMONTHDAY=30" :summary "Never")
            ;; INTERVAL=0 clamped to 1; sub-daily FREQ=HOURLY emits master once.
            (org-relay-ics-test--vevent
             :uid "hourly" :dtstart "20260510T100000Z"
             :rrule "FREQ=HOURLY;INTERVAL=0;COUNT=5" :summary "Hourly master"))))
         (items (org-relay-ics-test--pull-items
                 ics :now (org-relay-ics-test--utc 2026 5 10 12)
                 :days-back 0 :days-forward 3))
         (ids (mapcar #'org-relay-item-remote-id items)))
    (should (equal (cl-remove-if-not (lambda (id) (string-prefix-p "u-date_" id)) ids)
                   '("u-date_20260510" "u-date_20260511" "u-date_20260512")))
    ;; May 10 18:00 PDT = May 11 01:00Z; May 11 18:00 PDT = May 12 01:00Z.
    (should (equal (cl-remove-if-not (lambda (id) (string-prefix-p "u-timed_" id)) ids)
                   '("u-timed_20260511T010000Z" "u-timed_20260512T010000Z")))
    ;; 1995-01-01 was a Sunday; May 10 2026 is a Sunday -> matches fast-forward!
    (should (member "ff-daily_20260510" ids))
    (should-not (cl-some (lambda (id) (string-prefix-p "expired_" id)) ids))
    (should-not (cl-some (lambda (id) (string-prefix-p "impossible_" id)) ids))
    ;; Huge window (50,000 days) on unsatisfiable daily rule still terminates at 10k cap.
    (should (null (org-relay-ics-test--pull-items
                   (org-relay-ics-test--vcal
                    :events (list (org-relay-ics-test--vevent
                                   :uid "cap-hit" :dtstart "20260101"
                                   :rrule "FREQ=DAILY;BYMONTH=2;BYMONTHDAY=30")))
                   :now (org-relay-ics-test--utc 2026 5 10 12)
                   :days-back 0 :days-forward 50000)))
    (should (equal (cl-remove-if-not (lambda (id) (string-prefix-p "hourly_" id)) ids)
                   '("hourly_20260510T100000Z")))))

(ert-deftest org-relay-ics-exdate-count-and-recurrence-id-overrides ()
  "COUNT precedes EXDATE; overrides dedup by integer SEQUENCE and handle orphans/cancellations."
  (let* ((org-relay-ics--timezone t)
         (ics
          (org-relay-ics-test--vcal
           :events
           (list
            ;; COUNT=4 generates May 10, 11, 12, 13; EXDATE removes May 11 (UTC) and May 12 (VALUE=DATE).
            ;; Leaves May 10 and May 13 (NOT May 14!).
            (org-relay-ics-test--vevent
             :uid "series-1"
             :dtstart "20260510T090000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "PT1H"
             :rrule "FREQ=DAILY;COUNT=4"
             :exdates '("EXDATE:20260511T160000Z"
                        "EXDATE;VALUE=DATE:20260512")
             :summary "Standup")
            ;; Duplicate overrides for May 13 (one TZID, one Z): SEQUENCE=10 beats SEQUENCE=2.
            (org-relay-ics-test--vevent
             :uid "series-1"
             :recid "20260513T090000" :recid-params "TZID=America/Los_Angeles"
             :dtstart "20260513T110000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "PT1H"
             :sequence 2
             :last-modified "20260509T120000Z"
             :summary "Stale override")
            (org-relay-ics-test--vevent
             :uid "series-1"
             :recid "20260513T160000Z"
             :dtstart "20260513T140000" :dtstart-params "TZID=America/Los_Angeles"
             :duration "PT1H"
             :sequence 10
             :last-modified "20260509T100000Z"
             :summary "Moved standup")
            ;; Cancelled master does NOT expand its RRULE.
            (org-relay-ics-test--vevent
             :uid "cancelled-master"
             :dtstart "20260510T100000Z"
             :rrule "FREQ=DAILY;COUNT=3"
             :status "CANCELLED"
             :summary "Dead series")
            ;; Orphan active override (no master) emits directly.
            (org-relay-ics-test--vevent
             :uid "orphan-uid"
             :recid "20260511T150000Z"
             :dtstart "20260511T160000Z"
             :duration "PT30M"
             :summary "Orphan meeting")
            ;; Cancelled overrides: in-window emits in :deleted-ids; old out-of-window does NOT.
            (org-relay-ics-test--vevent
             :uid "cancel-ov"
             :dtstart "20260510T100000Z"
             :rrule "FREQ=DAILY;COUNT=3"
             :summary "Active series")
            (org-relay-ics-test--vevent
             :uid "cancel-ov"
             :recid "20260511T100000Z"
             :dtstart "20260511T100000Z"
             :status "CANCELLED"
             :summary "Cancelled Tuesday")
            ;; RECURRENCE-ID;VALUE=DATE suppresses timed master occurrence by local date.
            (org-relay-ics-test--vevent
             :uid "date-recid"
             :dtstart "20260510T090000" :dtstart-params "TZID=America/Los_Angeles"
             :rrule "FREQ=DAILY;COUNT=2"
             :summary "Master sync")
            (org-relay-ics-test--vevent
             :uid "date-recid"
             :recid "20260511" :recid-params "VALUE=DATE"
             :dtstart "20260511T150000" :dtstart-params "TZID=America/Los_Angeles"
             :summary "Date-keyed override")
            ;; Equal SEQUENCE tie-breaks on LAST-MODIFIED (newer wins regardless of order).
            (org-relay-ics-test--vevent
             :uid "lm-tie"
             :dtstart "20260510T120000Z"
             :sequence 2 :last-modified "20260509T200000Z"
             :summary "Newer LAST-MODIFIED")
            (org-relay-ics-test--vevent
             :uid "lm-tie"
             :dtstart "20260510T120000Z"
             :sequence 2 :last-modified "20260509T100000Z"
             :summary "Older LAST-MODIFIED")
            ;; Cancelled standalone: in-window emits in :deleted-ids; old unseen does not.
            (org-relay-ics-test--vevent
             :uid "cancel-standalone-in"
             :dtstart "20260512T100000Z"
             :status "CANCELLED"
             :summary "Cancelled now")
            (org-relay-ics-test--vevent
             :uid "cancel-standalone-old"
             :dtstart "20240101T100000Z"
             :status "CANCELLED"
             :summary "Cancelled years ago"))))
         (be (org-relay-ics-create
              :url "https://cal.example.com/feed.ics"
              :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12))
              :days-back 0 :days-forward 5
              :http-fn (lambda (_u _h) (list :status 200 :body ics))))
         (res (org-relay-backend-pull be nil))
         (items (plist-get res :items))
         (deleted (plist-get res :deleted-ids))
         (by-id (let ((ht (make-hash-table :test #'equal)))
                  (dolist (it items) (puthash (org-relay-item-remote-id it) it ht))
                  ht)))
    ;; series-1: May 10 (master) and May 13 (SEQUENCE=10 override, moved to 14:00 PDT = 21:00Z).
    (should (gethash "series-1_20260510T160000Z" by-id))
    (should-not (gethash "series-1_20260511T160000Z" by-id))
    (should-not (gethash "series-1_20260512T160000Z" by-id))
    (should-not (gethash "series-1_20260514T160000Z" by-id))
    (should (org-relay-test-item-p (gethash "series-1_20260513T160000Z" by-id)
              :title "Moved standup"
              :start (org-relay-test-time 2026 5 13 21 0)))
    ;; Cancelled master emitted zero items.
    (should-not (cl-some (lambda (it)
                           (string-prefix-p "cancelled-master"
                                            (org-relay-item-remote-id it)))
                         items))
    ;; Orphan override emitted directly.
    (should (org-relay-test-item-p (gethash "orphan-uid_20260511T150000Z" by-id)
              :title "Orphan meeting"
              :start (org-relay-test-time 2026 5 11 16 0)))
    ;; RECURRENCE-ID;VALUE=DATE suppressed May 11 timed master and emitted override.
    (should (gethash "date-recid_20260510T160000Z" by-id))
    (should-not (gethash "date-recid_20260511T160000Z" by-id))
    (should (org-relay-test-item-p (gethash "date-recid_20260511" by-id)
              :title "Date-keyed override"))
    ;; Equal SEQUENCE tie-broken by LAST-MODIFIED.
    (should (org-relay-test-item-p (gethash "lm-tie" by-id)
              :title "Newer LAST-MODIFIED"))
    ;; In-window cancelled override & standalone emit in :deleted-ids; ancient ones omitted.
    (should (gethash "cancel-ov_20260510T100000Z" by-id))
    (should-not (gethash "cancel-ov_20260511T100000Z" by-id))
    (should (gethash "cancel-ov_20260512T100000Z" by-id))
    (should (equal deleted '("cancel-ov_20260511T100000Z" "cancel-standalone-in")))))

(ert-deftest org-relay-ics-lookup-id-underscores-date-suffix-and-out-of-window ()
  "Lookup checks exact standalone UID before right-splitting and works out of window."
  (let* ((org-relay-ics--timezone t)
         (ics
          (org-relay-ics-test--vcal
           :events
           (list
            ;; Standalone UID ending in _YYYYMMDD must NOT be split!
            (org-relay-ics-test--vevent
             :uid "standup_20260501"
             :dtstart "20260820T100000Z"
             :summary "Standalone with date suffix")
            ;; Recurring UID containing underscores, tested far outside default window.
            (org-relay-ics-test--vevent
             :uid "team_sync_weekly"
             :dtstart "20260105T150000Z"
             :rrule "FREQ=WEEKLY"
             :summary "Weekly team sync"))))
         (be (org-relay-ics-create
              :url "https://cal.example.com/feed.ics"
              :now-fn (lambda () (org-relay-ics-test--utc 2026 5 10 12))
              :http-fn (lambda (_u _h) (list :status 200 :body ics)))))
    (should (org-relay-test-item-p (org-relay-backend-get be "standup_20260501")
              :remote-id "standup_20260501"
              :title "Standalone with date suffix"))
    ;; Dec 28, 2026 is a Monday (51 weeks after Jan 5, 2026), outside default 30d window.
    (should (org-relay-test-item-p
             (org-relay-backend-get be "team_sync_weekly_20261228T150000Z")
             :remote-id "team_sync_weekly_20261228T150000Z"
             :title "Weekly team sync"
             :start (org-relay-test-time 2026 12 28 15 0)))
    ;; Non-existent occurrence on Tuesday returns :not-found.
    (should (eq (org-relay-backend-get be "team_sync_weekly_20261229T150000Z")
                :not-found))
    ;; Bare UID of a recurring event returns :not-found (catches standalone->recurring).
    (should (eq (org-relay-backend-get be "team_sync_weekly")
                :not-found))))

;;; Section 6: End-to-end `org-relay-sync-source' & in-RAM `:seen' reconciliation

(ert-deftest org-relay-ics-e2e-sync-seen-reconciliation-and-sync-item-at-point ()
  "End-to-end sync imports, reconciles reschedules/deletions in 1 HTTP call, and supports item sync."
  (let* ((org-relay-ics--timezone "UTC")
         (current-now (org-relay-ics-test--utc 2026 5 10 12 0 0))
         (secret-url "https://cal.example.com/private/ultra-secret-url/basic.ics")
         (current-ics
          (org-relay-ics-test--vcal
           :events
           (list
            (org-relay-ics-test--vevent
             :uid "ev-move"
             :dtstart "20260512T140000Z"
             :dtend "20260512T150000Z"
             :summary "Dentist"
             :location "Downtown Clinic"
             :x-google-conference "https://meet.google.com/aaa-bbbb-ccc"
             :description "Bring insurance card")
            (org-relay-ics-test--vevent
             :uid "ev-del"
             :dtstart "20260511T090000Z"
             :dtend "20260511T093000Z"
             :rrule "FREQ=DAILY;COUNT=2"
             :summary "Daily check-in")
            (org-relay-ics-test--vevent
             :uid "ev-old"
             :dtstart "20260509"
             :dtend "20260510"
             :summary "Past day event"))))
         (http-calls 0)
         (be (org-relay-ics-create
              :url (lambda () secret-url)
              :days-back 2 :days-forward 5
              :now-fn (lambda () current-now)
              :http-fn (lambda (_u _h)
                         (setq http-calls (1+ http-calls))
                         (list :status 200 :body current-ics)))))
    ;; Verify read-only backend metadata.
    (should (org-relay-backend-read-only-p be))
    (should (equal (org-relay-backend-owned-fields be) '(title start end body)))
    (should (null (org-relay-backend-supported-statuses be)))
    (org-relay-test-with-scenario
        (:files '(("calendar.org" ""))
         :source-name 'cal
         :backend be
         :conflict-policy :prefer-remote
         :owned-fields '(title start end body location conference-url)
         :map '(:properties ((location . "LOCATION")
                             (conference-url . "CONFERENCE_URL"))))
      (let ((cal-file (org-relay-test-vault-file vault "calendar.org")))
        (setf (org-relay-source-target source) cal-file)
        ;; Sync 1: imports ev-move, ev-del (2 occurrences), and ev-old (4 headings total).
        (let ((r1 (org-relay-sync-source 'cal)))
          (should (org-relay-test-report-p r1
                    :source-name 'cal :clean t
                    :op-counts '(:import 4) :applied-count 4))
          (should (= http-calls 1)))
        ;; Cursor file exists, stores SHA-256 :url-hash, and NEVER contains plaintext URL.
        (should (file-exists-p org-relay-cursor-file))
        (let ((cursor-text (with-temp-buffer
                             (insert-file-contents org-relay-cursor-file)
                             (buffer-string))))
          (should (string-search ":url-hash" cursor-text))
          (should-not (string-search "ultra-secret-url" cursor-text)))
        (should (org-relay-test-heading-p (list cal-file :title "Dentist")
                  :todo nil
                  :body "Bring insurance card"
                  :relay-ref "cal/ev-move"
                  :prop '("LOCATION" . "Downtown Clinic")
                  :prop '("CONFERENCE_URL" . "https://meet.google.com/aaa-bbbb-ccc")))
        ;; Sync 2: unchanged feed -> clean noop in 1 HTTP call.
        (let ((r2 (org-relay-sync-source 'cal)))
          (should (org-relay-test-report-p r2
                    :source-name 'cal :clean t
                    :op-counts '(:noop 4) :applied-count 0))
          (should (= http-calls 2)))
        ;; Sync 3: reschedule ev-move to August (outside window!), delete ev-del master,
        ;; and advance clock by 3 days so ev-old ages out of window (kept untouched!).
        (setq current-now (org-relay-ics-test--utc 2026 5 13 12 0 0)
              current-ics
              (org-relay-ics-test--vcal
               :events
               (list
                (org-relay-ics-test--vevent
                 :uid "ev-move"
                 :dtstart "20260820T140000Z"
                 :dtend "20260820T150000Z"
                 :summary "Dentist (rescheduled)"
                 :location "Downtown Clinic"
                 :x-google-conference "https://meet.google.com/aaa-bbbb-ccc"
                 :description "Bring insurance card")
                (org-relay-ics-test--vevent
                 :uid "ev-old"
                 :dtstart "20260509"
                 :dtend "20260510"
                 :summary "Past day event"))))
        (let ((r3 (org-relay-sync-source 'cal)))
          ;; 1 update (ev-move rescheduled), 2 remote-deleted (ev-del occs), 1 noop (ev-old aged out).
          (should (org-relay-test-report-p r3
                    :source-name 'cal :clean t
                    :op-counts '(:update 1 :remote-deleted 2 :noop 1)
                    :applied-count 3))
          ;; Reconciliation used ZERO extra HTTP requests!
          (should (= http-calls 3)))
        (should (org-relay-test-heading-p (list cal-file :title "Dentist (rescheduled)")
                  :relay-ref "cal/ev-move"))
        (should (org-relay-test-heading-p (list cal-file :title "Past day event")
                  :relay-ref "cal/ev-old"))
        ;; Sync-item-at-point on out-of-window Dentist heading pulls a remote rename via `get'.
        (setq current-ics
              (org-relay-ics-test--vcal
               :events
               (list
                (org-relay-ics-test--vevent
                 :uid "ev-move"
                 :dtstart "20260820T140000Z"
                 :dtend "20260820T150000Z"
                 :summary "Dentist (confirmed)"
                 :location "Downtown Clinic"
                 :x-google-conference "https://meet.google.com/aaa-bbbb-ccc"
                 :description "Bring insurance card"))))
        (with-current-buffer (find-file-noselect cal-file)
          (goto-char (point-min))
          (re-search-forward "Dentist (rescheduled)")
          (beginning-of-line)
          (let ((r-item (org-relay-sync-item-at-point)))
            (should (org-relay-test-report-p r-item
                      :source-name 'cal :clean t
                      :op-counts '(:update 1) :applied-count 1)))
          (save-buffer))
        (should (org-relay-test-heading-p (list cal-file :title "Dentist (confirmed)")
                  :relay-ref "cal/ev-move"))
        ;; Sync-item-at-point when Dentist is deleted from feed -> :remote-deleted (unlinked).
        (setq current-ics (org-relay-ics-test--vcal))
        (with-current-buffer (find-file-noselect cal-file)
          (goto-char (point-min))
          (re-search-forward "Dentist (confirmed)")
          (beginning-of-line)
          (let ((r-del (org-relay-sync-item-at-point)))
            (should (org-relay-test-report-p r-del
                      :source-name 'cal :clean t
                      :op-counts '(:remote-deleted 1) :applied-count 1)))
          (save-buffer))
        (should (org-relay-test-heading-p (list cal-file :title "Dentist (confirmed)")
                  :relay-ref nil))))))

(ert-deftest org-relay-ics-standalone-to-recurring-conversion-reconciles-old-id ()
  "Converting a standalone UID to a recurring series deletes the old bare UID via `:seen'."
  (let* ((org-relay-ics--timezone t)
         (now (org-relay-ics-test--utc 2026 5 10 12 0 0))
         (ics-v1 (org-relay-ics-test--vcal
                  :events (list (org-relay-ics-test--vevent
                                 :uid "convert-me"
                                 :dtstart "20260511T100000Z"
                                 :summary "One-off"))))
         (ics-v2 (org-relay-ics-test--vcal
                  :events (list (org-relay-ics-test--vevent
                                 :uid "convert-me"
                                 :dtstart "20260511T100000Z"
                                 :rrule "FREQ=DAILY;COUNT=2"
                                 :summary "Now recurring"))))
         (cur-ics ics-v1)
         (be (org-relay-ics-create
              :url "https://cal.example.com/feed.ics"
              :days-back 0 :days-forward 5
              :now-fn (lambda () now)
              :http-fn (lambda (_u _h) (list :status 200 :body cur-ics))))
         (r1 (org-relay-backend-pull be nil)))
    (should (equal (mapcar #'org-relay-item-remote-id (plist-get r1 :items))
                   '("convert-me")))
    (setq cur-ics ics-v2)
    (let ((r2 (org-relay-backend-pull be (plist-get r1 :next-cursor))))
      (should (equal (plist-get r2 :deleted-ids) '("convert-me")))
      (should (equal (mapcar #'org-relay-item-remote-id (plist-get r2 :items))
                     '("convert-me_20260511T100000Z"
                       "convert-me_20260512T100000Z"))))))

(ert-deftest org-relay-ics-timezone-travel-yields-noop-not-delete ()
  "All-day event slipping out of window on LA->Tokyo travel stays active via `:seen' lookup."
  (let* ((ics (org-relay-ics-test--vcal
               :events
               (list (org-relay-ics-test--vevent
                      :uid "tz-edge"
                      :dtstart "20260510"
                      :dtend "20260511"
                      :summary "All-day conference"))))
         (now (org-relay-ics-test--utc 2026 5 10 18 0 0))
         (be (org-relay-ics-create
              :url "https://cal.example.com/feed.ics"
              :days-back 0 :days-forward 0
              :now-fn (lambda () now)
              :http-fn (lambda (_u _h) (list :status 200 :body ics)))))
    ;; Pull 1 in America/Los_Angeles (May 10 11:00 PDT):
    ;; tz-edge has LA bounds [May 10 07:00Z, May 11 07:00Z), inside LA May 10 window.
    (let* ((org-relay-ics--timezone "America/Los_Angeles")
           (r1 (org-relay-backend-pull be nil))
           (cursor1 (plist-get r1 :next-cursor)))
      (should (equal (mapcar #'org-relay-item-remote-id (plist-get r1 :items))
                     '("tz-edge")))
      ;; Pull 2 after traveling to Asia/Tokyo at May 10 20:00Z (May 11 05:00 JST):
      ;; Tokyo window is [May 10 15:00Z, May 11 15:00Z).  tz-edge's Tokyo bounds
      ;; [May 9 15:00Z, May 10 15:00Z) don't overlap, YET prior LA :seen bounds
      ;; [May 10 07:00Z, May 11 07:00Z) DO overlap -> RAM lookup emits active item
      ;; (excluded from new :seen) and zero :deleted-ids!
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
                                                 (org-relay-ics-test--utc-epoch 2026 5 10 16)
                                                 (org-relay-ics-test--utc-epoch 2026 5 10 17)))))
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
                      :dtstart "20260510T090000"
                      :dtstart-params "TZID=America/Los_Angeles"
                      :dtend "20260510T100000"
                      :dtend-params "TZID=America/Los_Angeles"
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
        ;; Only live-1's DTSTART/DTEND encoded in America/Los_Angeles (never the 200 old events!).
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
                  :remote-id "p1"
                  :title "Café"))))))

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
      (let* ((err (should-error (org-relay-backend-pull be nil)
                                :type 'org-relay-source-error))
             (rendered (format "%S" err)))
        (should (eq (plist-get (cddr err) :reason) :auth))
        (should (string-search "https://cal.example.com" (cadr err)))
        (dolist (leak '("pw" "secret-path" "tok=999" "LeakedMsg" "LeakedBody" "top-secret-hdr"))
          (should-not (string-search leak rendered)))))
    ;; 2. `plz-curl-error' -> `:transport' with static curl code/description only.
    (cl-letf (((symbol-function 'plz)
               (lambda (&rest _)
                 (signal 'plz-curl-error
                         (list "Curl error"
                               (make-plz-error
                                :message "LeakedCurlMsg secret-path"
                                :curl-error '(28 . "Operation timeout.")))))))
      (let* ((err (should-error (org-relay-backend-pull be nil)
                                :type 'org-relay-source-error))
             (rendered (format "%S" err)))
        (should (eq (plist-get (cddr err) :reason) :transport))
        (should (equal (plist-get (cddr err) :curl-error)
                       '(28 . "Operation timeout.")))
        (should-not (string-search "secret-path" rendered))
        (should-not (string-search "LeakedCurlMsg" rendered))))
    ;; 3. Unexpected `plz' sentinel `error' embedding `:headers' -> sanitized `:transport'.
    (cl-letf (((symbol-function 'plz)
               (lambda (&rest _)
                 (error "Plz: NO RESULT FROM PROCESS:p ARGS:(:headers ((\"Authorization\" . \"Bearer top-secret-hdr\")))"))))
      (let* ((err (should-error (org-relay-backend-pull be nil)
                                :type 'org-relay-source-error))
             (rendered (format "%S" err)))
        (should (eq (plist-get (cddr err) :reason) :transport))
        (should (string-search "https://cal.example.com" (cadr err)))
        (should-not (string-search "top-secret-hdr" rendered))
        (should-not (string-search "secret-path" rendered))))))

(provide 'org-relay-ics-test)

;;; org-relay-ics-test.el ends here
