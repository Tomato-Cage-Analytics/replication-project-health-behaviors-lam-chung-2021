# =============================================================================
# Replication and update of Lam & Chung (2021): IPSRT for bipolar disorder
# Reproduces the statistics in the Results from the pre-registered codebooks.
#
# Data (used exactly as posted, nothing is edited):
#   codebook-FUNCTIONING.csv          overall functioning
#   codebook-SYMPTOMS.csv             symptoms
#   LAM_REPLICATION-FUNCTIONING.csv   Lam & Chung's own coding, for Step 6 only
#   LAM_REPLICATION-SYMPTOMS.csv      Lam & Chung's own coding, for Step 6 only
#
# Direction: NEGATIVE g favours IPSRT, as in the report.
#
# Contents
#   Step 1  Effect sizes (Hedges' g)
#   Step 2  Samples: effect sizes, trials and participants
#   Step 3  Publication bias: robust Egger test, trim-and-fill
#   Step 4  Outliers and influence, and the models without them
#   Step 5  Pooled effects (three-level model, REML, rho = 0.5) with robust (CR2,
#           Satterthwaite) and model-based inference, prediction interval, Q and I2;
#           sensitivity analyses: leave-one-trial-out, rho = 0 to 0.9, borderline
#           trials added
#           Checks: other readings of the Methods (none of them is the reported result)
#   Step 6  Lam & Chung's own meta-analyses, as published and with Inder (2015) corrected
#
# The funnel and Baujat plots are saved as base-R-code-plots.pdf.
#
# Not computed here, because the codebooks do not hold the data: the search and
# screening counts, and the risk-of-bias ratings.
#
# Packages: metafor, clubSandwich
# Put this file and the four data files in the same folder, then
# Session > Set Working Directory > To Source File Location.
# =============================================================================

library(metafor)
library(clubSandwich)
options(width = 150)                  # keeps the wide tables on one line

# ---- Settings (values from the Methods) -------------------------------------
FILES         <- c(Functioning = "codebook-FUNCTIONING.csv", Symptoms = "codebook-SYMPTOMS.csv")
LAM_FILES     <- c(Functioning = "LAM_REPLICATION-FUNCTIONING.csv", Symptoms = "LAM_REPLICATION-SYMPTOMS.csv")
RHO           <- 0.5                   # assumed correlation between outcomes of one trial
RHO_GRID      <- seq(0, 0.9, by = 0.1)
PRE_POST_R    <- 0.5                   # pre-post r for change-score SDs (used if the codebook has no pre_post_r)
MIN_ROBUST_DF <- 4                     # robust df below this are flagged as unreliable (Tipton, 2015)
Z_OUTLIER     <- 1.96                  # |studentized deleted residual| above this = outlier

# Trials coded as borderline on eligibility: left out of the main analysis, added
# back in the sensitivity analysis.
BORDERLINE <- c("T8",    # Steardo (2020)
                "T12",   # Darwish (2024)
                "T13")   # Gupta (2020)

# Trials for which the codebook holds both a change score and post-treatment means
# (Mazaheri, 2026: F09 and S13). FALSE = change scores, as the codebook's es_source says;
# TRUE = post-treatment means and SDs, as the Methods say. Step 5 prints both.
POST_MEANS <- FALSE

# Outcomes outside the literal outcome definitions in the Methods (functioning:
# "occupational, social and impaired functioning"; symptoms: "depressive and manic symptoms,
# recovery, response and recurrence"). Used only for a check in Step 5, main analysis.
OUTSIDE_DEFINITION <- c("F04", "F06",          # quality of life, global functioning (GAF)
                        "S01", "S14",          # social rhythm stability / regularity
                        "S03", "S09",          # remission, readmission
                        "S13", "S16")          # suicidal behaviours / ideation

# Frank (1997) reports the first 38 patients of the Frank (2005) trial. The codebook gives both
# one trial id (T2) and the Methods treat multiple reports of a trial as one study, so they are
# one trial here (NULL = use the codebook's trial ids). Step 5 also prints the result with
# Frank (1997) as its own trial, as Lam & Chung (2021) had it: c(S01 = "T1").
TRIAL_RECODE <- NULL

# =============================================================================
# Step 1. Effect sizes
# =============================================================================
# Codebook column names -> names used below
RENAME <- c(STUDY = "study",
            m1_EXP_IPSRT = "m1", sd1_EXP_IPSRT = "sd1", n1_EXP_IPSRT = "n1", events1_EXP_IPSRT = "e1",
            m2_CONT = "m2", sd2_CONT = "sd2", n2_CONT = "n2", events2_CONT = "e2")
read_codebook <- function(file) {
  d <- read.csv(file, check.names = FALSE, stringsAsFactors = FALSE, encoding = "UTF-8")
  hit <- names(d) %in% names(RENAME)
  names(d)[hit] <- RENAME[names(d)[hit]]
  d
}
col <- function(d, nm) if (nm %in% names(d)) d[[nm]] else rep(NA, nrow(d))
num <- function(x) suppressWarnings(as.numeric(as.character(x)))
pnum <- function(x) num(sub("^\\s*[<>=]+\\s*", "", as.character(x)))   # "<0.001" -> 0.001
first_val <- function(a, b) ifelse(is.na(a), b, a)
Jc <- function(df) 1 - 3 / (4 * df - 1)       # Hedges' small-sample correction
# d (unsigned or signed) -> Hedges' g and its variance. Same large-sample variance as
# escalc(measure = "SMD") uses for the rows with means and SDs, so all rows match.
from_d <- function(d, n1, n2) {
  g <- Jc(n1 + n2 - 2) * d
  c(yi = g, vi = (n1 + n2) / (n1 * n2) + g^2 / (2 * (n1 + n2)))
}
# log odds ratio -> Hedges' g via Chinn (2000): d = lnOR * sqrt(3)/pi, Var = Var(lnOR) * 3/pi^2
from_logor <- function(lor, se, n1, n2) {
  j <- Jc(n1 + n2 - 2)
  c(yi = j * lor * sqrt(3) / pi, vi = j^2 * se^2 * 3 / pi^2)
}

# Effect sizes for one codebook: adds yi (Hedges' g), vi (its variance) and es_method.
# counts_first = TRUE is used only for a check in Step 5 (how the app scores Crowe, 2020).
effect_sizes <- function(dat, post_means = POST_MEANS, counts_first = FALSE, recode = TRIAL_RECODE) {
  dat$codebook_trial <- dat$trial
  hit <- dat$es_id %in% names(recode)
  dat$trial[hit] <- recode[as.character(dat$es_id[hit])]

  n1 <- num(dat$n1); n2 <- num(dat$n2)
  m1 <- num(dat$m1); sd1 <- num(dat$sd1); m2 <- num(dat$m2); sd2 <- num(dat$sd2)
  pp_r <- first_val(num(col(dat, "pre_post_r")), rep(PRE_POST_R, nrow(dat)))

  if (post_means) {                       # post-treatment means and SDs, where the codebook has them
    use <- is.na(m1) & !is.na(num(col(dat, "post_m1"))) & !is.na(num(col(dat, "post_m2")))
    m1[use] <- num(dat$post_m1)[use]; sd1[use] <- num(dat$post_sd1)[use]
    m2[use] <- num(dat$post_m2)[use]; sd2[use] <- num(dat$post_sd2)[use]
  }
  # Change scores, for rows still without means/SDs: change = post - pre,
  # SD(change) = sqrt(sd_pre^2 + sd_post^2 - 2 r sd_pre sd_post)
  fill_change <- function(m, s, pre_m, pre_s, post_m, post_s) {
    need <- is.na(m) | is.na(s)
    ok <- need & !is.na(pre_m) & !is.na(pre_s) & !is.na(post_m) & !is.na(post_s)
    m[ok] <- (post_m - pre_m)[ok]
    s[ok] <- sqrt(pre_s^2 + post_s^2 - 2 * pp_r * pre_s * post_s)[ok]
    list(m = m, s = s, filled = ok)
  }
  a1 <- fill_change(m1, sd1, num(col(dat, "pre_m1")),  num(col(dat, "pre_sd1")),
                    num(col(dat, "post_m1")), num(col(dat, "post_sd1")))
  a2 <- fill_change(m2, sd2, num(col(dat, "pre_m2")),  num(col(dat, "pre_sd2")),
                    num(col(dat, "post_m2")), num(col(dat, "post_sd2")))
  m1 <- a1$m; sd1 <- a1$s; m2 <- a2$m; sd2 <- a2$s
  dat$es_method <- NA_character_
  dat$es_method[a1$filled | a2$filled] <- "change_score_from_pre_post"

  # Direction: negative = favours IPSRT. es_sign (1 or -1) in the codebook turns each
  # effect that way: it multiplies the signed effect for means/SDs and event counts, and
  # the unsigned size for effects taken from a test statistic, reported d or p-value.

  has_means <- !is.na(m1) & !is.na(sd1) & !is.na(n1) & !is.na(m2) & !is.na(sd2) & !is.na(n2)
  dat$yi <- NA_real_; dat$vi <- NA_real_

  # (1) means and SDs: Hedges' g
  if (any(has_means)) {
    es <- escalc(measure = "SMD", m1i = m1[has_means], sd1i = sd1[has_means], n1i = n1[has_means],
                 m2i = m2[has_means], sd2i = sd2[has_means], n2i = n2[has_means])
    dat$yi[has_means] <- es$yi; dat$vi[has_means] <- es$vi
    dat$es_method[has_means & is.na(dat$es_method)] <- "means_sd"
  }

  # (2) other statistics, only for rows without means/SDs, in the Methods' order of priority:
  # reported d, chi-square, partial eta squared, t, F, p-value, then event counts. (No row
  # reports g, or a standard error or confidence interval that is needed.) The codebook
  # column es_source says how to read two columns: EFFECTSIZE is Cohen's d or partial eta
  # squared, and CHI_SQUARE/OR is a chi-square only where es_source is chi_square (for Crowe
  # readmission it is an odds ratio).
  stat_es <- function(i) {
    src  <- dat$es_source[i]
    size <- num(dat$EFFECTSIZE)[i]; chi <- num(dat[["CHI_SQUARE/OR"]])[i]
    tt   <- num(dat$t)[i];          ff  <- num(dat[["F"]])[i]; pv <- pnum(dat$P)[i]
    e1   <- num(dat$e1)[i];         e2  <- num(dat$e2)[i]
    N1 <- n1[i]; N2 <- n2[i]; has_counts <- !is.na(e1) && !is.na(e2)
    none <- c(yi = NA, vi = NA, m = NA)
    if (is.na(N1) || is.na(N2)) return(none)
    from_counts <- function() {
      a <- e1; b <- N1 - e1; c_ <- e2; d_ <- N2 - e2
      if (any(c(a, b, c_, d_) == 0)) { a <- a + .5; b <- b + .5; c_ <- c_ + .5; d_ <- d_ + .5 }
      c(from_logor(log(a * d_ / (b * c_)), sqrt(1/a + 1/b + 1/c_ + 1/d_), N1, N2), m = "events_chinn")
    }
    if (counts_first && has_counts)            return(from_counts())
    if (src == "reported_d" && !is.na(size))   return(c(from_d(abs(size), N1, N2), m = "reported_d"))
    if (src == "chi_square" && !is.na(chi))    { phi <- sqrt(chi / (N1 + N2)); return(c(from_d(2 * phi / sqrt(1 - phi^2), N1, N2), m = "chi_square_phi")) }
    if (src == "partial_eta2" && !is.na(size)) return(c(from_d(2 * sqrt(size / (1 - size)), N1, N2), m = "partial_eta2"))
    if (!is.na(tt))                            return(c(from_d(abs(tt) * sqrt(1 / N1 + 1 / N2), N1, N2), m = "t"))
    if (!is.na(ff))                            return(c(from_d(sqrt(ff) * sqrt(1 / N1 + 1 / N2), N1, N2), m = "F"))
    if (!is.na(pv)) {
      g <- from_d(qt(1 - pv / 2, N1 + N2 - 2) * sqrt(1 / N1 + 1 / N2), N1, N2)
      # es_sign turns a signed effect; where the row has event counts, the p-value (which has
      # no sign) takes its direction from the event rates (Crowe, 2020)
      if (has_counts) g["yi"] <- g["yi"] * sign(e1 / N1 - e2 / N2)
      return(c(g, m = "p_value"))
    }
    if (has_counts) return(from_counts())
    none
  }
  for (i in which(!has_means)) {
    r <- stat_es(i)
    dat$yi[i] <- as.numeric(r["yi"]); dat$vi[i] <- as.numeric(r["vi"]); dat$es_method[i] <- r["m"]
  }

  # (3) direction
  dat$sgn <- num(dat$es_sign)
  if (any(!dat$sgn %in% c(-1, 1)))
    stop("es_sign must be 1 or -1 for: ", paste(dat$study[!dat$sgn %in% c(-1, 1)], collapse = "; "))
  dat$yi <- dat$yi * dat$sgn

  # Rows without a usable effect are excluded (reported, not silently dropped)
  bad <- is.na(dat$yi) | is.na(dat$vi) | !is.finite(dat$yi) | !is.finite(dat$vi)
  if (any(bad)) { warning("Excluded (no usable effect size): ", paste(dat$study[bad], collapse = "; ")); dat <- dat[!bad, ] }

  # trial = level 3 (cluster), es_id = level 2
  dat[order(dat$trial, dat$es_id), ]
}

show <- function(x, digits = 3) {
  is_num <- vapply(x, is.numeric, logical(1)); x[is_num] <- lapply(x[is_num], round, digits)
  print(x, row.names = FALSE)
}
section <- function(...) cat("\n\n", strrep("=", 78), "\n", ..., "\n", strrep("=", 78), "\n", sep = "")
p_txt  <- function(p) ifelse(p < .001, "p < .001", paste0("p = ", sub("^0", "", sprintf("%.3f", p))))
ci_txt <- function(lo, hi) sprintf("[%.3f, %.3f]", lo, hi)
trial_names <- function(d) vapply(unique(d$trial), function(tr)       # "T2" -> "Frank (1997), Frank (2005)"
  paste(unique(sub(" - .*", "", d$study[d$trial == tr])), collapse = ", "), character(1))

ALL  <- lapply(FILES, function(f) effect_sizes(read_codebook(f)))     # with the borderline trials
MAIN <- lapply(ALL, function(d) d[!d$trial %in% BORDERLINE, ])        # main analyses

section("Step 1. Effect sizes (Hedges' g; negative favours IPSRT)")
for (dom in names(ALL)) {
  cat("\n", dom, "\n", sep = "")
  with(ALL[[dom]], show(data.frame(study, trial, es_id, method = es_method, n1 = num(n1), n2 = num(n2), g = yi, se = sqrt(vi),
                                   borderline = ifelse(trial %in% BORDERLINE, "yes", ""))))
}
cat("\nNote: change-score SDs used the codebook's pre_post_r, or r =", PRE_POST_R, "where it is empty.\n")

# =============================================================================
# Model functions
# =============================================================================
# Three-level model: outcomes (es_id) within trials, REML, sampling errors of outcomes
# from the same trial correlated at rho. test = "t" with dfs = "contain" gives the t
# version of the model-based test (df = trials - 1), as in the app.
fit_nested <- function(d, rho = RHO) {
  V <- vcalc(vi = vi, cluster = trial, obs = es_id, rho = rho, data = d)
  m <- rma.mv(yi, V, random = ~ 1 | trial/es_id, data = d, method = "REML", test = "t", dfs = "contain")
  list(model = m, V = as.matrix(V), data = d)
}
# One row per fit: robust (CR2 + Satterthwaite, trials as clusters) and model-based (z and t)
result <- function(d, rho = RHO, label = "") {
  f <- fit_nested(d, rho); m <- f$model
  ct <- coef_test(m, vcov = "CR2", cluster = d$trial)
  ci <- conf_int(m, vcov = "CR2", cluster = d$trial)
  g <- unname(m$beta[1]); half <- qt(.975, ci[["df"]]) * sqrt(ci[["SE"]]^2 + sum(m$sigma2))
  # I2, total and by level (Cheung, 2014)
  W <- solve(f$V); k <- nrow(d)
  P <- W - W %*% matrix(1, k, k) %*% W / sum(W)
  s2 <- (k - 1) / sum(diag(P))                       # typical sampling variance
  I2 <- 100 * m$sigma2 / (sum(m$sigma2) + s2)
  data.frame(label = label, effects = k, trials = length(unique(d$trial)), g = g,
             robust_lo = ci[["CI_L"]], robust_hi = ci[["CI_U"]], robust_df = ci[["df"]], robust_p = ct[["p_Satt"]],
             z_lo = g - qnorm(.975) * m$se, z_hi = g + qnorm(.975) * m$se, z_p = 2 * pnorm(-abs(g / m$se)),
             t_lo = m$ci.lb, t_hi = m$ci.ub, t_df = unname(m$ddf[1]), t_p = m$pval,
             pi_lo = g - half, pi_hi = g + half,
             Q = m$QE, Q_df = m$k - m$p, Q_p = m$QEp,
             I2_total = sum(I2), I2_between = I2[1], I2_within = I2[2])
}
print_result <- function(r) {
  cat(sprintf("%s: %d effect sizes, %d trials\n", r$label, r$effects, r$trials))
  cat(sprintf("  g = %.3f, 95%% PI %s\n", r$g, ci_txt(r$pi_lo, r$pi_hi)))
  cat(sprintf("  Robust (primary):  95%% CI %s, %s, df = %.3f%s\n", ci_txt(r$robust_lo, r$robust_hi), p_txt(r$robust_p),
              r$robust_df, ifelse(r$robust_df < MIN_ROBUST_DF, "  <-- df < 4, unreliable", "")))
  cat(sprintf("  Model-based, z:    95%% CI %s, %s\n", ci_txt(r$z_lo, r$z_hi), p_txt(r$z_p)))
  cat(sprintf("  Model-based, t:    95%% CI %s, %s, df = %d\n", ci_txt(r$t_lo, r$t_hi), p_txt(r$t_p), as.integer(r$t_df)))
  cat(sprintf("  Q(%d) = %.3f, %s; I2 = %.1f%% (%.1f%% between trials, %.1f%% within trials)\n",
              r$Q_df, r$Q, p_txt(r$Q_p), r$I2_total, r$I2_between, r$I2_within))
}

# =============================================================================
# Step 2. Samples
# =============================================================================
section("Step 2. Effect sizes, trials and participants")
sample_row <- function(d, label) {
  n <- num(d$n1) + num(d$n2)
  data.frame(analysis = label, effects = nrow(d), trials = length(unique(d$trial)),
             # largest analysed sample of each trial, by the codebook's trial ids, so that the
             # 38 Frank (1997) patients are not counted twice
             participants = sum(tapply(n, d$codebook_trial, max)))
}
SAMPLES <- do.call(rbind, lapply(names(ALL), function(dom) rbind(
  sample_row(MAIN[[dom]], paste0(dom, ", main analysis")),
  sample_row(ALL[[dom]],  paste0(dom, ", with borderline trials")))))
show(SAMPLES)
n_arm <- unlist(lapply(ALL, function(d) c(num(d$n1), num(d$n2))))
cat("Trials in either outcome group:", length(unique(unlist(lapply(ALL, `[[`, "trial")))), "\n")
cat("Analysed arm sizes:", min(n_arm), "to", max(n_arm), "\n")

# =============================================================================
# Step 3. Publication bias
# =============================================================================
# Egger test, robust-variance version: the three-level model with sqrt(1/n1 + 1/n2) as
# moderator, CR2 test of its slope (Rodgers & Pustejovsky, 2021).
egger <- function(d, label) {
  d$precision <- sqrt(1 / num(d$n1) + 1 / num(d$n2))
  V <- vcalc(vi = vi, cluster = trial, obs = es_id, rho = RHO, data = d)
  m <- rma.mv(yi, V, mods = ~ precision, random = ~ 1 | trial/es_id, data = d, method = "REML")
  ct <- coef_test(m, vcov = "CR2", cluster = d$trial)
  data.frame(analysis = label, slope = ct$beta[2], SE = ct$SE[2], df = ct$df_Satt[2], p = ct$p_Satt[2],
             flag = ifelse(ct$df_Satt[2] < MIN_ROBUST_DF, "df < 4: unreliable", ""))
}
# One inverse-variance-weighted composite per trial. Its variance uses the within-trial
# covariances implied by rho: w'Vw / (sum w)^2, w = 1/vi.
composites <- function(d) {
  V <- as.matrix(vcalc(vi = vi, cluster = trial, obs = es_id, rho = RHO, data = d))
  do.call(rbind, lapply(unique(d$trial), function(tr) {
    ix <- which(d$trial == tr); w <- 1 / d$vi[ix]
    data.frame(trial = tr, effects = length(ix), yi = sum(w * d$yi[ix]) / sum(w),
               vi = drop(t(w) %*% V[ix, ix, drop = FALSE] %*% w) / sum(w)^2)
  }))
}
trim_fill <- function(d, label) {
  f <- rma(yi, vi, data = composites(d), method = "REML", test = "knha")
  tf <- trimfill(f)
  data.frame(analysis = label, composites = f$k, missing = tf$k0, side = tf$side,
             g = unname(f$beta[1]), lo = f$ci.lb, hi = f$ci.ub, g_filled = unname(tf$beta[1]))
}
section("Step 3. Publication bias")
EGGER <- do.call(rbind, lapply(names(ALL), function(dom) rbind(
  egger(MAIN[[dom]], paste0(dom, ", main analysis")),
  egger(ALL[[dom]],  paste0(dom, ", with borderline trials")))))
cat("\nRobust-variance Egger test\n"); show(EGGER)
TRIMFILL <- do.call(rbind, lapply(names(MAIN), function(dom) trim_fill(MAIN[[dom]], paste0(dom, ", main analysis"))))
cat("\nTrim-and-fill on one composite effect per trial\n"); show(TRIMFILL)

# =============================================================================
# Step 4. Outliers and influence (main analyses)
# =============================================================================
# Residuals and hat values are per effect size; Cook's distance and DFBETAS are per
# trial (all its outcomes left out together). metafor has no DFFITS for rma.mv models, so it
# is computed here per effect size with the formula metafor uses for simpler models:
# (g - g without i) / sqrt(hat_i * marginal variance of i in the model without i).
dffits_mv <- function(d, m) vapply(seq_len(nrow(d)), function(i) {
  del <- fit_nested(d[-i, ])$model
  (m$beta[1] - del$beta[1]) / sqrt(hatvalues(m)[i] * (sum(del$sigma2) + d$vi[i]))
}, numeric(1))
section("Step 4. Outliers and influence")
OUTLIERS <- list(); INFLUENCE <- list(); EXCLUSIONS <- list()
for (dom in names(MAIN)) {
  d <- MAIN[[dom]]; m <- fit_nested(d)$model; p <- m$p; k <- nrow(d)
  es <- data.frame(study = d$study, trial = d$trial, z = as.numeric(rstudent(m)$z), hat = as.numeric(hatvalues(m)),
                   dffits = dffits_mv(d, m))
  es$outlier <- ifelse(abs(es$z) > Z_OUTLIER, "outlier", "")
  cook <- cooks.distance(m, cluster = d$trial); dfb <- dfbetas(m, cluster = d$trial)
  dfb_es <- dfbetas(m)
  tr <- data.frame(trial = names(cook), study = trial_names(d)[names(cook)], cook = as.numeric(cook),
                   dfbetas = as.numeric(dfb[names(cook), 1]))
  cut_cook <- qchisq(.5, p); cut_dff <- 3 * sqrt(p / (k - p))
  es$influential <- ifelse(abs(es$dffits) > cut_dff | es$hat > 3 * p / k | abs(dfb_es[[1]]) > 1, "influential", "")
  tr$influential <- ifelse(tr$cook > cut_cook | abs(tr$dfbetas) > 1, "influential", "")
  cat("\n", dom, "\n", sep = ""); show(es); cat("\n"); show(tr)
  cat(sprintf("Cut-offs: |z| > %.2f; Cook's D > %.3f; |DFBETAS| > 1; |DFFITS| > %.3f; hat > 3p/k = %.3f\n", Z_OUTLIER, cut_cook, cut_dff, 3 * p / k))
  cat(sprintf("Largest hat value = %.3f; largest |DFBETAS| = %.3f by trial, %.3f by effect size\n",
              max(es$hat), max(abs(tr$dfbetas)), max(abs(dfb_es[[1]]))))
  OUTLIERS[[dom]] <- es; INFLUENCE[[dom]] <- tr
  # models without them
  is_out <- es$outlier != ""; is_inf <- d$trial %in% c(tr$trial[tr$influential != ""], es$trial[es$influential != ""])
  ex <- rbind(result(d[!is_out, ], label = "without outlying effect sizes"),
              result(d[!is_inf, ], label = "without influential trials"),
              result(d[!is_out & !is_inf, ], label = "without both"))
  cat("\nModels without them\n")
  show(ex[, c("label", "effects", "trials", "g", "robust_lo", "robust_hi", "robust_df", "robust_p", "z_p")])
  EXCLUSIONS[[dom]] <- ex
}

# =============================================================================
# Step 5. Pooled effects and sensitivity analyses
# =============================================================================
section("Step 5. Pooled effects and sensitivity analyses")
cols <- c("label", "effects", "trials", "g", "robust_lo", "robust_hi", "robust_df", "robust_p", "z_lo", "z_hi", "z_p", "t_p")
POOLED <- list(); LEAVE_ONE_OUT <- list(); RHO_TABLE <- list()
for (dom in names(MAIN)) {
  d <- MAIN[[dom]]
  POOLED[[dom]] <- rbind(result(d, label = paste0(dom, ", main analysis (borderline trials excluded)")),
                         result(ALL[[dom]], label = paste0(dom, ", with borderline trials")))
  cat("\n"); print_result(POOLED[[dom]][1, ])
  cat("\n"); print_result(POOLED[[dom]][2, ])
  nm <- trial_names(d)
  LEAVE_ONE_OUT[[dom]] <- do.call(rbind, lapply(names(nm), function(tr)
    result(d[d$trial != tr, ], label = paste("without", nm[[tr]]))))
  cat("\n", dom, ": leave-one-trial-out\n", sep = ""); show(LEAVE_ONE_OUT[[dom]][, cols])
  RHO_TABLE[[dom]] <- do.call(rbind, lapply(RHO_GRID, function(r) result(d, rho = r, label = sprintf("rho = %.1f", r))))
  cat("\n", dom, ": assumed correlation\n", sep = ""); show(RHO_TABLE[[dom]][, cols])
}

# Checks: how the main analyses change under other readings. The first row is the reported one.
main_set <- function(dom, ...) { d <- effect_sizes(read_codebook(FILES[[dom]]), ...); d[!d$trial %in% BORDERLINE, ] }
strict <- function(d) d[!d$es_id %in% OUTSIDE_DEFINITION, ]
CHECKS <- list()
for (dom in names(FILES)) {
  CHECKS[[dom]] <- rbind(
    result(MAIN[[dom]], label = "as reported"),
    if (dom == "Symptoms") result(main_set(dom, counts_first = TRUE), label = "Crowe from event counts (as in the app)"),
    if (dom == "Symptoms") result(main_set(dom, recode = c(S01 = "T1")), label = "Frank (1997) as its own trial"),
    result(main_set(dom, post_means = FALSE), label = "Mazaheri from change scores"),
    result(main_set(dom, post_means = TRUE), label = "Mazaheri from post-treatment means"),
    result(strict(main_set(dom, post_means = FALSE)), label = "literal outcome definitions, Mazaheri change scores"),
    result(strict(main_set(dom, post_means = TRUE)), label = "literal outcome definitions, Mazaheri post means"))
  cat("\n", dom, ": checks\n", sep = ""); show(CHECKS[[dom]][, cols])
}

# Funnel and Baujat plots (Baujat needs independent effects: one composite per trial)
pdf("base-R-code-plots.pdf", width = 8, height = 6)
for (dom in names(MAIN)) {
  funnel(fit_nested(MAIN[[dom]])$model, main = paste0(dom, ": funnel plot"), xlab = "Hedges' g (negative favours IPSRT)")
  cp <- composites(MAIN[[dom]])
  bj <- baujat(rma(yi, vi, data = cp, method = "REML", slab = trial), symbol = 19, grid = FALSE,
               main = paste0(dom, ": Baujat plot, one composite per trial"))
  nm <- trial_names(MAIN[[dom]])[cp$trial]
  big <- bj$y > 0.1 * max(bj$y)                             # name the trials that stand out
  text(bj$x[big], bj$y[big], nm[big], cex = .8, pos = ifelse(bj$x[big] > max(bj$x) / 2, 2, 4))
  cat("\n", dom, ": Baujat plot values\n", sep = "")
  show(data.frame(trial = cp$trial, study = nm, heterogeneity = bj$x, influence = bj$y))
}
invisible(dev.off())

# =============================================================================
# Step 6. Lam & Chung (2021): as published, and with Inder (2015) corrected
# =============================================================================
# DerSimonian-Laird random-effects model, one effect size per study, as they used. Their
# files code Inder (2015) as favouring IPSRT; the correction reverses that sign.
section("Step 6. Lam & Chung's own meta-analyses (DerSimonian-Laird)")
LAM <- do.call(rbind, lapply(names(LAM_FILES), function(dom) {
  d <- effect_sizes(read_codebook(LAM_FILES[[dom]]))
  fixed <- d; i <- grepl("^Inder", d$study); fixed$yi[i] <- -d$yi[i]
  one <- function(x, coding) {
    f <- rma(yi, vi, data = x, method = "DL")
    data.frame(domain = dom, coding = coding, k = f$k, g = unname(f$beta[1]), lo = f$ci.lb, hi = f$ci.ub, p = f$pval,
               I2 = f$I2, Q = f$QE, Q_p = f$QEp)
  }
  rbind(one(d, "as published"), one(fixed, "Inder (2015) corrected"))
}))
show(transform(LAM, p = p_txt(p), Q_p = p_txt(Q_p)))

cat("\n")
print(sessionInfo())
