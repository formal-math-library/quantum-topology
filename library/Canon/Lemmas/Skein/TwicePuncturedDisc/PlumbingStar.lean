/-
The angular velocity, about the centre of the right hole, of a path written in the coordinates of
the fold of the cylinder onto the plane.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingCross

/-!
# The angular velocity of a path in the coordinates of the fold

For a path `t ↦ (foldX (μ t) (ϑ t), foldY (μ t) (ϑ t))` of the plane and a point `(a, 0)` of the
axis, the quantity `(x - a) y' - y x'`, whose sign is that of the angular velocity of the path
about `(a, 0)`, is a positive multiple of

`c n (10/3 N³ s - a (2 N² - 1) n) μ' - 10/3 N² μ (N n - 5a/6 s) ϑ'`,

where `s = sin ϑ`, `c = cos ϑ`, `N = nrm μ`, `n = nrm s`.  This file proves this and gives the
conditions on `(μ, ϑ)` and on the velocity `(μ', ϑ')` under which this form is positive for
`a = 2`, the centre of the right hole.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.star_fold_pos`: the angular velocity is positive when the
  form is.
* `Skein.TwicePuncturedDisc.Plumbing.star_pos_of_neg`: the form is positive in the upper half of
  the cylinder when `μ` decreases and `ϑ` does not increase.
* `Skein.TwicePuncturedDisc.Plumbing.star_pos_of_ratio`: it is positive on the left of the
  upper half when `μ` decreases faster than `ϑ` increases.
-/

open Real

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-- The quantity `(x - a) y' - y x'` along a path in the coordinates of the fold. -/
theorem star_fold_eq {μ ϑ : ℝ → ℝ} {μ' ϑ' t : ℝ} (a : ℝ) (hμ : HasDerivAt μ μ' t)
    (hϑ : HasDerivAt ϑ ϑ' t) :
    (foldX (μ t) (ϑ t) - a) * deriv (fun t => foldY (μ t) (ϑ t)) t -
        foldY (μ t) (ϑ t) * deriv (fun t => foldX (μ t) (ϑ t)) t =
      10 / (3 * nrm (μ t) * nrm (sin (ϑ t)) ^ 3) *
        (cos (ϑ t) * nrm (sin (ϑ t)) *
            (10 / 3 * nrm (μ t) ^ 3 * sin (ϑ t) -
              a * (2 * nrm (μ t) ^ 2 - 1) * nrm (sin (ϑ t))) * μ' -
          10 / 3 * nrm (μ t) ^ 2 * μ t * (nrm (μ t) * nrm (sin (ϑ t)) - 5 * a / 6 * sin (ϑ t)) *
            ϑ') := by
  rw [(hasDerivAt_foldX_comp hμ hϑ).deriv, (hasDerivAt_foldY_comp hμ hϑ).deriv, foldX, foldY]
  have hn2 := nrm_sq (sin (ϑ t))
  have hN2 := nrm_sq (μ t)
  have hsc := sin_sq_add_cos_sq (ϑ t)
  have hN0 := nrm_ne_zero (μ t)
  have hn0 := nrm_ne_zero (sin (ϑ t))
  field_simp
  linear_combination
    (-(145800 * nrm (μ t) * sin (ϑ t) * nrm (sin (ϑ t)) ^ 2 * cos (ϑ t) * μ') +
        87480 * a * nrm (sin (ϑ t)) ^ 3 * cos (ϑ t) * μ') * hN2 +
      (145800 * nrm (μ t) ^ 3 * μ t * ϑ') * hn2 - (145800 * nrm (μ t) ^ 3 * μ t * ϑ') * hsc

/-- The path in the coordinates of the fold turns in the positive sense about the centre `(2, 0)`
of the right hole where the form in its velocity is positive. -/
theorem star_fold_pos {μ ϑ : ℝ → ℝ} {μ' ϑ' t : ℝ} (hμ : HasDerivAt μ μ' t)
    (hϑ : HasDerivAt ϑ ϑ' t)
    (h : 0 < cos (ϑ t) * nrm (sin (ϑ t)) *
          (10 / 3 * nrm (μ t) ^ 3 * sin (ϑ t) - 2 * (2 * nrm (μ t) ^ 2 - 1) * nrm (sin (ϑ t))) *
            μ' -
        10 / 3 * nrm (μ t) ^ 2 * μ t * (nrm (μ t) * nrm (sin (ϑ t)) - 5 / 3 * sin (ϑ t)) * ϑ') :
    0 < (foldX (μ t) (ϑ t) - 2) * deriv (fun t => foldY (μ t) (ϑ t)) t -
      foldY (μ t) (ϑ t) * deriv (fun t => foldX (μ t) (ϑ t)) t := by
  rw [star_fold_eq 2 hμ hϑ]
  have hN0 := nrm_pos (μ t)
  have hn0 := nrm_pos (sin (ϑ t))
  have e : (5 * 2 / 6 : ℝ) = 5 / 3 := by norm_num
  rw [e]
  positivity

/-! ### Positivity of the form about the centre of the right hole

In the following lemmas `N`, `n`, `s`, `c` stand for `nrm μ`, `nrm (sin ϑ)`, `sin ϑ`, `cos ϑ`. -/

/-- The factor of `μ'` in the form is negative in the region `|μ| ≤ 9/10`, away from the axis
`c = 0`. -/
theorem star_coeff_neg {N n s c μ : ℝ} (hN : N ^ 2 = 1 + 16 / 9 * μ ^ 2)
    (hn : n ^ 2 = 1 + 16 / 9 * s ^ 2) (hsc : s ^ 2 + c ^ 2 = 1) (hN0 : 0 < N) (hn0 : 0 < n)
    (hc : c ≠ 0) (hμ : |μ| ≤ 9 / 10) : 10 / 3 * N ^ 3 * s - 2 * (2 * N ^ 2 - 1) * n < 0 := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hμ2 : μ ^ 2 ≤ 81 / 100 := by
    have := abs_le.1 hμ
    nlinarith
  have hN1 : 1 ≤ N := by nlinarith [sq_nonneg μ]
  have hN2 : N ≤ 8 / 5 := by nlinarith
  have hns : 5 / 3 * s < n := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  rcases le_or_gt s 0 with hs | hs
  · have h1 : N ^ 3 * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
    have h2 : 0 < (2 * N ^ 2 - 1) * n := mul_pos (by nlinarith) hn0
    linarith
  · have h1 : (2 * N ^ 2 - 1) * (5 / 3 * s) < (2 * N ^ 2 - 1) * n :=
      mul_lt_mul_of_pos_left hns (by nlinarith)
    have h2 : (N ^ 3 - 2 * N ^ 2 + 1) * s ≤ 0 := by
      have h3 : N ^ 3 - 2 * N ^ 2 + 1 ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hN1) (sub_nonneg.2 hN2),
          mul_nonneg (mul_nonneg (sub_nonneg.2 hN1) (sub_nonneg.2 hN2)) hN0.le]
      exact mul_nonpos_of_nonpos_of_nonneg h3 hs.le
    nlinarith

/-- The factor of `ϑ'` in the form is nonnegative for `μ ≥ 0`. -/
theorem star_coeff_nonneg {N n s c μ : ℝ} (hN : N ^ 2 = 1 + 16 / 9 * μ ^ 2)
    (hn : n ^ 2 = 1 + 16 / 9 * s ^ 2) (hsc : s ^ 2 + c ^ 2 = 1) (hN0 : 0 < N) (hn0 : 0 < n) :
    0 ≤ N * n - 5 / 3 * s := by
  have hN1 : 1 ≤ N := by nlinarith [sq_nonneg μ]
  have hns : 5 / 3 * s ≤ n := by
    by_contra h
    rw [not_le] at h
    nlinarith [sq_nonneg c]
  nlinarith

/-- The form is positive where `c > 0`, `0 ≤ μ ≤ 9/10`, when `μ` decreases and `ϑ` does not
increase: both of its terms have the right sign. -/
theorem star_pos_of_neg {N n s c μ μ' ϑ' : ℝ} (hN : N ^ 2 = 1 + 16 / 9 * μ ^ 2)
    (hn : n ^ 2 = 1 + 16 / 9 * s ^ 2) (hsc : s ^ 2 + c ^ 2 = 1) (hN0 : 0 < N) (hn0 : 0 < n)
    (hc : 0 < c) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 9 / 10) (hμ' : μ' < 0) (hϑ' : ϑ' ≤ 0) :
    0 < c * n * (10 / 3 * N ^ 3 * s - 2 * (2 * N ^ 2 - 1) * n) * μ' -
      10 / 3 * N ^ 2 * μ * (N * n - 5 / 3 * s) * ϑ' := by
  have hA := star_coeff_neg hN hn hsc hN0 hn0 hc.ne' (by rw [abs_of_nonneg hμ0]; exact hμ1)
  have hB := star_coeff_nonneg hN hn hsc hN0 hn0
  have h1 : 0 < c * n * (10 / 3 * N ^ 3 * s - 2 * (2 * N ^ 2 - 1) * n) * μ' :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hc hn0) hA) hμ'
  have h2 : 10 / 3 * N ^ 2 * μ * (N * n - 5 / 3 * s) * ϑ' ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hϑ'
  linarith

/-- The comparison of the two terms of the form at the extreme velocities, for `s = 0`. -/
theorem star_ratio_aux {N μ k : ℝ} (hN : N ^ 2 = 1 + 16 / 9 * μ ^ 2) (hN0 : 0 < N)
    (hk : (23 / 25 : ℝ) ^ 2 ≤ k) (hμ0 : 0 < μ) (hμ1 : μ ≤ 17 / 40) :
    10 / 3 * N ^ 3 * μ < 2 * k * (2 * N ^ 2 - 1) := by
  have hμ2 : μ ^ 2 ≤ (17 / 40) ^ 2 := by nlinarith
  have hN2 : N ≤ 23 / 20 := by nlinarith
  have e1 : N * (N ^ 2 * μ) ≤ 23 / 20 * (N ^ 2 * μ) :=
    mul_le_mul_of_nonneg_right hN2 (by positivity)
  have e2 : (0 : ℝ) ≤ 2 * N ^ 2 - 1 := by nlinarith [sq_nonneg μ]
  have e3 : (23 / 25 : ℝ) ^ 2 * (2 * N ^ 2 - 1) ≤ k * (2 * N ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right hk e2
  have e4 : μ ^ 2 * μ ≤ μ ^ 2 * (17 / 40) := mul_le_mul_of_nonneg_left hμ1 (sq_nonneg μ)
  have e5 : 0 ≤ (17 / 40 - μ) * (5 / 2 - 3 * μ) :=
    mul_nonneg (by linarith) (by linarith)
  rw [hN] at e1 e3
  have e6 : N ^ 3 * μ = N * (N ^ 2 * μ) := by ring
  rw [hN] at e6
  nlinarith

/-- The form is positive where `s ≤ 0`, `c ≥ 23/25`, `0 < μ ≤ 17/40`, when `μ` decreases at
least `q ≥ 23/25` times as fast as `ϑ` increases. -/
theorem star_pos_of_ratio {N n s c μ μ' ϑ' q κ : ℝ} (hN : N ^ 2 = 1 + 16 / 9 * μ ^ 2)
    (hn : n ^ 2 = 1 + 16 / 9 * s ^ 2) (hsc : s ^ 2 + c ^ 2 = 1) (hN0 : 0 < N) (hn0 : 0 < n)
    (hs : s ≤ 0) (hc : 23 / 25 ≤ c) (hq : 23 / 25 ≤ q) (hμ0 : 0 < μ) (hμ1 : μ ≤ 17 / 40)
    (hκ : 0 < κ) (hμ' : μ' ≤ -(q * κ)) (hϑ' : ϑ' ≤ κ) :
    0 < c * n * (10 / 3 * N ^ 3 * s - 2 * (2 * N ^ 2 - 1) * n) * μ' -
      10 / 3 * N ^ 2 * μ * (N * n - 5 / 3 * s) * ϑ' := by
  have hc0 : 0 < c := by linarith
  have hq0 : 0 < q := by linarith
  have hN1 : 1 ≤ N := by nlinarith [sq_nonneg μ]
  have hn1 : 1 ≤ n := by nlinarith [sq_nonneg s]
  have hcq : (23 / 25 : ℝ) ^ 2 ≤ c * q := by
    have := mul_le_mul hc hq (by norm_num) hc0.le
    linarith
  have hA := star_coeff_neg hN hn hsc hN0 hn0 hc0.ne'
    (by rw [abs_of_pos hμ0]; linarith)
  have hB : 0 < N * n - 5 / 3 * s := by
    have := mul_pos hN0 hn0
    linarith
  -- the two terms are bounded below by their values at the extreme velocities
  have h1 : c * n * (10 / 3 * N ^ 3 * s - 2 * (2 * N ^ 2 - 1) * n) * -(q * κ) ≤
      c * n * (10 / 3 * N ^ 3 * s - 2 * (2 * N ^ 2 - 1) * n) * μ' :=
    mul_le_mul_of_nonpos_left hμ' (mul_neg_of_pos_of_neg (mul_pos hc0 hn0) hA).le
  have h2 : 10 / 3 * N ^ 2 * μ * (N * n - 5 / 3 * s) * ϑ' ≤
      10 / 3 * N ^ 2 * μ * (N * n - 5 / 3 * s) * κ :=
    mul_le_mul_of_nonneg_left hϑ' (by positivity)
  -- the comparison of the two extreme values
  have h3 := star_ratio_aux hN hN0 hcq hμ0 hμ1
  have h4 : 5 / 3 * μ < c * q * n * N := by
    have e1 : (1 : ℝ) ≤ n * N := one_le_mul_of_one_le_of_one_le hn1 hN1
    have e2 : 0 ≤ c * q * (n * N - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have e1 : 0 ≤ n * (n - 1) * (2 * (c * q) * (2 * N ^ 2 - 1)) := by
    have e : 0 < 2 * (c * q) * (2 * N ^ 2 - 1) := lt_trans (by positivity) h3
    exact mul_nonneg (mul_nonneg hn0.le (by linarith)) e.le
  have e2 : 0 < n * (2 * (c * q) * (2 * N ^ 2 - 1) - 10 / 3 * N ^ 3 * μ) :=
    mul_pos hn0 (by linarith)
  have e3 : 0 ≤ -s * (10 / 3 * N ^ 2 * (c * q * n * N - 5 / 3 * μ)) :=
    mul_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))
  have h5 : 0 < (c * q * n * (2 * (2 * N ^ 2 - 1) * n - 10 / 3 * N ^ 3 * s) -
      10 / 3 * N ^ 2 * μ * (N * n - 5 / 3 * s)) * κ :=
    mul_pos (by linarith) hκ
  linarith

end Skein.TwicePuncturedDisc.Plumbing
