/-
Points of the plane on the rays of two-centre coordinates.
-/
import Canon.Lemmas.Skein.TwoCentre.Charts
import Canon.Lemmas.Skein.TwoCentre.Radii

/-!
# Points on the rays of two-centre coordinates

Let `f > 0`, and describe the points `W` of the plane by the two-centre coordinates `(R, α)` of
`W ^ 2 - f ^ 2 = R * exp (α * I)`.  This file collects facts about single points:

* `Skein.TwoCentre.exists_sq_eq_of_ne`, `Skein.TwoCentre.exists_loopChart_eq`: every point other
  than the two centres has two-centre coordinates, and is a point of the loop chart;
* `Skein.TwoCentre.one_add_cos_lt_of_abs_le`: the rays through the box `|re W| ≤ f / 5`,
  `|im W| ≤ f / 10` about the midpoint have their angle close to `π`;
* `Skein.TwoCentre.re_ne_zero_of_sq_eq`: the rays of an angle other than `π` do not meet the
  imaginary axis;
* `Skein.TwoCentre.sq_sub_re_sq_le`: a lower bound for the radius by the real part;
* `Skein.TwoCentre.chartAnnulus_loopChart_circleRadius`: the round annuli about the midpoint are
  annuli of the loop chart.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

open Skein.PlanarAnnuli Skein.CircleBand

variable {f r α : ℝ} {W : ℂ}

/-- Every point other than the two centres has two-centre coordinates of a positive radius. -/
theorem exists_sq_eq_of_ne (h : W ^ 2 ≠ (f : ℂ) ^ 2) :
    ∃ R α : ℝ, 0 < R ∧ W ^ 2 = (R : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2 := by
  refine ⟨‖W ^ 2 - (f : ℂ) ^ 2‖, Complex.arg (W ^ 2 - (f : ℂ) ^ 2),
    norm_pos_iff.2 (sub_ne_zero.2 h), ?_⟩
  rw [Complex.norm_mul_exp_arg_mul_I]
  ring

/-- Every point other than the two centres is a point of the loop chart, of a positive
radius. -/
theorem exists_loopChart_eq (m : ℂ) {z : ℂ} (h : (z - m) ^ 2 ≠ (f : ℂ) ^ 2) :
    ∃ s R : ℝ, 0 < R ∧ loopChart m f (s, R) = z := by
  obtain ⟨R, α, hR, hW⟩ := exists_sq_eq_of_ne h
  have e : 2 * Real.pi * (2 * (α / (4 * Real.pi))) = α := by
    have := Real.pi_ne_zero
    field_simp
    ring
  have h1 : (z - m) ^ 2 = (f : ℂ) ^ 2 + R * curve (2 * (α / (4 * Real.pi))) := by
    rw [hW, curve_eq_exp, e]
    ring
  rcases loopChart_eq_or_of_sq_eq h1 with h2 | h2
  · exact ⟨_, R, hR, h2⟩
  · exact ⟨_, R, hR, h2⟩

/-- **The rays through the box about the midpoint.**  A ray through a point with real part at
most `f / 5` and imaginary part at most `f / 10` in absolute value has its angle close to
`π`. -/
theorem one_add_cos_lt_of_abs_le (hf : 0 < f) (hr : 0 < r)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2)
    (hre : |W.re| ≤ f / 5) (him : |W.im| ≤ f / 10) : 1 + Real.cos α < 1 / 1000 := by
  obtain ⟨h1, h2⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
  have hU : W.re ^ 2 ≤ f ^ 2 / 25 := by
    have := sq_le_sq' (abs_le.1 hre).1 (abs_le.1 hre).2
    nlinarith
  have hV : W.im ^ 2 ≤ f ^ 2 / 100 := by
    have := sq_le_sq' (abs_le.1 him).1 (abs_le.1 him).2
    nlinarith
  have hU0 := sq_nonneg W.re
  have hV0 := sq_nonneg W.im
  have hf2 : 0 < f ^ 2 := by positivity
  -- `A = - r cos α` and `r² = A² + 4 U V`
  have hsq : r ^ 2 = (f ^ 2 + W.im ^ 2 - W.re ^ 2) ^ 2 + 4 * W.re ^ 2 * W.im ^ 2 := by
    have h3 := Real.sin_sq_add_cos_sq α
    have h4 : r ^ 2 = (r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2 := by
      linear_combination (-r ^ 2) * h3
    rw [h4, ← h2]
    have h5 : r * Real.cos α = -(f ^ 2 + W.im ^ 2 - W.re ^ 2) := by linarith
    rw [h5]
    ring
  by_contra hcon
  rw [not_lt] at hcon
  have h6 : 1000 * (f ^ 2 + W.im ^ 2 - W.re ^ 2) ≤ 999 * r := by nlinarith
  have hA : 24 / 25 * f ^ 2 ≤ f ^ 2 + W.im ^ 2 - W.re ^ 2 := by linarith
  have h7 : 4 * W.re ^ 2 * W.im ^ 2 ≤ f ^ 2 * f ^ 2 / 625 := by nlinarith
  nlinarith

/-- A ray of an angle other than `π` does not meet the imaginary axis. -/
theorem re_ne_zero_of_sq_eq (hr : 0 < r)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2)
    (hα : Real.cos α ≠ -1) : W.re ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
  rw [h0] at h1 h2
  have hs : Real.sin α = 0 := by
    rcases mul_eq_zero.1 (by linarith : r * Real.sin α = 0) with h | h
    · exact absurd h hr.ne'
    · exact h
  have hc := Real.sin_sq_add_cos_sq α
  rw [hs] at hc
  have hc1 : Real.cos α = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show Real.cos α ^ 2 = 1 ^ 2 by linarith) with h | h
    · exact h
    · exact absurd h hα
  rw [hc1] at h1
  nlinarith [sq_nonneg W.im, sq_nonneg f]

/-- The radius of a point is at least `f ^ 2` minus the square of its real part. -/
theorem sq_sub_re_sq_le (hr : 0 ≤ r)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    f ^ 2 - W.re ^ 2 ≤ r := by
  obtain ⟨h1, -⟩ := re_sq_sub_im_sq_and_of_sq_eq hW
  nlinarith [sq_nonneg W.im, Real.neg_one_le_cos α]

/-- The radius at which the ray of a smooth angle crosses a circle about the midpoint is
smooth. -/
theorem contDiff_circleRadius_comp {P : ℝ} (hfP : |f| < P) {α : ℝ → ℝ}
    (hα : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ fun s => circleRadius f P (α s) :=
  (contDiffOn_circleRadius f).comp_contDiff (f := fun s => ((P, α s) : ℝ × ℝ))
    (contDiff_const.prodMk hα) fun _ => hfP

/-- **Round annuli in the loop chart.**  The round annulus about the midpoint between two radii
more than `|f|` is the annulus of the loop chart between the radii at which the rays cross the
two circles. -/
theorem chartAnnulus_loopChart_circleRadius (m : ℂ) {P₁ P₂ : ℝ} (hf : |f| < P₁)
    (h12 : P₁ ≤ P₂) :
    chartAnnulus (loopChart m f) (fun s => circleRadius f P₁ (4 * Real.pi * s))
        (fun s => circleRadius f P₂ (4 * Real.pi * s)) =
      {z | P₁ ≤ ‖z - m‖ ∧ ‖z - m‖ ≤ P₂} := by
  ext z
  constructor
  · rintro ⟨s, R, h1, h2, rfl⟩
    have hW := loopChart_sub_sq_exp m f s R
    have hR : 0 ≤ R := (circleRadius_pos hf (4 * Real.pi * s)).le.trans h1
    exact ⟨not_lt.1 fun h => not_lt.2 h1 ((norm_lt_iff_lt_circleRadius hf hR hW).1 h),
      (norm_le_iff_le_circleRadius (hf.trans_le h12) hR hW).2 h2⟩
  · rintro ⟨h1, h2⟩
    have hne : (z - m) ^ 2 ≠ (f : ℂ) ^ 2 := by
      intro h
      have h3 := congrArg norm h
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h3
      have h4 : ‖z - m‖ = |f| :=
        (pow_left_inj₀ (norm_nonneg _) (abs_nonneg f) two_ne_zero).1 h3
      linarith
    obtain ⟨s, R, hR, rfl⟩ := exists_loopChart_eq m hne
    have hW := loopChart_sub_sq_exp m f s R
    exact ⟨s, R, not_lt.1 fun h => not_lt.2 h1 ((norm_lt_iff_lt_circleRadius hf hR.le hW).2 h),
      (norm_le_iff_le_circleRadius (hf.trans_le h12) hR.le hW).1 h2, rfl⟩

end Skein.TwoCentre
