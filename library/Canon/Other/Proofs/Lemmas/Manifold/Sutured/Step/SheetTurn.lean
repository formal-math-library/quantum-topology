import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ShiftProfile
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The turn of a point of the unit circle

Off one, a point of the circle is `exp (2πi q)` with `q` between zero and one, smooth in the point.
The sum of this turn and the cut angle passes a full turn exactly where the suture function of the
rounded cut changes its sign.

## Main definitions

* `Canon.Sutured.sheetSlope`
* `Canon.Sutured.sheetTurn`

## Main results

* `Canon.Sutured.exp_sheetTurn`
* `Canon.Sutured.normSq_mul_sub_mul_eq`
-/

noncomputable section

open Real Set
open scoped Real ContDiff

namespace Canon.Sutured

/-- The slope of the line from one to a point of the plane, turned by a right angle. -/
def sheetSlope (z : ℂ) : ℝ := z.im / (1 - z.re)

/-- The turn between zero and one of a point of the circle other than one. -/
def sheetTurn (z : ℂ) : ℝ := 1 / 2 - arctan (sheetSlope z) / π

theorem re_lt_one {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : z.re < 1 := by
  refine lt_of_le_of_ne (hz ▸ Complex.re_le_norm z) fun h => h1 ?_
  have hs := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, hz, h] at hs
  exact Complex.ext h (by simp; nlinarith [sq_nonneg z.im])

theorem sheetTurn_mem_Ioo (z : ℂ) : sheetTurn z ∈ Ioo (0 : ℝ) 1 := by
  have h := cutAngle_mem_Ioo (-(sheetSlope z) / 2) 1
  have he : cutAngle (-(sheetSlope z) / 2) 1 = sheetTurn z := by
    rw [cutAngle, sheetTurn, div_one, mul_div_cancel₀ _ two_ne_zero, arctan_neg, neg_div]
    ring
  rwa [he] at h

theorem contDiffAt_sheetSlope {z : ℂ} (hz : z.re ≠ 1) : ContDiffAt ℝ ∞ sheetSlope z :=
  (Complex.imCLM.contDiff.contDiffAt).div
    (contDiffAt_const.sub Complex.reCLM.contDiff.contDiffAt) (sub_ne_zero.2 (Ne.symm hz))

theorem contDiffAt_sheetTurn {z : ℂ} (hz : z.re ≠ 1) : ContDiffAt ℝ ∞ sheetTurn z :=
  contDiffAt_const.sub ((contDiff_arctan.contDiffAt.comp z (contDiffAt_sheetSlope hz)).div_const π)

theorem exp_sheetTurn {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    (Circle.exp (2 * π * sheetTurn z) : ℂ) = z := by
  have hc := re_lt_one hz h1
  set Y := sheetSlope z
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hs := Complex.normSq_apply z
    rw [Complex.normSq_eq_norm_sq, hz] at hs
    linarith
  have hy : 1 + Y ^ 2 = 2 / (1 - z.re) := by
    have : (1 : ℝ) - z.re ≠ 0 := by linarith
    simp only [Y, sheetSlope]
    field_simp
    linear_combination hsq
  have harg : 2 * π * sheetTurn z = π - 2 * arctan Y := by
    rw [sheetTurn]
    field_simp
    ring
  have hcos : Real.cos (arctan Y) ^ 2 = (1 - z.re) / 2 := by
    rw [cos_sq_arctan, hy, one_div_div]
  have hne : (1 : ℝ) - z.re ≠ 0 := by linarith
  rw [Circle.coe_exp]
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, harg, Real.cos_pi_sub, Real.cos_two_mul, hcos]
    ring
  · rw [Complex.exp_ofReal_mul_I_im, harg, Real.sin_pi_sub, Real.sin_two_mul, sin_arctan,
      cos_arctan]
    have hs : 0 < √(1 + Y ^ 2) := sqrt_pos.2 (by positivity)
    field_simp
    rw [Real.sq_sqrt (by positivity), hy]
    simp only [Y, sheetSlope]
    field_simp
    try ring

/-- The suture function of the rounded cut is the positive multiple `(1 - re) h` of the difference
of the two slopes. -/
theorem normSq_mul_sub_mul_eq {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (σ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Complex.normSq (z - 1) * σ - h * z.im = (1 - z.re) * h * (2 * σ / h - sheetSlope z) := by
  have hc : (1 : ℝ) - z.re ≠ 0 := by linarith [re_lt_one hz h1]
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    have hs := Complex.normSq_apply z
    rw [Complex.normSq_eq_norm_sq, hz] at hs
    linarith
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, sheetSlope]
  field_simp
  linear_combination σ * hsq

/-- Turn and cut angle, less a full turn, in terms of the slopes. -/
theorem sheetTurn_add_cutAngle_sub_one (z : ℂ) (σ h : ℝ) :
    π * (sheetTurn z + cutAngle σ h - 1) = arctan (2 * σ / h) - arctan (sheetSlope z) := by
  rw [sheetTurn, cutAngle]
  field_simp
  ring

end Canon.Sutured

end
