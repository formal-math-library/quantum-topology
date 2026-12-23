import Canon.Other.Proofs.Lemmas.Knot.Circle
import Canon.Other.Proofs.Lemmas.Knot.Tie.Conformal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The round circle under the conformal maps to the axis

The parameter of the circle that is carried to `c s` on the axis is `arctan (c s) / π`.
-/

noncomputable section

open scoped ContDiff
open Real

namespace Canon.Tie

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The distance of a parameter close to zero to the integers. -/
lemma norm_coe_of_abs_le {s : ℝ} (h : |s| ≤ 1 / 2) : ‖(s : UnitAddCircle)‖ = |s| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using h)

/-- The distance to the integers of a parameter above one half and at most one. -/
lemma norm_coe_of_half_le {z : ℝ} (h : 1 / 2 ≤ z) (h' : z ≤ 1) :
    ‖(z : UnitAddCircle)‖ = 1 - z := by
  have he : (z : UnitAddCircle) = ((z - 1 : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  rw [he, norm_coe_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]
  ring

/-- The first coordinate of the round circle through the distance to the integers. -/
lemma unknot_zero_eq_cos_norm (t : ℝ) :
    Knot.unknot.curve t 0 = cos (2 * π * ‖(t : UnitAddCircle)‖) := by
  have h : cos (2 * π * t) = cos (2 * π * (t - round t)) := by
    rw [mul_sub, mul_comm (2 * π) (round t : ℝ), cos_periodic.sub_int_mul_eq]
  rw [UnitAddCircle.norm_eq, Knot.unknot_curve, show 2 * π * |t - round t| =
    |2 * π * (t - round t)| by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)],
    cos_abs, ← h]
  simp

/-- The denominator of a special conformal map of parameter `±1` on the round circle. -/
lemma conformalDen_circle (σ t : ℝ) (hσ : σ * σ = 1) :
    conformalDen σ (Knot.unknot.curve t) = 2 + 2 * σ * cos (2 * π * t) := by
  rw [conformalDen, norm_sq_coords, Knot.unknot_curve]
  simp
  linear_combination hσ

/-- The map to the axis straightens the round circle to the tangent of half the angle. -/
lemma circleToAxis_unknot {t : ℝ} (h : cos (π * t) ≠ 0) :
    circleToAxis (Knot.unknot.curve t) = axis (tan (π * t)) := by
  rw [circleToAxis, conformalDen_circle 1 t (by norm_num), norm_sq_coords, Knot.unknot_curve]
  have h2 : cos (2 * π * t) = 2 * cos (π * t) ^ 2 - 1 := by
    rw [show 2 * π * t = 2 * (π * t) by ring, cos_two_mul]
  have h3 : sin (2 * π * t) = 2 * sin (π * t) * cos (π * t) := by
    rw [show 2 * π * t = 2 * (π * t) by ring, sin_two_mul]
  ext j
  fin_cases j <;> simp [axis]
  rw [h2, h3, tan_eq_sin_div_cos]
  ring_nf
  field_simp

/-- The second conformal map straightens the round circle about its parameter one half. -/
lemma quarterTurn_specialConformal_unknot {s : ℝ} (h : cos (π * s) ≠ 0) :
    quarterTurn (-1) (specialConformal (-1) (Knot.unknot.curve (1 / 2 + s))) + !₂[0, 1, 0] =
      axis (tan (π * s)) := by
  have hcos : cos (2 * π * (1 / 2 + s)) = -cos (2 * π * s) := by
    rw [show 2 * π * (1 / 2 + s) = 2 * π * s + π by ring, cos_add_pi]
  have hsin : sin (2 * π * (1 / 2 + s)) = -sin (2 * π * s) := by
    rw [show 2 * π * (1 / 2 + s) = 2 * π * s + π by ring, sin_add_pi]
  have h2 : cos (2 * π * s) = 2 * cos (π * s) ^ 2 - 1 := by
    rw [show 2 * π * s = 2 * (π * s) by ring, cos_two_mul]
  have h3 : sin (2 * π * s) = 2 * sin (π * s) * cos (π * s) := by
    rw [show 2 * π * s = 2 * (π * s) by ring, sin_two_mul]
  have hden : conformalDen (-1) (Knot.unknot.curve (1 / 2 + s)) = 4 * cos (π * s) ^ 2 := by
    rw [conformalDen_circle (-1) _ (by norm_num), hcos, h2]; ring
  have hnorm : ‖Knot.unknot.curve (1 / 2 + s)‖ ^ 2 = 1 := by
    rw [norm_sq_coords, Knot.unknot_curve]; simp
  rw [quarterTurn_apply, specialConformal, hden, hnorm, Knot.unknot_curve, hcos, hsin, h2, h3,
    tan_eq_sin_div_cos]
  ext j
  fin_cases j <;> simp [axis] <;> field_simp <;> ring

/-- A positive dilation of space is the end of an ambient isotopy. -/
lemma exists_dilation {c : ℝ} (hc : 0 < c) :
    ∃ χ : AmbientIsotopy, (∀ x, χ.toFun 1 x = c • x) ∧ ∀ x, χ.invFun 1 x = c⁻¹ • x := by
  obtain ⟨χ, hχ⟩ := AmbientIsotopy.exists_eq_of_det_pos (Φ := fun x : E => c • x)
    (Ψ := fun x => c⁻¹ • x) (contDiff_id.const_smul c) (contDiff_id.const_smul c⁻¹)
    (fun x => by simp [smul_smul, inv_mul_cancel₀ hc.ne'])
    (fun x => by simp [smul_smul, mul_inv_cancel₀ hc.ne']) (by
      have hd : HasFDerivAt (fun x : E => c • x) (c • ContinuousLinearMap.id ℝ E) 0 :=
        (hasFDerivAt_id 0).const_smul c
      rw [hd.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.det_smul]
      simpa using pow_pos hc 3)
  refine ⟨χ, hχ, fun x => χ.injective_at 1 ?_⟩
  rw [χ.right_inv, hχ, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- The parameter of the circle that the map to the axis sends to `c s`. -/
def windowAngle (c s : ℝ) : ℝ := arctan (c * s) / π

variable (c s : ℝ)

/-- The window angle is less than one half in absolute value. -/
lemma abs_windowAngle_lt : |windowAngle c s| < 1 / 2 := by
  rw [windowAngle, abs_div, abs_of_pos pi_pos, div_lt_iff₀ pi_pos, abs_lt]
  exact ⟨by linarith [neg_pi_div_two_lt_arctan (c * s)],
    by linarith [arctan_lt_pi_div_two (c * s)]⟩

/-- The angle at the window angle has non-zero cosine. -/
lemma cos_windowAngle_ne_zero : cos (π * windowAngle c s) ≠ 0 := by
  rw [windowAngle, mul_div_cancel₀ _ pi_ne_zero]; exact (cos_arctan_pos _).ne'

/-- The tangent at the window angle. -/
lemma tan_windowAngle : tan (π * windowAngle c s) = c * s := by
  rw [windowAngle, mul_div_cancel₀ _ pi_ne_zero, tan_arctan]

/-- The distance of the window angle to the integers. -/
lemma norm_coe_windowAngle :
    ‖(windowAngle c s : UnitAddCircle)‖ = arctan |c * s| / π := by
  rw [norm_coe_of_abs_le (abs_windowAngle_lt c s).le, windowAngle, abs_div, abs_of_pos pi_pos]
  rcases le_total 0 (c * s) with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.2 h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (arctan_le_zero.2 h), arctan_neg]

/-- A bound on `c s` bounds the window angle. -/
lemma norm_coe_windowAngle_le {T : ℝ} (h : |c * s| ≤ T) :
    ‖(windowAngle c s : UnitAddCircle)‖ ≤ arctan T / π := by
  rw [norm_coe_windowAngle]
  exact div_le_div_of_nonneg_right (arctan_le_arctan_iff.2 h) pi_pos.le

/-- The quarter is reached exactly at absolute value one. -/
lemma quarter_le_norm_coe_windowAngle :
    1 / 4 ≤ ‖(windowAngle c s : UnitAddCircle)‖ ↔ 1 ≤ |c * s| := by
  rw [norm_coe_windowAngle, le_div_iff₀ pi_pos,
    show 1 / 4 * π = arctan 1 by rw [arctan_one]; ring]
  exact arctan_le_arctan_iff

/-- The window angle is smooth. -/
lemma contDiff_windowAngle : ContDiff ℝ ∞ (windowAngle c) :=
  (contDiff_const.mul contDiff_id).arctan.div_const π

/-- The window angle increases for positive `c`. -/
lemma hasDerivAt_windowAngle :
    HasDerivAt (windowAngle c) (1 / (1 + (c * s) ^ 2) * (c * 1) / π) s :=
  (((hasDerivAt_id' s).const_mul c).arctan).div_const π

end Canon.Tie
