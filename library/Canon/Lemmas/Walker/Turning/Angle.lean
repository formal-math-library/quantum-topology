/-
The angle at a corner as a sum of arguments.
-/
import Canon.Lemmas.Walker.Turning.Corner
import Canon.Lemmas.Walker.Turning.Shift

/-!
# The angle at a corner as a sum of arguments

The angle from the determinant of a unitary matrix `U` to that of the involution with the same fixed
vectors is, up to a factor, the sum of the arguments of the eigenvalues of `1 - U`.

## Main result

* `ComparisonTheorems.Walker.cornerAngle_eq`
-/

open Matrix
open scoped unitInterval ComplexOrder Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A shift does not change the fixed vectors. -/
theorem IsFixedProjection.shiftBack {U : unitaryGroup n ℂ} {P : Matrix n n ℂ}
    (h : IsFixedProjection U.1 P) (k : selfAdjoint (Matrix n n ℂ)) :
    IsFixedProjection (shiftBack k U).1 P := by
  obtain ⟨hP, hPP, hUP, hu⟩ := h
  have hS := isUnit_shiftFactor k.2 U
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hS
  have h0 : (1 - U.1) * P = 0 := by rw [sub_mul, one_mul, hUP, sub_self]
  have h0' : P * (1 - U.1) = 0 := by
    rw [mul_sub, mul_one, mul_eq_of_isHermitian hP hUP, sub_self]
  have h1 : shiftFactor k.1 U.1 * P = P := by
    rw [shiftFactor, sub_mul, one_mul, Matrix.mul_assoc, h0, Matrix.mul_zero, sub_zero]
  have h2 : (shiftFactor k.1 U.1)⁻¹ * P = P := by
    conv_lhs => rw [← h1]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hd]
  have h3 : (ComparisonTheorems.Walker.shiftBack k U).1 =
      (shiftFactor k.1 U.1 - (1 - U.1)) * (shiftFactor k.1 U.1)⁻¹ := rfl
  refine ⟨hP, hPP, ?_, ?_⟩
  · rw [h3, Matrix.mul_assoc, h2, sub_mul, h1, h0, sub_zero]
  · have h4 : IsUnit (1 + P * (Complex.I • k.1) * (1 - P)) := by
      refine IsNilpotent.isUnit_one_add ⟨2, ?_⟩
      have : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
      rw [pow_two, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P), ← Matrix.mul_assoc (1 - P), this]
      simp
    have h5 : (ComparisonTheorems.Walker.shiftBack k U).1 - 1 + P =
        (1 + P * (Complex.I • k.1) * (1 - P)) * (U.1 - 1 + P) * (shiftFactor k.1 U.1)⁻¹ := by
      refine hS.mul_left_inj.1 ?_
      have h6 : P * shiftFactor k.1 U.1 = P - P * (Complex.I • k.1) * (1 - U.1) := by
        rw [shiftFactor, mul_sub, mul_one, Matrix.mul_assoc]
      have h7 : (1 - P) * (U.1 - 1 + P) = U.1 - 1 := by
        rw [mul_add, sub_mul 1 P P, one_mul, hPP, sub_self, add_zero, sub_mul, one_mul, ← neg_sub 1,
          mul_neg, h0', neg_zero, sub_zero]
      rw [h3, add_mul, sub_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hd,
        Matrix.nonsing_inv_mul_cancel_right _ _ hd, one_mul, h6, add_mul, one_mul,
        Matrix.mul_assoc (P * _), h7, ← neg_sub 1 U.1, mul_neg]
      abel
    rw [h5]
    exact (h4.mul hu).mul (Matrix.isUnit_nonsing_inv_iff.2 hS)

/-- The phase of `1 - U` is defined by the projection to the fixed vectors. -/
theorem IsFixedProjection.isContinued {U : unitaryGroup n ℂ} {P : Matrix n n ℂ}
    (h : IsFixedProjection U.1 P) : IsContinued (1 - U.1) P := by
  obtain ⟨-, hPP, hUP, hu⟩ := h
  refine ⟨by rw [sub_mul, one_mul, hUP, sub_self], hPP, fun r hr h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨v, hv, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h2 : v = (r : ℂ) • U.1 *ᵥ v := by
      rw [add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec] at h1
      rw [← sub_eq_zero, ← h1]
      module
    have h3 : normSqVec v = r ^ 2 * normSqVec v := by
      conv_lhs => rw [h2]
      rw [← normSqVec_mulVec_of_mem U.2 v]
      simp [normSqVec, mul_pow, Finset.mul_sum]
    refine hv (eq_zero_of_normSqVec_le (le_of_eq ?_))
    have h4 : (1 - r ^ 2) * normSqVec v = 0 := by linear_combination h3
    refine (mul_eq_zero.1 h4).resolve_left (ne_of_gt ?_)
    nlinarith [hr.1, hr.2]
  · have h1 : 1 - U.1 + P = (U.1 - 1 + P) * (2 • P - 1) := by
      simp only [add_mul, sub_mul, mul_sub, mul_smul_comm, hUP, hPP, one_mul, mul_one]
      module
    have h2 : (2 • P - 1) * (2 • P - 1) = 1 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hPP]
      module
    have h3 : (2 • P - 1).det * (2 • P - 1).det = 1 := by rw [← det_mul, h2, det_one]
    rw [h1, det_mul] at h0
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
      (left_ne_zero_of_mul_eq_one h3) h0

/-- The determinant of a unitary matrix, in terms of the phase. -/
theorem exp_two_mul_phase {U E : unitaryGroup n ℂ} {P : Matrix n n ℂ}
    (h : IsFixedProjection U.1 P) (hE : E.1 = 2 • P - 1) :
    Circle.exp (2 * phase (1 - U.1)) * unitaryDet E = unitaryDet U := by
  have hc := h.isContinued
  have h1 := hc.unitDirection_det
  have h0 := hc.det_add_ne_zero
  have hu (V : unitaryGroup n ℂ) : V.1.det ≠ 0 ∧ unitDirection V.1.det = unitaryDet V := by
    have h2 : V.1.det ≠ 0 := Circle.coe_ne_zero (unitaryDet V)
    exact ⟨h2, (unitDirection_eq_iff h2 _).2 ⟨1, one_pos, by simp [unitaryDet]⟩⟩
  have h2 : U.1.det * (starRingEnd ℂ) (1 - U.1 + P).det = (1 - U.1 + P).det * E.1.det := by
    have hU : U.1 * (U.1)ᴴ = 1 := (mem_unitaryGroup_iff).1 U.2
    rw [← RCLike.star_def, ← det_conjTranspose, ← det_mul, ← det_mul, hE]
    congr 1
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_one, h.1.eq, mul_add, mul_sub,
      mul_one, hU, h.2.2.1, add_mul, sub_mul, mul_smul_comm, one_mul, h.2.1]
    module
  have h3 := congrArg unitDirection h2
  rw [unitDirection_mul (hu U).1 (by simpa using h0), unitDirection_conj h0,
    unitDirection_mul h0 (hu E).1, (hu U).2, (hu E).2, h1] at h3
  rw [two_mul, Circle.exp_add, mul_assoc, ← h3, mul_comm (unitaryDet U), mul_inv_cancel_left]

/-- The angle at a corner and the phase of `1 - U` agree up to an integer. -/
theorem exp_cornerAngle_add {U : unitaryGroup n ℂ} {P : Matrix n n ℂ}
    (h : IsFixedProjection U.1 P) :
    Circle.exp (2 * π * (cornerAngle U P + phase (1 - U.1) / π)) = 1 := by
  have e : 2 * π * (cornerAngle U P + phase (1 - U.1) / π) =
      2 * π * cornerAngle U P + 2 * phase (1 - U.1) := by
    have := Real.pi_ne_zero
    field_simp
  have e1 := exp_two_mul_phase h (shiftBack_fixedShift h)
  rw [← exp_shiftAngle_mul, ← mul_assoc] at e1
  rw [e, Circle.exp_add, mul_comm]
  exact mul_right_cancel (e1.trans (one_mul _).symm)

/-- At an involution the angle is zero. -/
theorem cornerAngle_eq_zero {E : unitaryGroup n ℂ} {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (hE : E.1 = 2 • P - 1) : cornerAngle E P = 0 := by
  have h1 : (E.1 - 1 + P).IsHermitian := by
    rw [hE, Matrix.IsHermitian, conjTranspose_add, conjTranspose_sub, conjTranspose_sub,
      conjTranspose_smul, conjTranspose_one, hP.eq, star_trivial]
  have h2 : fixedShift E.1 P = 0 := by
    refine Subtype.ext ?_
    change (Complex.I / 2) • ((E.1 - 1 + P)⁻¹ - ((E.1 - 1 + P)⁻¹)ᴴ) = 0
    rw [conjTranspose_nonsing_inv, h1.eq, sub_self, smul_zero]
  rw [cornerAngle, h2, shiftAngle_zero]

/-- **The angle at a corner** is the sum of the arguments of the eigenvalues of `1 - U`, up to a
factor. -/
theorem cornerAngle_eq {U : unitaryGroup n ℂ} {P : Matrix n n ℂ} (h : IsFixedProjection U.1 P) :
    cornerAngle U P = -phase (1 - U.1) / π := by
  let k : I → selfAdjoint (Matrix n n ℂ) := fun r => (r : ℝ) • fixedShift U.1 P
  have hk : Continuous k := by
    refine continuous_induced_rng.2 ?_
    change Continuous fun r : I => (r : ℝ) • (fixedShift U.1 P).1
    fun_prop
  have hk0 : k 0 = 0 := zero_smul ℝ _
  have hk1 : k 1 = fixedShift U.1 P := one_smul ℝ _
  clear_value k
  obtain ⟨V, hV, hV0, hV1, hVP⟩ : ∃ V : I → unitaryGroup n ℂ, Continuous V ∧ V 0 = U ∧
      (V 1).1 = 2 • P - 1 ∧ ∀ r, IsFixedProjection (V r).1 P :=
    ⟨fun r => shiftBack (k r) U, continuous_shiftBack.comp₂ hk continuous_const, by simp [hk0],
      by simp only [hk1, shiftBack_fixedShift h], fun r => h.shiftBack _⟩
  have hc : Continuous fun r => cornerAngle (V r) P + phase (1 - (V r).1) / π :=
    (continuous_cornerAngle hV continuous_const hVP).add
      ((continuous_phase (P := fun _ => P) (by fun_prop) continuous_const
        fun r => (hVP r).isContinued).div_const π)
  have h1 := (isLocallyConstant_of_exp_sq_eq_one hc fun r => by
    rw [exp_cornerAngle_add (hVP r), one_pow]).apply_eq_of_preconnectedSpace 0 1
  have h2 : phase (1 - (V 1).1) = 0 := by
    have h3 : 1 - (V 1).1 = (2 : ℝ) • ((1 - P) * (1 - P)ᴴ) := by
      rw [hV1, conjTranspose_sub, conjTranspose_one, h.1.eq, mul_sub, sub_mul, sub_mul, h.2.1]
      simp only [one_mul, mul_one]
      module
    rw [h3]
    exact phase_eq_zero ((posSemidef_self_mul_conjTranspose _).smul (by norm_num))
  rw [cornerAngle_eq_zero h.1 hV1, h2, hV0, zero_div, add_zero] at h1
  rw [neg_div]
  exact eq_neg_of_add_eq_zero_left h1

end ComparisonTheorems.Walker

end
