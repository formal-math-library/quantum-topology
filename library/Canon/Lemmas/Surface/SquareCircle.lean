/-
The boundary of a square as a topological circle.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The square and the circle

Radial scaling of the plane carries the round circle to the boundary of the square `[-1, 1]²`,
which is the unit sphere of `ℝ × ℝ` in the product norm.

## Main results

* `Surface.SquareCircle.nonempty_homeomorph`: the boundary of the square is a topological circle.
-/

open Topology Function Set

namespace Surface.SquareCircle

/-- The factor `‖w‖ / ‖(re w, im w)‖` that turns the round circle into the square. -/
noncomputable def squareFun (w : ℂ) : ℂ := (‖w‖ / ‖Complex.equivRealProdCLM w‖) • w

/-- The factor `‖(re w, im w)‖ / ‖w‖` that turns the square into the round circle. -/
noncomputable def roundFun (w : ℂ) : ℂ := (‖Complex.equivRealProdCLM w‖ / ‖w‖) • w

/-- The two norms vanish together. -/
theorem norm_equiv_ne_zero {w : ℂ} (hw : w ≠ 0) : ‖Complex.equivRealProdCLM w‖ ≠ 0 :=
  norm_ne_zero_iff.2 fun h => hw (Complex.equivRealProdCLM.injective (h.trans (map_zero _).symm))

/-- Scaling the plane from the round norm to the square norm is a homeomorphism. -/
noncomputable def squareHomeomorph : ℂ ≃ₜ ℂ where
  toFun := squareFun
  invFun := roundFun
  left_inv w := by
    by_cases hw : w = 0
    · simp [squareFun, roundFun, hw]
    · have h1 := norm_equiv_ne_zero hw
      have h2 := norm_ne_zero_iff.2 hw
      simp only [squareFun, roundFun, map_smul, norm_smul, smul_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      field_simp
      simp
  right_inv w := by
    by_cases hw : w = 0
    · simp [squareFun, roundFun, hw]
    · have h1 := norm_equiv_ne_zero hw
      have h2 := norm_ne_zero_iff.2 hw
      simp only [squareFun, roundFun, map_smul, norm_smul, smul_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      field_simp
      simp
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w = 0
    · subst hw
      set L : (ℝ × ℝ) →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)
      have hb : ∀ x, ‖squareFun x‖ ≤ ‖L‖ * ‖x‖ := fun x => by
        by_cases hx : x = 0
        · simp [squareFun, hx]
        · have hL : ‖x‖ ≤ ‖L‖ * ‖Complex.equivRealProdCLM x‖ := by
            calc ‖x‖ = ‖L (Complex.equivRealProdCLM x)‖ :=
                  congrArg norm (Complex.equivRealProdCLM.symm_apply_apply x).symm
              _ ≤ _ := L.le_opNorm _
          rw [squareFun, norm_smul, norm_div, norm_norm, norm_norm]
          exact mul_le_mul_of_nonneg_right
            ((div_le_iff₀ ((norm_nonneg _).lt_of_ne (norm_equiv_ne_zero hx).symm)).2 hL)
            (norm_nonneg _)
      rw [ContinuousAt, show squareFun 0 = 0 by simp [squareFun]]
      exact squeeze_zero_norm hb (by
        simpa using ((continuous_norm.tendsto (0 : ℂ)).const_mul ‖L‖))
    · exact (((continuous_norm.continuousAt).div
        (continuous_norm.comp Complex.equivRealProdCLM.continuous).continuousAt
        (norm_equiv_ne_zero hw))).smul continuousAt_id
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w = 0
    · subst hw
      have hb : ∀ x, ‖roundFun x‖ ≤ ‖Complex.equivRealProdCLM x‖ := fun x => by
        by_cases hx : x = 0
        · simp [roundFun, hx]
        · rw [roundFun, norm_smul, norm_div, norm_norm, norm_norm,
            div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
      rw [ContinuousAt, show roundFun 0 = 0 by simp [roundFun]]
      refine squeeze_zero_norm hb ?_
      have h := (continuous_norm.comp Complex.equivRealProdCLM.continuous).tendsto (0 : ℂ)
      rwa [Function.comp_apply, map_zero, norm_zero] at h
    · exact ((((continuous_norm.comp Complex.equivRealProdCLM.continuous).continuousAt).div
        continuous_norm.continuousAt (norm_ne_zero_iff.2 hw))).smul continuousAt_id

/-- The standard piecewise-linear circle is a topological circle. -/
theorem nonempty_homeomorph : Nonempty (Circle ≃ₜ Metric.sphere (0 : ℝ × ℝ) 1) := by
  refine ⟨(squareHomeomorph.trans Complex.equivRealProdCLM.toHomeomorph).subtype fun w => ?_⟩
  change w ∈ Metric.sphere (0 : ℂ) 1 ↔
    Complex.equivRealProdCLM (squareFun w) ∈ Metric.sphere (0 : ℝ × ℝ) 1
  rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
  by_cases hw : w = 0
  · simp [squareFun, hw]
  · rw [squareFun, map_smul, norm_smul, norm_div, norm_norm, norm_norm,
      div_mul_cancel₀ _ (norm_equiv_ne_zero hw)]

end Surface.SquareCircle
