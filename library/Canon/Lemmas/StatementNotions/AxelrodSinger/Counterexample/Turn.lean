/-
The rotations of the imaginary quaternions.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.QuaternionFrame

/-!
# The rotations of the imaginary quaternions

The rotation `a ↦ g a g⁻¹` of three-space is multiplicative in `g`, keeps lengths and has
determinant one.

* `StatementNotions.Berger.turnEquiv`: the rotation as a linear isometry.
* `StatementNotions.Berger.det_turn`: its determinant.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- An imaginary quaternion is determined by its coordinates. -/
theorem imag_injective : Function.Injective imag :=
  Function.LeftInverse.injective imagCoord_imag

/-- The coordinates of an imaginary quaternion have its length. -/
theorem norm_imag (a : EuclideanSpace ℝ (Fin 3)) : ‖imag a‖ = ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The rotation of the identity. -/
theorem turn_one (a : EuclideanSpace ℝ (Fin 3)) : turn 1 a = a :=
  imag_injective <| by simp [imag_turn]

/-- **The rotations multiply.** -/
theorem turn_mul (g h : S3) (a : EuclideanSpace ℝ (Fin 3)) :
    turn (g * h) a = turn g (turn h a) :=
  imag_injective <| by simp [imag_turn, mul_assoc]

/-- The rotations keep lengths. -/
theorem norm_turn (g : S3) (a : EuclideanSpace ℝ (Fin 3)) : ‖turn g a‖ = ‖a‖ := by
  rw [← norm_imag, imag_turn, norm_mul, norm_mul, norm_star, norm_imag,
    mem_sphere_zero_iff_norm.1 g.2, one_mul, mul_one]

/-- The rotation as a linear isometry. -/
def turnEquiv (g : S3) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv := LinearEquiv.ofLinearMap (turn g).toLinearMap (turn g⁻¹).toLinearMap
    (LinearMap.ext fun a => (turn_mul g g⁻¹ a).symm.trans (by rw [mul_inv_cancel, turn_one]; rfl))
    (LinearMap.ext fun a => (turn_mul g⁻¹ g a).symm.trans (by rw [inv_mul_cancel, turn_one]; rfl))
  norm_map' := norm_turn g

/-- The rotation as a linear isometry has the values of the rotation. -/
@[simp] theorem turnEquiv_apply (g : S3) (a : EuclideanSpace ℝ (Fin 3)) :
    turnEquiv g a = turn g a :=
  rfl

/-- **The rotations have determinant one.** -/
theorem det_turn (g : S3) : LinearMap.det (turn g).toLinearMap = 1 := by
  set q := (g : ℍ[ℝ]) with hq
  have h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self,
      mem_sphere_zero_iff_norm.1 g.2, one_mul]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply]
  simp [turn, imagCoord, ← hq]
  linear_combination ((q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 2 +
    (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) + 1) * h

end StatementNotions.Berger

end
