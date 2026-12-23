/-
The radial map onto a ball.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The radial map onto a ball

The radial map of an inner product space onto a ball about the origin, as a formula, and its
differential at the origin.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

/-! ### The radial map of an inner product space onto a ball -/

section Radial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Mathlib's radial map of a normed space onto the ball of radius `ρ` about the origin is
`v ↦ (ρ / √(1 + ‖v‖²)) • v`. -/
theorem univBall_zero_apply {ρ : ℝ} (hρ : 0 < ρ) (v : V) :
    OpenPartialHomeomorph.univBall (0 : V) ρ v = (ρ * (√(1 + ‖v‖ ^ 2))⁻¹) • v := by
  have h : OpenPartialHomeomorph.univBall (0 : V) ρ v =
      ρ • ((√(1 + ‖v‖ ^ 2))⁻¹ • v) +ᵥ (0 : V) := by
    rw [OpenPartialHomeomorph.univBall, dif_pos hρ]
    rfl
  rw [h, vadd_eq_add, add_zero, smul_smul]

/-- The differential at the origin of the radial map of an inner product space onto the ball of
radius `ρ` about the origin is the homothety of ratio `ρ`. -/
theorem hasFDerivAt_univBall_zero {ρ : ℝ} (hρ : 0 < ρ) :
    HasFDerivAt (OpenPartialHomeomorph.univBall (0 : V) ρ) (ρ • ContinuousLinearMap.id ℝ V) 0 := by
  have hfun : (OpenPartialHomeomorph.univBall (0 : V) ρ : V → V) =
      fun v => (ρ * (√(1 + ‖v‖ ^ 2))⁻¹) • v := funext (univBall_zero_apply hρ)
  have hc : DifferentiableAt ℝ (fun v : V => ρ * (√(1 + ‖v‖ ^ 2))⁻¹) 0 := by
    have h1 : DifferentiableAt ℝ (fun v : V => 1 + ‖v‖ ^ 2) 0 :=
      (differentiableAt_const _).add (differentiableAt_id.norm_sq ℝ)
    exact (differentiableAt_const ρ).mul ((h1.sqrt (by simp)).inv (by simp))
  have h := hc.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : V))
  rw [hfun]
  refine h.congr_fderiv ?_
  ext v
  simp

end Radial

end Skein.Fibred
