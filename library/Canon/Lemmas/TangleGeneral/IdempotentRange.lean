import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The orthogonal projection onto the range of an idempotent

For an idempotent `F` of a finite-dimensional real inner product space the sum of `F` and its
adjoint, less the identity, is invertible, and `F` after its inverse is the orthogonal projection
onto the range of `F`.  So this projection depends smoothly on the idempotent.

## Main definitions

* `TangleGeneral.rangeStarProjection F`: `F (F + F* - 1)⁻¹`.

## Main results

* `TangleGeneral.isStarProjection_rangeStarProjection`: it is an orthogonal projection.
* `TangleGeneral.rangeStarProjection_mul_self`, `mul_rangeStarProjection`: onto the range.
* `TangleGeneral.contDiffAt_rangeStarProjection`: it is smooth.
-/

open ContinuousLinearMap
open scoped InnerProductSpace ContDiff

noncomputable section

namespace TangleGeneral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : V →L[ℝ] V)

/-- The orthogonal projection onto the range of an idempotent. -/
def rangeStarProjection : V →L[ℝ] V :=
  F * Ring.inverse (F + adjoint F - 1)

variable {F} (hF : IsIdempotentElem F)
include hF

/-- The sum with the adjoint, less the identity, is invertible. -/
theorem isUnit_add_adjoint_sub_one : IsUnit (F + adjoint F - 1) := by
  have hinj : Function.Injective ⇑(F + adjoint F - 1) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    have h : F u + adjoint F u = u := sub_eq_zero.1 (by simpa using hu)
    have hFF : F (F u) = F u := DFunLike.congr_fun hF.eq u
    have h₀ : adjoint F u = 0 := by
      refine inner_self_eq_zero.1 (?_ : ⟪adjoint F u, adjoint F u⟫_ℝ = 0)
      rw [adjoint_inner_left]
      have e := congrArg F h
      rw [map_add, hFF, add_eq_left] at e
      rw [e, inner_zero_right]
    rw [h₀, add_zero] at h
    refine inner_self_eq_zero.1 (?_ : ⟪u, u⟫_ℝ = 0)
    conv_lhs => arg 2; rw [← h]
    rw [← adjoint_inner_right, h₀, inner_zero_right]
  exact isUnit_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (F + adjoint F - 1).toLinearMap)).1 hinj⟩

/-- The inverse carries the adjoint to the idempotent. -/
theorem inverse_mul_adjoint :
    Ring.inverse (F + adjoint F - 1) * adjoint F = F * Ring.inverse (F + adjoint F - 1) := by
  have hT := isUnit_add_adjoint_sub_one hF
  have hs : adjoint F * adjoint F = adjoint F := hF.star.eq
  have e : adjoint F * (F + adjoint F - 1) = (F + adjoint F - 1) * F := by
    rw [mul_sub, mul_add, hs, mul_one, sub_mul, add_mul, hF.eq, one_mul]
    abel
  calc Ring.inverse (F + adjoint F - 1) * adjoint F
      = Ring.inverse (F + adjoint F - 1) * (adjoint F * (F + adjoint F - 1)) *
          Ring.inverse (F + adjoint F - 1) := by
        rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hT, mul_one]
    _ = F * Ring.inverse (F + adjoint F - 1) := by
        rw [e, ← mul_assoc, Ring.inverse_mul_cancel _ hT, one_mul]

/-- It fixes the range. -/
theorem rangeStarProjection_mul_self : rangeStarProjection F * F = F := by
  have h : adjoint F * F = (F + adjoint F - 1) * F := by
    rw [sub_mul, add_mul, hF.eq, one_mul, add_sub_cancel_left]
  rw [rangeStarProjection, ← inverse_mul_adjoint hF, mul_assoc, h, ← mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_add_adjoint_sub_one hF), one_mul]

/-- Its values lie in the range. -/
theorem mul_rangeStarProjection : F * rangeStarProjection F = rangeStarProjection F := by
  rw [rangeStarProjection, ← mul_assoc, hF.eq]

/-- **It is an orthogonal projection.** -/
theorem isStarProjection_rangeStarProjection : IsStarProjection (rangeStarProjection F) := by
  have hT := isUnit_add_adjoint_sub_one hF
  refine ⟨?_, ?_⟩
  · show rangeStarProjection F * rangeStarProjection F = _
    conv_lhs => arg 2; rw [rangeStarProjection]
    rw [← mul_assoc, rangeStarProjection_mul_self hF]
    rfl
  · have hs : IsSelfAdjoint (F + adjoint F - 1) :=
      (IsSelfAdjoint.add_star_self F).sub (IsSelfAdjoint.one _)
    show star (rangeStarProjection F) = _
    rw [rangeStarProjection, star_mul, hs.ringInverse.star_eq, star_eq_adjoint,
      inverse_mul_adjoint hF]

/-- It is the orthogonal projection onto the range of the idempotent. -/
theorem rangeStarProjection_eq_starProjection :
    rangeStarProjection F = (LinearMap.range F.toLinearMap).starProjection := by
  rw [IsStarProjection.ext_iff (isStarProjection_rangeStarProjection hF)
    isStarProjection_starProjection, Submodule.range_starProjection]
  refine le_antisymm ?_ ?_ <;> rintro _ ⟨u, rfl⟩
  · exact ⟨rangeStarProjection F u, DFunLike.congr_fun (mul_rangeStarProjection hF) u⟩
  · exact ⟨F u, DFunLike.congr_fun (rangeStarProjection_mul_self hF) u⟩

/-- **It depends smoothly on the idempotent.** -/
theorem contDiffAt_rangeStarProjection :
    ContDiffAt ℝ ∞ (rangeStarProjection (V := V)) F := by
  obtain ⟨u, hu⟩ := isUnit_add_adjoint_sub_one hF
  have hA : ContDiffAt ℝ ∞ (fun G : V →L[ℝ] V ↦ G + adjoint G - 1) F :=
    (contDiffAt_id.add ((adjoint (𝕜 := ℝ) (E := V) (F := V)).contDiff.contDiffAt)).sub
      contDiffAt_const
  exact contDiffAt_id.mul
    (ContDiffAt.comp (g := Ring.inverse) F (hu ▸ contDiffAt_ringInverse ℝ u) hA)

end TangleGeneral

end
