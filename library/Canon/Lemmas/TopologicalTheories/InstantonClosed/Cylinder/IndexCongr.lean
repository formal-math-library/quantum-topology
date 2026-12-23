/-
The index of the equation on bounded paths under isometries.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EquationOperator

/-!
# The index read through an isometry

An isometry of the spaces of values that carries the vectors tested against, the operator and the
terms of one equation to those of another carries bounded solutions and right hand sides to those
of the other.  So the two equations have the same index.

## Main results

* `FarTopology.InstantonClosed.Cylinder.index_congr`: the index.
-/

open Set Module
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
  [Module ℝ V'] {i A : V →ₗ[ℝ] H} {i' A' : V' →ₗ[ℝ] H'} {B : ℝ → H →L[ℝ] H}
  {B' : ℝ → H' →L[ℝ] H'}

/-- **The index read through an isometry.** -/
theorem index_congr (U : H ≃ₗᵢ[ℝ] H') (J : V' → V) (hJ : Function.Surjective J)
    (hi : ∀ φ, i' φ = U (i (J φ))) (hA : ∀ φ, A' φ = U (A (J φ)))
    (hB : ∀ t x, B' t (U x) = U (B t x)) : index i' A' B' = index i A B := by
  have hiff : ∀ f v : ℝ → H, IsWeak i' A' B' (fun t => U (f t)) (fun t => U (v t)) ↔
      IsWeak i A B f v := by
    intro f v
    constructor
    · intro h φ t
      obtain ⟨ψ, rfl⟩ := hJ φ
      simpa [hi, hA, hB, U.inner_map_map] using h ψ t
    · intro h φ t
      simpa [hi, hA, hB, U.inner_map_map] using h (J φ) t
  let u : (ℝ →ᵇ H) ≃ₗ[ℝ] (ℝ →ᵇ H') := LinearEquiv.ofLinearMap
    ((U.toContinuousLinearEquiv : H →L[ℝ] H').compLeftContinuousBounded ℝ).toLinearMap
    ((U.symm.toContinuousLinearEquiv : H' →L[ℝ] H).compLeftContinuousBounded ℝ).toLinearMap
    (LinearMap.ext fun g => BoundedContinuousFunction.ext fun t => U.apply_symm_apply (g t))
    (LinearMap.ext fun g => BoundedContinuousFunction.ext fun t => U.symm_apply_apply (g t))
  have hsol : (solutions i A B).map (u : (ℝ →ᵇ H) →ₗ[ℝ] ℝ →ᵇ H') = solutions i' A' B' := by
    ext w
    obtain ⟨v, rfl⟩ := u.surjective w
    rw [Submodule.mem_map_equiv, u.symm_apply_apply]
    show IsWeak i A B _ v ↔ IsWeak i' A' B' _ (u v)
    rw [← hiff]
    simp only [Pi.zero_apply, map_zero]
    rfl
  have hrhs : (rightHandSides i A B).map (u : (ℝ →ᵇ H) →ₗ[ℝ] ℝ →ᵇ H') =
      rightHandSides i' A' B' := by
    ext w
    obtain ⟨f, rfl⟩ := u.surjective w
    rw [Submodule.mem_map_equiv, u.symm_apply_apply]
    refine ⟨fun ⟨v, hv⟩ => ⟨u v, (hiff f v).2 hv⟩, fun ⟨v', hv⟩ => ?_⟩
    obtain ⟨v, rfl⟩ := u.surjective v'
    exact ⟨v, (hiff f v).1 hv⟩
  rw [index, index, ← hsol, LinearEquiv.finrank_map_eq,
    (Submodule.Quotient.equiv _ _ u hrhs).finrank_eq]

end FarTopology.InstantonClosed.Cylinder
