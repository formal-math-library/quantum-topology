/-
The two forms of the condition that an automorphism implements a diffeomorphism.
-/
import Canon.Bridge.Proofs.WRT.SO3Implementers.Implementer
import Canon.Published3.QuantumRep.Implementer

/-!
# Implementers and intertwiners

An automorphism `T` of the space of a Heegaard splitting conjugates the operator `a` to `b` exactly
when `T ∘ a = b ∘ T`. So the two ways of saying that `T` implements a diffeomorphism agree.

## Main results

* `Published3.Links.Implementer.intertwines_iff_implements`: the two conditions agree.
-/

open scoped Manifold ContDiff

namespace Published3.Links.Implementer

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}

/-- `T` intertwines the operators of the links and of their images under `f × id` exactly when it
implements `f`. -/
theorem intertwines_iff_implements (s : WRT.HeegaardSplitting o g) (A : ℂˣ)
    (f : Surface.diffeoGroup o (∅ : Set S))
    (T : WRT.BHMVSpace s ℂ A ≃ₗ[ℂ] WRT.BHMVSpace s ℂ A) :
    WRT.HeegaardSplitting.Intertwines s A f T ↔ QuantumRep.Implements s A f T := by
  refine forall₃_congr fun L L' _ => ?_
  rw [LinearEquiv.conj_apply, LinearEquiv.comp_toLinearMap_symm_eq]

end Published3.Links.Implementer
