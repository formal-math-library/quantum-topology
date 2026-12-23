import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken

/-!
# Transport of Haken manifolds

Being sufficiently large and being Haken are kept by homeomorphisms.

## Main results

* `Canon.IsSufficientlyLarge.of_homeomorph`
* `Canon.IsHaken.of_homeomorph`
-/

noncomputable section

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Being sufficiently large is kept by homeomorphisms. -/
theorem IsSufficientlyLarge.of_homeomorph (h : IsSufficientlyLarge M) (e : M ≃ₜ N) :
    IsSufficientlyLarge N := by
  obtain ⟨hM, S, hne, hS, ht, hi, hb⟩ := h
  exact ⟨hM.of_homeomorph e, e '' S, hne.image e, hS.image e.continuous, ht.image e, hi.image e,
    hb.image e⟩

/-- A manifold homeomorphic to a Haken manifold is Haken. -/
theorem IsHaken.of_homeomorph (h : IsHaken M) (e : M ≃ₜ N) : IsHaken N :=
  have := h.compactSpace
  have := h.connectedSpace
  ⟨e.compactSpace, e.surjective.connectedSpace e.continuous, h.isOrientable.of_homeomorph e,
    h.isIrreducible.of_homeomorph e, h.isSufficientlyLarge.of_homeomorph e⟩

end Canon

end
