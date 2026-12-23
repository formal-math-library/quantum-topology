import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# Irreducibility under homeomorphisms

## Main results

* `Canon.IsIrreducible.of_homeomorph`
-/

noncomputable section

namespace Canon

/-- Irreducibility passes along a homeomorphism. -/
theorem IsIrreducible.of_homeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (h : IsIrreducible M) (e : M ≃ₜ N) : IsIrreducible N := by
  refine ⟨h.1.of_homeomorph e, fun S hS hc => ?_⟩
  obtain ⟨g⟩ := hS
  have := (h.2 (e.symm '' S) ⟨(e.symm.image S).symm.trans g⟩ (hc.image e.symm)).image e
  rwa [e.image_symm, e.image_preimage] at this

end Canon

end
