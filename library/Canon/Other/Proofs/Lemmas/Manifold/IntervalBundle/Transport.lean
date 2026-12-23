import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Manifold.ThreeManifold.IBundle

/-!
# Transport of interval bundles

A space homeomorphic to an interval bundle over a surface is one.

## Main results

* `Canon.IsIntervalBundleOverSurface.of_homeomorph`
-/

noncomputable section

universe u

open scoped unitInterval

namespace Canon

/-- A space homeomorphic to an interval bundle over a surface is one. -/
theorem IsIntervalBundleOverSurface.of_homeomorph {M : Type u} {N : Type} [TopologicalSpace M]
    [TopologicalSpace N] (φ : M ≃ₜ N) (h : IsIntervalBundleOverSurface N) :
    IsIntervalBundleOverSurface M := by
  obtain ⟨B, _, hB, p, hp⟩ := h
  refine ⟨ULift.{u} B, _, hB.of_homeomorph Homeomorph.ulift.symm, fun x => ⟨p (φ x)⟩, fun b => ?_⟩
  obtain ⟨e, he⟩ := hp b.down
  exact ⟨
    { toOpenPartialHomeomorph := (φ.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph).trans
        (Homeomorph.ulift.symm.prodCongr (Homeomorph.refl I)).toOpenPartialHomeomorph
      baseSet := ULift.down ⁻¹' e.baseSet
      open_baseSet := e.open_baseSet.preimage continuous_uliftDown
      source_eq := by ext; simp [e.source_eq]
      target_eq := by ext ⟨⟨b⟩, t⟩; simp [e.target_eq, Homeomorph.ulift]
      proj_toFun := fun x hx => by
        have hx' : φ x ∈ e.source := by simpa using hx
        exact congrArg ULift.up (e.proj_toFun (φ x) hx') }, he⟩

end Canon

end
