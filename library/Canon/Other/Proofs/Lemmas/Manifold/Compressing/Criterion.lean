import Canon.Other.Proofs.Lemmas.Manifold.Compressing.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Compressing

/-!
# Loop incompressibility is π₁-injectivity

For two-sided properly embedded surfaces without sphere, projective plane or boundary parallel
disc components, being incompressible in the loop sense is the same as being π₁-injective, where
handles can be straightened.

## Main results

* `Canon.isLoopIncompressible_iff_isPi1Injective_of_handleStraightens`
-/

noncomputable section

open Metric

namespace Canon

/-- Loop incompressibility of a two-sided surface without excluded components is π₁-injectivity,
where handles can be straightened: by the loop theorem in one direction, by discs in surfaces
bounded by null-homotopic simple closed curves in the other. -/
theorem isLoopIncompressible_iff_isPi1Injective_of_handleStraightens
    (H : ∀ k ≤ 3, Smoothing.HandleStraightens k) {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) {S : Set M} (hS : IsProperlyEmbeddedSurface S)
    (hS₂ : IsTwoSided S)
    (hsphere : ∀ x ∈ S,
      IsEmpty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hplane : ∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ RealProjectivePlane))
    (hdisc : ∀ x ∈ S,
      Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        ¬ IsBoundaryParallel (connectedComponentIn S x)) :
    IsLoopIncompressible S ↔ IsPi1Injective S := by
  refine ⟨fun h ↦ of_not_not fun hinj ↦ ?_, fun h ↦
    ⟨hS, fun f ↦ h.not_isCompressingDisc hS.isSurface f, hsphere, hplane, hdisc⟩⟩
  obtain ⟨f, hf⟩ := hS.exists_isCompressingDisc_of_not_isPi1Injective H hM hS₂ hinj
  exact h.not_isCompressingDisc f hf

end Canon
