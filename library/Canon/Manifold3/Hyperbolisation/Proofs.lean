/-
The proof of Thurston's hyperbolisation theorem for Haken 3-manifolds bounded by tori.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Reduction
import Canon.Manifold3.Hyperbolisation.Proofs.Toral

/-!
# Hyperbolisation of Haken manifolds with torus boundary

A manifold other than the two interval bundles has a hierarchy of least normal surfaces, the
patterns on the boundaries along it are realised by reflection groups from the balls upwards, and
the representation so found gives the structure of finite volume.

## Main results

* `Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved`
-/

open TopManifold Set
open scoped Manifold ContDiff

noncomputable section
namespace Manifold3

universe u

/-- **Hyperbolisation of Haken manifolds, the case of torus boundary (Thurston).**

Route: the induction along a hierarchy in reflection group form, with these departures. Hierarchy:
least normal surfaces (`Hyperbolisation.hasNormalSurfaces_towerInvariant`,
`Hyperbolisation.exists_hasCutTower_of_normalSurfaces`), each cut read as a tree of pieces
(`Pattern.cutStep`). Andreev's theorem on the balls:
`Pattern.nonempty_realisation_of_spherePattern`. Combination and Thurston's fixed point theorem:
`Pattern.gluingStep`. A manifold with a class of finitely generated kernel and fewer than three
boundary tori is reached from a finite cover with three tori by rigidity
(`exists_representation_of_fg_ker`, `exists_representation_of_finite_cover`). The structure of
finite volume from the representation: `carriesFiniteVolumeStructure_of_discreteFaithful`. -/
theorem homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (htori : HasToroidalBoundary M) (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) (x : M)
    (hperiph : ∀ H : Subgroup (FundamentalGroup M x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K) :
    Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
      (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
        Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ :=
  homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_of_forall
    (fun _ _ _ _ _ _ _ _ hor' hirr' htori' hne' hinj' y hperiph' hvb =>
      carriesFiniteVolumeStructure_of_not_isVirtuallyBoundary hor' hirr' htori' hne' hinj' y
        hperiph' hvb)
    M hor hirr htori hne hinj x hperiph

end Manifold3

end
