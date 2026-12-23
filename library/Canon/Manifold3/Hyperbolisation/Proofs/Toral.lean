/-
Hyperbolisation of the manifolds bounded by tori with no boundary group of finite index.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Htower
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CutStepProof
import Canon.Lemmas.Manifold3.Pattern.Step.GluingStep
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NormalSurfaces
import Canon.Manifold3.Hyperbolisation.Proofs.Assembly

/-!
# Hyperbolisation outside the exceptional case

The towers of cuts come from normal surfaces, and the cut step and the gluing step are proved.  So
a manifold as in the hyperbolisation theorem with no boundary group of finite index is hyperbolic
of finite volume.

## Main results

* `Manifold3.carriesFiniteVolumeStructure_of_not_isVirtuallyBoundary`
-/

open TopManifold
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)

noncomputable section

namespace Manifold3

/-- **Hyperbolisation outside the exceptional case.**  A manifold as in the hyperbolisation theorem
with no boundary group of finite index has an interior with a complete hyperbolic structure of
finite volume. -/
theorem carriesFiniteVolumeStructure_of_not_isVirtuallyBoundary
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (htori : HasToroidalBoundary M) (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) (x : M)
    (hperiph : ∀ H : Subgroup (FundamentalGroup M x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K)
    (hvb : ¬ IsVirtuallyBoundary M) :
    Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ :=
  carriesFiniteVolumeStructure_of_steps
    (fun _ _ _ _ _ _ _ _ hor' hirr' htori' hne' hinj' y hperiph' hvb' hcase =>
      Hyperbolisation.exists_hasCutTower_of_normalSurfaces hor' hirr' htori' hne' hinj'
        (fun _ _ _ _ _ _ _ o _ => Hyperbolisation.hasNormalSurfaces_towerInvariant o) y
        hperiph' hvb' hcase)
    Pattern.cutStep Pattern.gluingStep hor hirr htori hne hinj x hperiph hvb

end Manifold3

end
