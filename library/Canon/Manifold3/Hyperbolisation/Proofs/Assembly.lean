/-
Hyperbolic structures from the tower of cuts and the two steps along it.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.CutAssembly
import Canon.Manifold3.Hyperbolisation.Proofs.Skeleton
import Canon.Manifold3.Hyperbolisation.Proofs.TopStage

/-!
# Hyperbolisation from a tower of cuts

The faceless stage at the top of a tower exists, so the theorem follows from three things: towers
of cuts exist, a stage can be cut into children that are again stages, and realisations glue.

## Main results

* `Manifold3.carriesFiniteVolumeStructure_of_steps`
-/

open TopManifold
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)

noncomputable section

namespace Manifold3

/-- **Hyperbolisation from the steps.**  A manifold as in the hyperbolisation theorem with no
boundary group of finite index is hyperbolic of finite volume, given the existence of towers of
cuts, the cut step and the gluing step. -/
theorem carriesFiniteVolumeStructure_of_steps
    (htower : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
      (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
      ¬ IsVirtuallyBoundary N →
      ((∃ (k : ℕ) (_ : BoundaryTori N k), 3 ≤ k) ∨
        ∀ φ : FundamentalGroup N x →* Multiplicative ℤ, Function.Surjective φ → ¬ φ.ker.FG) →
      ∃ m : Pattern.Marking N, m.cusp = TopManifold.boundary 3 N ∧ m.sides = ∅ ∧
        Pattern.HasCutTower N m)
    (hcut : Pattern.CutStep) (hstep : Pattern.GluingStep)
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
  carriesFiniteVolumeStructure_of_layers
    (exists_decomposes_of_steps htower
      (fun _ _ _ _ _ _ _ _ hor' hirr' htori' hne' hinj' y hperiph' hvb' =>
        exists_topStage hor' hirr' htori' hne' hinj' y hperiph' hvb') hcut)
    hstep hor hirr htori hne hinj x hperiph hvb

end Manifold3

end
