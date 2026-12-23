/-
The groups of the boundary components of a piece are not cyclic.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceIndecomposable

/-!
# Boundary groups

A boundary component that is no sphere has a group onto `ℤ²`, so with an injective boundary its
image in the group of the manifold is not cyclic.

## Main results

* `LowDimensionalTopology.Chambers.not_isCyclic_boundary`: the boundary groups of such a manifold.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff
open Canon (manifoldBoundary IsPi1Injective)

namespace LowDimensionalTopology.Chambers

/-- **The boundary groups of a manifold with injective boundary without spheres are not
cyclic.** -/
theorem not_isCyclic_boundary {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (hor : Canon.IsOrientableManifold 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
    (hsph : ∀ a : manifoldBoundary 3 X,
      IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (s : manifoldBoundary 3 X) :
    ¬ IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) s).range := by
  intro hcyc
  have := hor.1.t2Space
  have : CompactSpace (manifoldBoundary 3 X) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  obtain ⟨hS, hSb⟩ := hor.manifoldBoundary_two
  have := hS.1.locallyPathConnectedSpace
  let L : Set (manifoldBoundary 3 X) := connectedComponent s
  have hopen : IsOpen L := isOpen_connectedComponent
  have : CompactSpace L := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hL : Canon.manifoldInterior 2 L = univ :=
    Canon.manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun z hz =>
      hSb.le ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding
        hopen.isOpenEmbedding_subtypeVal z).2 hz))
  obtain ⟨f, hf⟩ := ClosedFibred.exists_surjective_surface
    (hS.of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal) hL (hsph s)
    ⟨s, mem_connectedComponent⟩
  let φ : L ≃ₜ connectedComponentIn (manifoldBoundary 3 X) s :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image s.2).symm)
  let i : C(manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let l : C(L, manifoldBoundary 3 X) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(connectedComponentIn (manifoldBoundary 3 X) (s : X), X) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let ψ := (FundamentalGroup.map i s).comp (FundamentalGroup.map l ⟨s, mem_connectedComponent⟩)
  have hψ : Injective ψ := fun g g' e => by
    refine (FundamentalGroup.map_homeomorph_bijective φ _).1
      ((hbinj.connectedComponentIn (s : X)) (φ ⟨s, mem_connectedComponent⟩) ?_)
    induction g using Path.Homotopic.Quotient.ind with | mk g => ?_
    induction g' using Path.Homotopic.Quotient.ind with | mk g' => ?_
    exact e
  let ψ' : FundamentalGroup L ⟨s, mem_connectedComponent⟩ →* (FundamentalGroup.map i s).range :=
    ψ.codRestrict _ fun g => ⟨FundamentalGroup.map l ⟨s, mem_connectedComponent⟩ g, rfl⟩
  have : IsCyclic (FundamentalGroup L ⟨s, mem_connectedComponent⟩) :=
    isCyclic_of_injective ψ' fun g g' e => hψ (congrArg Subtype.val e)
  have : IsCyclic (Multiplicative (ℤ × ℤ)) := isCyclic_of_surjective f hf
  have hprod : IsCyclic (Multiplicative ℤ × Multiplicative ℤ) :=
    isCyclic_of_surjective (MulEquiv.prodMultiplicative ℤ ℤ).toMonoidHom
      (MulEquiv.prodMultiplicative ℤ ℤ).surjective
  exact not_isCyclic_prod_of_infinite_nontrivial (Multiplicative ℤ) (Multiplicative ℤ) hprod

end LowDimensionalTopology.Chambers

end
