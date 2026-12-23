/-
The vanishing theorem on irreducible 3-manifolds with toroidal boundary.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.AmenableCoverVolume
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Cover
import Canon.Topology.Covering.Classification

/-!
# Amenable covers of irreducible 3-manifolds

A compact orientable irreducible 3-manifold with toroidal boundary and infinite fundamental group
that has an open cover with amenable images, no four members meeting and no three meeting on the
boundary, has simplicial volume zero.

Route: its universal covering has fillings by the sphere theorem and invisible three-cycles by
non-compactness, so the vanishing theorem applies to the deck group.

## Main results

* `IsCoveringMap.isQuotientCoveringMap_deck`: the deck group of a universal covering.
* `Manifold3.simplicialVolume_eq_zero_of_amenable_cover_of_irreducible`: the vanishing.
-/

noncomputable section

open Set Topology TopManifold SingularSubdivision
open scoped Manifold ContDiff

universe u

/-- A simply connected covering is the quotient by its deck transformations. -/
theorem IsCoveringMap.isQuotientCoveringMap_deck {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    IsQuotientCoveringMap p ↥(deckTransformations p) where
  toIsQuotientMap := hp.isQuotientMap hs
  continuous_const_smul g := (g : E ≃ₜ E).continuous
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨g, hg, -⟩ := hp.existsUnique_deck h.symm
      exact ⟨g, hg⟩
    · rintro ⟨g, rfl⟩
      exact congrFun g.2 e₂
  disjoint e := by
    obtain ⟨φ, he, hφ⟩ := hp.isLocalHomeomorph e
    refine ⟨φ.source, φ.open_source.mem_nhds he, fun g hg => ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hgy⟩ := hg
    refine hp.deck_eq_of_apply_eq (h := 1) (e := y) (φ.injOn hgy hy ?_)
    rw [← congrFun hφ, ← congrFun hφ]
    exact congrFun g.2 y

namespace Manifold3

/-- **The vanishing theorem for irreducible 3-manifolds**: an open cover with amenable images,
no four members meeting and no three on the toroidal boundary, makes the simplicial volume zero. -/
theorem simplicialVolume_eq_zero_of_amenable_cover_of_irreducible {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : HasToroidalBoundary M) (x : M) [Infinite (FundamentalGroup M x)]
    {ι : Type*} [LinearOrder ι] [Fintype ι] (U : ι → Set M) (hU : ∀ a, IsOpen (U a))
    (hcover : ⋃ a, U a = univ)
    (hmean : ∀ a (u : ↥(U a)), HasInvariantMean
      ↥(FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U a), M)) u).range)
    (h₄ : ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅)
    (hA : ∀ a b c, b < a → c < b → U a ∩ U b ∩ U c ∩ TopManifold.boundary 3 M = ∅)
    (μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 M)ᶜ) :
    simplicialVolume μ = 0 := by
  obtain ⟨E, _, p, hp, hs, _, _, _, _⟩ := Additivity.exists_universalCover (M := M)
  have : NoncompactSpace E := by
    by_contra hE
    have : CompactSpace E := not_not.1 fun h => hE (not_compactSpace_iff.1 h)
    obtain ⟨e, he⟩ := hs x
    have : DiscreteTopology (p ⁻¹' {x}) := (hp x).1
    have : CompactSpace (p ⁻¹' {x}) :=
      isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hp.continuous).isCompact
    have : Finite (p ⁻¹' {x}) := finite_of_compact_of_discrete
    exact (Finite.of_injective _
      (hp.monodromy_bijective_of_simplyConnected ⟨e, he⟩).injective).false
  exact simplicialVolume_eq_zero_of_amenable_cover hbd (hp.isQuotientCoveringMap_deck hs)
    (Additivity.hasFillings_cover hor hirr hp) (Additivity.cocyclesVanish hp) U hU hcover hmean h₄
    hA μ

end Manifold3
