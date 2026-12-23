/-
Relative cohomology of a compact manifold in a degree dual to vanishing homology.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.MixedLemmas.Duality.All

/-!
# Vanishing relative cohomology

Let `W` be a compact oriented manifold with boundary of dimension `p + 1 + q`.  If the integral
homology of `W` vanishes in the degree `p + 1`, the integral cohomology of `W` modulo its boundary
vanishes in the degree `q`.

## Main results

* `Manifold.relativeCocycles_le_relativeCoboundaries`.
-/

open Set AlgebraicTopology TopologicalSpace Topology MixedLemmas.Duality
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- **Vanishing relative cohomology** in the degree dual to vanishing homology. -/
theorem relativeCocycles_le_relativeCoboundaries (o : Orientation (𝓡∂ (m + 1)) W) {p q : ℕ}
    (hpq : p + 1 + q = m + 1)
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))] :
    relativeCocycles ℤ W ℤ ((𝓡∂ (m + 1)).boundary W) q ≤
      relativeCoboundaries ℤ W ℤ ((𝓡∂ (m + 1)).boundary W) q := by
  intro α hα
  obtain ⟨N, hN, hbN, hrep⟩ := exists_isOpen_forall_exists_isVanishingOn (M := W) (m := m) ℤ ℤ q
  obtain ⟨β, hβ, hβN⟩ := hrep (Submodule.Quotient.mk ⟨α, hα⟩)
  suffices hβ0 : β.1 ∈ relativeCoboundaries ℤ W ℤ ((𝓡∂ (m + 1)).boundary W) q by
    simpa using Submodule.sub_mem _ hβ0 ((relativeCohomology.mk_eq_mk_iff _ _).1 hβ)
  have hmono : ∀ {X : Type} [TopologicalSpace X] {S T : Set X}, S ⊆ T →
      relativeCoboundaries ℤ X ℤ T q ≤ relativeCoboundaries ℤ X ℤ S q := fun hST χ hχ => by
    obtain ⟨ζ, hζ, rfl⟩ := mem_relativeCoboundaries_iff.1 hχ
    exact mem_relativeCoboundaries_iff.2 ⟨ζ, relativeCochains_le_of_subset hST _ hζ, rfl⟩
  -- the interior
  let U : Opens W := ⟨(𝓡∂ (m + 1)).interior W, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  let ι : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := U.2.isOpenEmbedding_subtypeVal
  have hιU : range ι = (U : Set W) := Subtype.range_val
  have hO : IsOrientation fun (c : singularChain U (m + 1)) x =>
      IsLocalCycleAt (o.restrictOpens U) c x :=
    isOrientation_isLocalCycleAt _ finrank_euclideanSpace_fin (by omega) fun x =>
      ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2
  -- the dual cycle bounds
  obtain ⟨e, -⟩ := exists_homotopyEquiv_interior (J := 𝓡∂ (m + 1)) (F := W)
  have hK : IsCompact (ι ⁻¹' Nᶜ) := (hι.isInducing.isCompact_preimage_iff fun x hx => by
    rw [hιU]
    exact ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hx (hbN h)).2
      hN.isClosed_compl.isCompact
  have hβK : singularCochainMap ℤ ℤ q ι β.1 ∈ relativeCocycles ℤ U ℤ (ι ⁻¹' Nᶜ)ᶜ q := by
    refine ⟨mem_relativeCochains_iff_isVanishingOn.2 ?_, ?_⟩
    · rw [← preimage_compl, compl_compl]
      exact IsVanishingOn.singularCochainMap ℤ ι hβN
    · show singularCoboundary ℤ U ℤ q (singularCochainMap ℤ ℤ q ι β.1) = 0
      rw [← singularCochainMap_singularCoboundary, (mem_relativeCocycles_iff.1 β.2).2, map_zero]
  have := (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + 1)
    e).toEquiv.subsingleton
  obtain ⟨μ, hμU, hμ⟩ := exists_isOrientedFundamentalChain_mem hO hK isOpen_univ (subset_univ _)
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_subsingleton_homology p this
    (singularChainBoundary_capChain_of_mem_relativeCocycles (p + 1) q (m + 1) hpq.symm hβK hμ.1)
  obtain ⟨K', hK', -, hβK'⟩ := (hasDuality_of_isOpen hO (by omega) isOpen_univ).isCompactCoboundary
    hpq (α := singularCochainMap ℤ ℤ q ι β.1) ⟨_, hK, subset_univ _, hβK, μ, hμU, hμ, b,
      (mem_singularChainsIn_iff b).2 fun _ _ _ => mem_univ _, hb.trans (sub_zero _).symm⟩
  -- excision
  let V : Set W := (ι '' (ι ⁻¹' Nᶜ ∪ K'))ᶜ
  have hVc : IsOpen V := ((hK.union hK').image ι.continuous).isClosed.isOpen_compl
  have hpre : ι ⁻¹' V = (ι ⁻¹' Nᶜ ∪ K')ᶜ := by
    rw [preimage_compl, preimage_image_eq _ hι.injective]
  have hUV : interior (range ι) ∪ interior V = univ := by
    rw [hι.isOpen_range.interior_eq, hVc.interior_eq, eq_univ_iff_forall]
    exact fun x => (em (x ∈ ι '' _)).imp (fun hx => image_subset_range _ _ hx) id
  have hβV : β.1 ∈ relativeCocycles ℤ W ℤ V q := by
    refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2
      (hβN.mono fun x hx => ?_), (mem_relativeCocycles_iff.1 β.2).2⟩
    by_contra hn
    exact hx ⟨⟨x, ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right
      fun h => hn (hbN h)⟩, Or.inl hn, rfl⟩
  have h0 : (Submodule.Quotient.mk ⟨β.1, hβV⟩ : relativeCohomology ℤ W ℤ V q) = 0 :=
    (relativeCohomology.bijective_map_excision ℤ ℤ ι hι.isEmbedding V hUV q
      (mapsTo_preimage ι _)).1 (by
        rw [map_zero, relativeCohomology.map_mk]
        refine (Submodule.Quotient.mk_eq_zero _).2 (hmono ?_ hβK')
        rw [hpre]
        exact compl_subset_compl.2 subset_union_right)
  have h1 := (relativeCohomology.mk_eq_mk_iff _ 0).1 h0
  rw [Submodule.coe_zero, sub_zero] at h1
  refine hmono ?_ h1
  rintro x hx ⟨y, -, rfl⟩
  exact disjoint_left.1 (𝓡∂ (m + 1)).disjoint_interior_boundary y.2 hx

end Manifold

end
