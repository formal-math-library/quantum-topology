import Canon.Lemmas.Port.Manifold.Curve.Class
import Canon.Lemmas.Port.Manifold.Hurewicz
import Canon.Lemmas.Port.Topology.SingularHomology.MayerVietoris

/-!
# Curves in the complement of two closed sets

The Hurewicz map detects null-homologous curves in every space, since chains split over the path
components. So, where two-cycles of a space bound, a curve that avoids two disjoint closed sets
and is null-homologous in the complement of each is null-homologous in the complement of both.
-/

noncomputable section

open Set

namespace Port

variable {X : Type} [TopologicalSpace X]

/-- Keeping the simplices in one path component commutes with the boundary. -/
theorem singularBoundary_chainRestriction_pathComponent (x : X) {n : ℕ}
    (c : singularChains X (n + 1)) :
    singularBoundary ↥(pathComponent x) n (chainRestriction (pathComponent x) (n + 1) c) =
      chainRestriction (pathComponent x) n (singularBoundary X n c) := by
  classical
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary ↥(pathComponent x) n).comp (chainRestriction (pathComponent x) (n + 1)))
    (g := (chainRestriction (pathComponent x) n).comp (singularBoundary X n)) fun σ ↦ ?_) c
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  by_cases h : range σ ⊆ pathComponent x
  · obtain ⟨c', hc'⟩ := exists_pushChain_eq
      (toChain_mem_chainsOf (σ := σ) (P := fun τ ↦ range τ ⊆ pathComponent x) h)
    rw [← hc', chainRestriction_pushChain, ← pushChain_singularBoundary, chainRestriction_pushChain]
  · have : PathConnectedSpace (stdSimplex ℝ (Fin (n + 2))) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_stdSimplex ℝ _).isPathConnected ⟨_, single_mem_stdSimplex ℝ 0⟩)
    have hout : ∀ t, σ t ∉ pathComponent x := fun t ht ↦ h (by
      rintro _ ⟨s, rfl⟩
      exact (ht : Joined x (σ t)).trans ((PathConnectedSpace.joined t s).map σ.continuous))
    rw [singularBoundary_toChain, map_sum, chainRestriction, evalChain_toChain, dif_neg h,
      map_zero]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [map_zsmul, chainRestriction, evalChain_toChain,
      dif_neg (fun h' ↦ hout _ (h' ⟨stdSimplex.vertex 0, rfl⟩))]
    exact zsmul_zero _

/-- A curve whose Hurewicz class vanishes is null-homologous. -/
theorem isNullHomologousCurve_of_toHomology_eq_zero (γ : C(Circle, X))
    (h : (Hurewicz.toHomology (γ 1)).hom (abelianizedClass (curveClass γ)) = 0) :
    IsNullHomologousCurve γ := by
  set C := pathComponent (γ 1)
  have : PathConnectedSpace C :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_pathComponent)
  let γ' : C(Circle, C) := ⟨fun z ↦ ⟨γ z, (PathConnectedSpace.joined 1 z).map γ.continuous⟩,
    γ.continuous.subtype_mk _⟩
  have hγ : γ = (subtypeInclusion C).comp γ' := rfl
  obtain ⟨z, hz⟩ :=
    cycleClass_surjective ((Hurewicz.toHomology (γ' 1)).hom (abelianizedClass (curveClass γ')))
  have hz' : pushChain (subtypeInclusion C) 1 z.1 ∈ singularCycles X 0 := by
    show singularBoundary X 0 _ = 0
    rw [← pushChain_singularBoundary, show singularBoundary C 0 z.1 = 0 from z.2, map_zero]
  have h0 : cycleClass X 0 ⟨_, hz'⟩ = 0 := by
    rw [← singularHomologyMap_cycleClass (subtypeInclusion C) z hz', hz]
    exact (Hurewicz.toHomology_naturality (γ' 1) (subtypeInclusion C)
      (abelianizedClass (curveClass γ'))).trans h
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff _).1 h0
  have hz0 : cycleClass C 0 z = 0 := (cycleClass_eq_zero_iff z).2
    ⟨chainRestriction C 2 w, by
      rw [singularBoundary_chainRestriction_pathComponent, hw]
      exact chainRestriction_pushChain C z.1⟩
  have hnull : IsNullHomologousCurve γ' :=
    (Hurewicz.hurewiczIso (γ' 1)).toLinearEquiv.injective
      ((hz.symm.trans hz0).trans (map_zero _).symm)
  exact hγ ▸ hnull.comp (subtypeInclusion C)

/-- Being null-homologous is unchanged by homotopies of curves. -/
theorem IsNullHomologousCurve.of_homotopic {f g : C(Circle, X)} (h : IsNullHomologousCurve f)
    (hfg : f.Homotopic g) : IsNullHomologousCurve g := by
  refine isNullHomologousCurve_of_toHomology_eq_zero g ?_
  let a : AbelianizedFundamentalGroup Circle 1 := abelianizedClass (FundamentalGroup.fromPath
    ⟦circlePath⟧)
  have hnat : ∀ k : C(Circle, X), singularHomologyMap 1 k ((Hurewicz.toHomology 1).hom a) =
      (Hurewicz.toHomology (k 1)).hom (abelianizedClass (curveClass k)) := fun k ↦
    Hurewicz.toHomology_naturality 1 k a
  obtain ⟨y, hy⟩ := (reducedHomologyEquiv Circle 0).surjective ((Hurewicz.toHomology 1).hom a)
  rw [← hnat, ← hy, ← reducedHomologyEquiv_naturality, ← reducedMap_eq_of_homotopic hfg,
    reducedHomologyEquiv_naturality, hy, hnat]
  exact (congrArg _ (h : abelianizedClass (curveClass f) = 0)).trans (map_zero _)

end Port

end
