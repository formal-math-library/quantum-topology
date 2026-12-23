/-
The class of `R(γ)` is the class of a surface.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.BoundaryCycle
import Canon.Lemmas.SingularHomology.TorusDegree
import Canon.Lemmas.Sutured.Taut.Pushed
import Canon.Lemmas.Sutured.Taut.Surfaces

/-!
# The class of `R(γ)`

The class `[R₊(γ)] - [R₋(γ)]` in `H₂(M, γ; ℤ)`, read off the boundary of a fundamental cycle of the
sutured manifold, is the image of a fundamental class of the surface `R(γ)`.

## Main results

* `Sutured.SuturedManifold.IsClassOfR.isClassOfSurface`
-/

open scoped Manifold ContDiff
open AlgebraicTopology Set TopManifold Topology

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- The inclusion of `R(γ)` into the boundary. -/
def inclBoundary : C(γ.surfaceR, (𝓡∂ 3).boundary M) :=
  ⟨γ.toBoundary, continuous_subtype_val.subtype_mk _⟩

theorem mapsTo_inclBoundary (x : γ.surfaceR) :
    MapsTo γ.inclBoundary {x}ᶜ {γ.inclBoundary x}ᶜ := fun _ hy h =>
  hy (Subtype.ext (congrArg (fun w : (𝓡∂ 3).boundary M => (w : M)) h))

/-- At an interior point of `R(γ)` the inclusion into the boundary is injective on local
homology. -/
theorem injective_map_inclBoundary {x : γ.surfaceR} (hx : (x : M) ∉ γ.annuli) :
    Function.Injective (relativeHomology.map ℤ γ.inclBoundary (subset_univ ({x}ᶜ : Set γ.surfaceR))
      (subset_univ ({γ.inclBoundary x}ᶜ : Set ((𝓡∂ 3).boundary M))) (mapsTo_univ _ _)
      (γ.mapsTo_inclBoundary x) 2).hom := by
  let U : Set ((𝓡∂ 3).boundary M) := (Subtype.val ⁻¹' (γ.annuli ∪ γ.tori))ᶜ
  have hU : IsOpen U :=
    ((γ.isClosed_annuli.union γ.isClosed_tori).preimage continuous_subtype_val).isOpen_compl
  have hUR : ∀ u ∈ U, (u : M) ∈ γ.surfaceR := fun u hu =>
    γ.mem_or_mem_of_mem_boundary u.2 (fun h => hu (.inl h)) fun h => hu (.inr h)
  let a : C(U, γ.surfaceR) := ⟨fun u => ⟨u.1.1, hUR u.1 u.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let b : C(U, (𝓡∂ 3).boundary M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hb : IsOpenEmbedding b := hU.isOpenEmbedding_subtypeVal
  have ha : IsOpenEmbedding a := by
    refine ⟨IsEmbedding.of_comp a.continuous γ.inclBoundary.continuous
      (show IsEmbedding (γ.inclBoundary ∘ a) from hb.isEmbedding), ?_⟩
    have h : range a = (Subtype.val ⁻¹' γ.annuli)ᶜ := by
      ext y
      constructor
      · rintro ⟨u, rfl⟩ h
        exact u.2 (.inl h)
      · intro hy
        exact ⟨⟨γ.toBoundary y, fun h =>
          h.elim hy fun h => disjoint_left.1 γ.disjoint_tori h y.2⟩, rfl⟩
    rw [h]
    exact (γ.isClosed_annuli.preimage continuous_subtype_val).isOpen_compl
  let u : U := ⟨γ.toBoundary x, fun h => h.elim hx fun h => disjoint_left.1 γ.disjoint_tori h x.2⟩
  have hma : MapsTo a ({u}ᶜ : Set U) ({a u}ᶜ : Set γ.surfaceR) := fun v hv h =>
    hv (ha.injective h)
  have h1 := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ a ha u isClosed_singleton
    hma 2
  have h2 := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ b hb u isClosed_singleton
    (fun v hv h => hv (hb.injective h)) 2
  have h3 := relativeHomology.map_comp ℤ a γ.inclBoundary (subset_univ ({u}ᶜ : Set U))
    (subset_univ ({x}ᶜ : Set γ.surfaceR)) (subset_univ ({γ.inclBoundary x}ᶜ : Set _))
    (mapsTo_univ _ _) hma (mapsTo_univ _ _) (γ.mapsTo_inclBoundary x) 2
  intro κ κ' h
  obtain ⟨c, rfl⟩ := h1.2 κ
  obtain ⟨c', rfl⟩ := h1.2 κ'
  refine congrArg _ (h2.1 ?_)
  exact (congrArg (fun f => f.hom c) h3).trans (h.trans (congrArg (fun f => f.hom c') h3).symm)

variable {γ} {μ : singularChain M 3} {z₁ z₂ : singularChain M 2}

/-- **The fundamental chain of `R(γ)`.** -/
theorem exists_chain_surfaceR (hμ : Manifold.IsFundamentalCycle o μ)
    (h₁ : z₁ ∈ singularChainsIn M γ.rPlus 2) (h₂ : z₂ ∈ singularChainsIn M γ.rMinus 2)
    (h : singularChainBoundary M 3 μ - z₁ - z₂ ∈ singularChainsIn M (γ.annuli ∪ γ.tori) 2) :
    ∃ z : singularChain γ.surfaceR 2,
      singularChainPush 2 (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.surfaceR, M)) z = z₁ - z₂ ∧
      singularChainBoundary γ.surfaceR 2 z ∈
        singularChainsIn γ.surfaceR (boundary 2 γ.surfaceR) 1 ∧
      ∀ x ∈ (boundary 2 γ.surfaceR)ᶜ, Submodule.span ℤ {relChainClass {x}ᶜ 2 z} = ⊤ := by
  let ι : C(γ.surfaceR, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal
  have hR₁ : γ.rPlus ⊆ γ.surfaceR := subset_union_left
  have hR₂ : γ.rMinus ⊆ γ.surfaceR := subset_union_right
  obtain ⟨z, hz⟩ : ∃ z, singularChainPush 2 ι z = z₁ - z₂ :=
    exists_singularChainPush_eq_of_isEmbedding hι (by
      rw [show range ι = γ.surfaceR from Subtype.range_coe]
      exact sub_mem (singularChainsIn_mono hR₁ 2 h₁) (singularChainsIn_mono hR₂ 2 h₂))
  have hzb : singularChainBoundary γ.surfaceR 2 z ∈
      singularChainsIn γ.surfaceR (boundary 2 γ.surfaceR) 1 := by
    refine mem_singularChainsIn_of_singularChainPush_mem hι.injective ?_
    have h3 := singularChainBoundary_singularChainPush 2 ι z
    rw [hz] at h3
    have hsub : γ.surfaceR ∩ (γ.annuli ∪ γ.tori) ⊆ ι '' boundary 2 γ.surfaceR := fun y hy =>
      ⟨⟨y, hy.1⟩, (γ.mem_boundary_surfaceR_iff _).2 (hy.2.resolve_right fun h =>
        disjoint_left.1 γ.disjoint_tori h hy.1), rfl⟩
    refine singularChainsIn_mono hsub 1 (h3 ▸ mem_singularChainsIn_inter ?_ ?_)
    · exact singularChainBoundary_mem_singularChainsIn (n := 2)
        (sub_mem (singularChainsIn_mono hR₁ 2 h₁) (singularChainsIn_mono hR₂ 2 h₂))
    · exact singularChainBoundary_mem_annuli_union_tori
        (singularChainBoundary_singularChainBoundary 1 μ) h₁ h₂ h
  refine ⟨z, hz, hzb, fun x hx => ?_⟩
  -- the boundary of the fundamental cycle is a fundamental cycle of the boundary
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.isManifold_boundary 3 M
  have : CompactSpace ((𝓡∂ 3).boundary M) :=
    isCompact_iff_compactSpace.1 (((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).isCompact)
  obtain ⟨oB, hoB⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2) hcs o
  have hval : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : (𝓡∂ 3).boundary M → M) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 3) cs hcs
  let κ : C((𝓡∂ 3).boundary M, M) := ⟨Subtype.val, hval.continuous⟩
  obtain ⟨ν, hν⟩ : ∃ ν, singularChainPush 2 κ ν = singularChainBoundary M 3 μ :=
    exists_singularChainPush_eq_of_isEmbedding IsEmbedding.subtypeVal (by
      rw [show range κ = (𝓡∂ 3).boundary M from Subtype.range_coe]
      exact hμ.2.1)
  have hνc : Manifold.IsFundamentalCycle oB ν :=
    FurtherTheory.isFundamentalCycle_of_boundary_eq hoB hval hμ hν.symm
  have hgen := hνc.span_relChainClass (j := 1) (γ.inclBoundary x)
  have hxa : (x : M) ∉ γ.annuli := fun h => hx ((γ.mem_boundary_surfaceR_iff x).2 h)
  have hxN : (x : M) ∉ γ.annuli ∪ γ.tori := fun h =>
    h.elim hxa fun h => disjoint_left.1 γ.disjoint_tori h x.2
  -- near the point the two cycles agree up to sign
  obtain ⟨e, he, hmem⟩ : ∃ e : ℤ, IsUnit e ∧
      z₁ - z₂ - e • singularChainBoundary M 3 μ ∈ singularChainsIn M {(x : M)}ᶜ 2 := by
    have hN := singularChainsIn_mono (subset_compl_singleton_iff.2 hxN) 2 h
    obtain hx' | hx' := x.2
    · refine ⟨1, isUnit_one, ?_⟩
      have h4 := singularChainsIn_mono (subset_compl_singleton_iff.2
        (disjoint_left.1 γ.disjoint_rPlus_rMinus hx')) 2 h₂
      convert sub_mem (neg_mem hN) (add_mem h4 h4) using 1
      rw [one_smul]
      abel
    · refine ⟨-1, isUnit_one.neg, ?_⟩
      have h4 := singularChainsIn_mono (subset_compl_singleton_iff.2
        (disjoint_right.1 γ.disjoint_rPlus_rMinus hx')) 2 h₁
      convert add_mem hN (add_mem h4 h4) using 1
      rw [neg_one_smul]
      abel
  have hw : singularChainPush 2 κ (singularChainPush 2 γ.inclBoundary z) = z₁ - z₂ := by
    rw [← singularChainPush_comp]
    exact hz
  have hsub : singularChainPush 2 γ.inclBoundary z - e • ν ∈
      singularChainsIn ((𝓡∂ 3).boundary M) {γ.inclBoundary x}ᶜ 2 := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := κ) Subtype.val_injective ?_
    rw [map_sub, map_zsmul, hw, hν]
    have h5 : {(x : M)}ᶜ ∩ (𝓡∂ 3).boundary M ⊆ κ '' {γ.inclBoundary x}ᶜ := fun y hy =>
      ⟨⟨y, hy.2⟩, fun h => hy.1 (congrArg Subtype.val (mem_singleton_iff.1 h)), rfl⟩
    refine singularChainsIn_mono h5 2 (mem_singularChainsIn_inter hmem ?_)
    exact sub_mem (sub_mem
      (singularChainsIn_mono (hR₁.trans Checks.CurveSides.surfaceR_subset_boundary) 2 h₁)
      (singularChainsIn_mono (hR₂.trans Checks.CurveSides.surfaceR_subset_boundary) 2 h₂))
      (zsmul_mem hμ.2.1 e)
  have hνb : singularChainBoundary ((𝓡∂ 3).boundary M) 2 ν = 0 := hνc.boundary_eq_zero
  have heb : singularChainBoundary ((𝓡∂ 3).boundary M) 2 (e • ν) ∈
      singularChainsIn ((𝓡∂ 3).boundary M) {γ.inclBoundary x}ᶜ 1 := by
    rw [map_zsmul, hνb, smul_zero]
    exact zero_mem _
  have hcl : relChainClass {γ.inclBoundary x}ᶜ 2 (singularChainPush 2 γ.inclBoundary z) =
      e • relChainClass {γ.inclBoundary x}ᶜ 2 ν := by
    rw [← relChainClass_zsmul (n := 2) (by rw [hνb]; exact zero_mem _)]
    exact (relChainClass_eq_of_homologousRel (n := 2) heb (.of_sub (.of_mem hsub))).symm
  have hsub' : boundary 2 γ.surfaceR ⊆ {x}ᶜ := fun y hy h => hx ((show y = x from h) ▸ hy)
  refine LinearMap.span_singleton_eq_top_of_apply _ (γ.injective_map_inclBoundary hxa) ?_
  rw [map_relChainClass (n := 2) γ.inclBoundary (γ.mapsTo_inclBoundary x)
    (singularChainsIn_mono hsub' 1 hzb), hcl]
  obtain rfl | rfl := Int.isUnit_iff.1 he
  · rwa [one_zsmul]
  · rwa [neg_one_zsmul, ← Set.neg_singleton, Submodule.span_neg]

variable {r : relativeHomology ℤ (univ : Set M) (γ.annuli ∪ γ.tori) (subset_univ _) 2}

/-- **The class of `R(γ)` is the class of the surface `R(γ)`.** -/
theorem IsClassOfR.isClassOfSurface (hr : γ.IsClassOfR r) : IsClassOfSurface γ.surfaceR r := by
  obtain ⟨μ, hμ, z₁, h₁, z₂, h₂, h, rfl⟩ := hr
  obtain ⟨z, hz, hzb, hgen⟩ := exists_chain_surfaceR hμ h₁ h₂ h
  refine (isClassOfSurface_iff (isClosed_boundary_of_forall_exists_chart
    γ.isTopologicalManifold_surfaceR.exists_halfSpace_chart)).2
      ⟨fun x hx => .inl ((γ.mem_boundary_surfaceR_iff x).1 hx), z, hzb, hgen, ?_⟩
  rw [hz]

end Sutured.SuturedManifold
