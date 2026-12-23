/-
The simplicial volume of a compact manifold read on the chains of its interior.
-/
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Chains
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Detection
import Canon.Lemmas.TopManifold.DoubleOrientation

/-!
# The simplicial volume and chains of the interior

Let `X` be homeomorphic to the interior of a compact manifold `M`.  An orientation of the
interior gives one of `X`; every fundamental cycle of `M` gives chains of `X` of no larger norm
that are cycles off any given compact set, with the orientation as local classes; and for a
large compact set such a chain, correct at one point, bounds the simplicial volume.

Route: the collar deforms `M` into its interior and neighbourhoods of the boundary into it.

## Main results

* `Manifold3.GromovThurston.exists_chain_relativeChainNorm_le`: from `M` to `X`.
* `Manifold3.GromovThurston.exists_isCompact_simplicialVolume_le`: from `X` to `M`.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Set Topology TopManifold

universe u

namespace Manifold3.GromovThurston

variable {M X : Type u} [TopologicalSpace M] [TopologicalSpace X] {n : ℕ}
  (h : ↥(manifoldBoundary (n + 1) M)ᶜ ≃ₜ X)

/-- The space, seen inside the manifold of which it is the interior. -/
def interiorIncl : C(X, M) :=
  ⟨fun x => (h.symm x : M), continuous_subtype_val.comp h.symm.continuous⟩

/-- The points of the space are interior points. -/
theorem interiorIncl_notMem (x : X) : interiorIncl h x ∉ manifoldBoundary (n + 1) M :=
  (h.symm x).2

/-- Every interior point is a point of the space. -/
theorem range_interiorIncl : range (interiorIncl h) = (manifoldBoundary (n + 1) M)ᶜ :=
  Subset.antisymm (range_subset_iff.2 (interiorIncl_notMem h))
    fun y hy => ⟨h ⟨y, hy⟩, congrArg Subtype.val (h.symm_apply_apply ⟨y, hy⟩)⟩

/-- The space is openly embedded in the manifold. -/
theorem isOpenEmbedding_interiorIncl [CompactSpace M] (hM : IsTopologicalManifold (n + 1) M) :
    IsOpenEmbedding (interiorIncl h) :=
  (isClosed_boundary_of_forall_exists_chart fun x =>
    hM.exists_halfSpace_chart x).isOpen_compl.isOpenEmbedding_subtypeVal.comp
      h.symm.isOpenEmbedding

/-- The orientation of the space `X` that the homeomorphism carries to that of the interior. -/
theorem exists_rOrientation_interior [CompactSpace M] (hM : IsTopologicalManifold (n + 1) M)
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) :
    ∃ μX : ROrientation ℤ (n + 1) X, ∀ x : X,
      (homologyAlong.map ℤ (interiorIncl h) (interiorIncl h).continuous
        (isOpenEmbedding_interiorIncl h hM).injective x (n + 1)).hom (μX.toFun x).val =
        (relativeHomology.map ℤ
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary (n + 1) M)ᶜ, M))
          (subset_univ ({h.symm x}ᶜ : Set ↥(manifoldBoundary (n + 1) M)ᶜ))
          (subset_univ ({(h.symm x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
          (mapsTo_val_compl_singleton (h.symm x)) (n + 1)).hom (μ.toFun (h.symm x)).val := by
  have := hM.t2Space
  obtain ⟨μX, hμX⟩ := ROrientation.exists_map_eq h.symm h.symm.isOpenEmbedding μ
  refine ⟨μX, fun x => ?_⟩
  rw [← hμX x]
  exact congrArg (fun f => f.hom (μX.toFun x).val) (relativeHomology.map_comp ℤ
    (⟨h.symm, h.symm.continuous⟩ : C(X, ↥(manifoldBoundary (n + 1) M)ᶜ))
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary (n + 1) M)ᶜ, M))
    (subset_univ ({x}ᶜ : Set X)) (subset_univ ({h.symm x}ᶜ : Set _))
    (subset_univ ({(h.symm x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
    (fun _ hy hyx => hy (h.symm.injective hyx)) (mapsTo_univ _ _)
    (mapsTo_val_compl_singleton (h.symm x)) (n + 1))

/-- The norm of a real class is not negative. -/
theorem gromovNorm_nonneg {B : Set M} {k : ℕ}
    (γ : relativeHomology ℝ (univ : Set M) B (subset_univ _) k) :
    0 ≤ relativeHomology.gromovNorm univ B (subset_univ _) k γ :=
  Real.sInf_nonneg (by rintro r ⟨c, -, -, rfl⟩; exact SingularSubdivision.relativeChainNorm_nonneg c)

include h in
/-- **From the compact manifold to the space.**  For the orientation of `X` given by `μ`, every
compact set `K` of `X` and every `ε > 0`, a real chain of `X` is a cycle modulo the complement of
`K`, has that orientation as local class at every point of `K`, and has relative norm at most
`‖M, ∂M‖ + ε`. -/
theorem exists_chain_relativeChainNorm_le [CompactSpace M]
    (hM : IsTopologicalManifold (n + 1) M)
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) :
    ∃ μX : ROrientation ℤ (n + 1) X, ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ c : (singularChainComplexB ℝ (univ : Set X)).X (n + 1),
        IsCycleModulo ℝ univ Kᶜ (subset_univ _) (n + 1) c ∧
        relativeChainNorm univ Kᶜ (n + 1) c ≤ simplicialVolume μ + ε ∧
        ∀ x ∈ K, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) c =
          relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) (n + 1)
            (μX.toFun x).val := by
  have := hM.t2Space
  obtain ⟨μX, hμX⟩ := exists_rOrientation_interior h hM μ
  refine ⟨μX, fun K hK ε hε => ?_⟩
  obtain ⟨D⟩ := exists_end_deformations hM (hK.image (interiorIncl h).continuous)
    (Set.disjoint_left.2 fun _ ⟨x, _, hx⟩ hy => interiorIncl_notMem h x (hx ▸ hy))
  let f : C(M, X) := ⟨fun p => h ⟨D.push p, D.push_notMem p⟩,
    h.continuous.comp (D.push.continuous.subtype_mk _)⟩
  have hgf : (interiorIncl h).comp f = D.push :=
    ContinuousMap.ext fun p => congrArg Subtype.val (h.symm_apply_apply _)
  have hfK : MapsTo f (manifoldBoundary (n + 1) M) Kᶜ := fun p hp hpK =>
    Set.disjoint_left.1 D.disjoint (D.push_mapsTo hp)
      ⟨f p, hpK, ContinuousMap.congr_fun hgf p⟩
  -- a fundamental cycle of almost least norm
  obtain ⟨c', hc', z, hc'n, hz, hzF⟩ : ∃ c' : (singularChainComplexB ℝ (univ : Set M)).X
      (n + 1), ∃ (_ : IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c')
      (z : relativeHomology ℤ (univ : Set M) (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1))
      (_ : relativeChainNorm univ (manifoldBoundary (n + 1) M) (n + 1) c' ≤ simplicialVolume μ + ε),
      IsRelativeFundamentalClass μ z ∧
        relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c' =
          relativeHomology.changeCoeff (Int.castRingHom ℝ) univ (manifoldBoundary (n + 1) M)
            (subset_univ _) (n + 1) z := by
    obtain ⟨z, hz⟩ := exists_isRelativeFundamentalClass hM μ
    obtain ⟨c₁, hc₁, hc₁z⟩ := exists_ofChain_eq z
    obtain ⟨r, ⟨c₀, hc₀, hc₀f, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
      (s := {r | ∃ c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1),
        IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀ ∧
        IsRelativeFundamentalClass μ
          (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀) ∧
        relativeHomology.gromovNorm univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
          (relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
            (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)) = r})
      ⟨_, c₁, hc₁, hc₁z.symm ▸ hz, rfl⟩ (lt_add_of_pos_right (simplicialVolume μ) hε)
    obtain ⟨_, ⟨c', hc', hc'F, rfl⟩, hr'⟩ := exists_lt_of_csInf_lt
      (s := {r | ∃ c : (singularChainComplexB ℝ (univ : Set M)).X (n + 1),
        IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c ∧
        relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c =
          relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
            (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀) ∧
        relativeChainNorm univ (manifoldBoundary (n + 1) M) (n + 1) c = r})
      ⟨_, _, isCycleModulo_changeCoeff _ hc₀, rfl, rfl⟩ hr
    exact ⟨c', hc', _, hr'.le, hc₀f, hc'F.trans (ofChain_changeCoeff _ hc₀)⟩
  refine ⟨pushUniv ℝ f (n + 1) c', isCycleModulo_pushUniv f hfK hc',
    (relativeChainNorm_pushUniv_le f hfK c').trans hc'n, fun x hx => ?_⟩
  have hxV : interiorIncl h x ∉ D.V := fun hV =>
    Set.disjoint_left.1 D.disjoint hV (mem_image_of_mem _ hx)
  have hfx : MapsTo f (manifoldBoundary (n + 1) M) ({x}ᶜ : Set X) := fun p hp hpx =>
    hfK hp (mem_singleton_iff.1 hpx ▸ hx)
  rw [ofChain_pushUniv f hfx hc', hzF, ← relativeHomology.changeCoeff_map]
  congr 1
  have hinj : Function.Injective
      (homologyAlong.map ℤ (interiorIncl h) (interiorIncl h).continuous
        (isOpenEmbedding_interiorIncl h hM).injective x (n + 1)).hom :=
    fun _ _ e => homologyAlong.map_injective (interiorIncl h)
      (isOpenEmbedding_interiorIncl h hM) x (n + 1) e
  apply hinj
  rw [hμX x, ← hz (h.symm x)]
  have hpush : MapsTo D.push (manifoldBoundary (n + 1) M) ({interiorIncl h x}ᶜ : Set M) :=
    fun p hp e => hxV (mem_singleton_iff.1 e ▸ D.push_mapsTo hp)
  have hid : MapsTo (ContinuousMap.id M) (manifoldBoundary (n + 1) M)
      ({interiorIncl h x}ᶜ : Set M) := mapsTo_id_compl_singleton_val (h.symm x)
  refine ((congrArg (fun φ => φ.hom z) (relativeHomology.map_comp ℤ f (interiorIncl h)
    (subset_univ (manifoldBoundary (n + 1) M)) (subset_univ ({x}ᶜ : Set X))
    (subset_univ ({interiorIncl h x}ᶜ : Set M)) (mapsTo_univ _ _) hfx (mapsTo_univ _ _)
    (fun _ hy e => hy ((isOpenEmbedding_interiorIncl h hM).injective e)) (n + 1))).symm.trans ?_)
  rw [relativeHomology.map_congr ℤ hgf _ _ _ _ (mapsTo_univ _ _) hpush,
    ← map_eq_of_pairHomotopy ℤ hid hpush D.pushHomotopy D.pushHomotopy_zero
      D.pushHomotopy_one (fun p hp t e => hxV (mem_singleton_iff.1 e ▸ D.pushHomotopy_mem p hp t))]
  rfl

include h in
/-- **From the space to the compact manifold.**  For the orientation of a connected `X` given by
`μ` there is a compact set with non-empty interior such that every real chain of `X` that is a
cycle modulo its complement and has that orientation as local class at one of its points has
relative norm at least `‖M, ∂M‖`. -/
theorem exists_isCompact_simplicialVolume_le [CompactSpace M] [ConnectedSpace X]
    (hM : IsTopologicalManifold (n + 1) M)
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) :
    ∃ μX : ROrientation ℤ (n + 1) X, ∃ K : Set X, IsCompact K ∧ (interior K).Nonempty ∧
      ∀ c : (singularChainComplexB ℝ (univ : Set X)).X (n + 1),
        IsCycleModulo ℝ univ Kᶜ (subset_univ _) (n + 1) c →
        ∀ x ∈ K, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) c =
            relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) (n + 1)
              (μX.toFun x).val →
          simplicialVolume μ ≤ relativeChainNorm univ Kᶜ (n + 1) c := by
  have := hM.t2Space
  obtain ⟨μX, hμX⟩ := exists_rOrientation_interior h hM μ
  have hg := isOpenEmbedding_interiorIncl h hM
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨C, hC, hx₀C, hCY⟩ := exists_compact_subset hg.isOpen_range (mem_range_self x₀)
  obtain ⟨D⟩ := exists_end_deformations hM hC
    (Set.disjoint_left.2 fun y hy => (range_interiorIncl h).subset (hCY hy))
  have hVr : D.Vᶜ ⊆ range (interiorIncl h) := fun y hy =>
    (range_interiorIncl h).symm.subset fun hY => hy (D.boundary_subset hY)
  refine ⟨μX, interiorIncl h ⁻¹' D.Vᶜ,
    (hg.isInducing.isCompact_preimage_iff hVr).2 D.isOpen.isClosed_compl.isCompact, ⟨x₀, ?_⟩,
    fun c hc x hx hcx => ?_⟩
  · refine interior_maximal (t := interiorIncl h ⁻¹' interior C) ?_
      (isOpen_interior.preimage (interiorIncl h).continuous) hx₀C
    exact fun y hy hV => Set.disjoint_left.1 D.disjoint hV (interior_subset hy)
  let f : C(X, M) := D.collapse.comp (interiorIncl h)
  have hf : MapsTo f (interiorIncl h ⁻¹' D.Vᶜ)ᶜ (manifoldBoundary (n + 1) M) := fun y hy =>
    D.collapse_mapsTo (not_not.1 hy)
  obtain ⟨z, hz⟩ := exists_isRelativeFundamentalClass hM μ
  obtain ⟨c₀, hc₀, rfl⟩ := exists_ofChain_eq z
  have hclass : relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _)
        (n + 1) (pushUniv ℝ f (n + 1) c) =
      relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀) := by
    refine sub_eq_zero.1 (relativeHomology_eq_zero_of_local hM ?_ (interiorIncl_notMem h x) _ ?_)
    · rw [← range_interiorIncl h]
      exact isPreconnected_range (interiorIncl h).continuous
    rw [map_sub, sub_eq_zero, ofChain_pushUniv f hf hc, ofChain_changeCoeff _ hc₀]
    have hxV : interiorIncl h x ∉ D.V := hx
    have hsub : (interiorIncl h ⁻¹' D.Vᶜ)ᶜ ⊆ ({x}ᶜ : Set X) :=
      compl_subset_compl.2 (singleton_subset_iff.2 hx)
    have hgx : MapsTo (interiorIncl h) ({x}ᶜ : Set X) ({interiorIncl h x}ᶜ : Set M) :=
      fun _ hy e => hy (hg.injective e)
    have hm : MapsTo f (interiorIncl h ⁻¹' D.Vᶜ)ᶜ ({interiorIncl h x}ᶜ : Set M) := fun y hy e =>
      interiorIncl_notMem h x (mem_singleton_iff.1 e ▸ hf hy)
    have hm' : MapsTo ((interiorIncl h).comp (ContinuousMap.id X))
        (interiorIncl h ⁻¹' D.Vᶜ)ᶜ ({interiorIncl h x}ᶜ : Set M) := fun y hy => hgx (hsub hy)
    have e : (restrictLocal ℝ (interiorIncl_notMem h x)).hom
        ((relativeHomology.map ℝ f (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hf (n + 1)).hom
          (relativeHomology.ofChain ℝ univ (interiorIncl h ⁻¹' D.Vᶜ)ᶜ (subset_univ _) (n + 1) c)) =
        (relativeHomology.map ℝ (interiorIncl h) (subset_univ ({x}ᶜ : Set X))
          (subset_univ ({interiorIncl h x}ᶜ : Set M)) (mapsTo_univ _ _) hgx (n + 1)).hom
          (relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) c) := by
      refine ((congrArg (fun φ => φ.hom (relativeHomology.ofChain ℝ univ
        (interiorIncl h ⁻¹' D.Vᶜ)ᶜ (subset_univ _) (n + 1) c)) (relativeHomology.map_comp ℝ f
          (ContinuousMap.id M) (subset_univ _) (subset_univ _)
          (subset_univ ({interiorIncl h x}ᶜ : Set M)) (mapsTo_univ _ _) hf (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val (h.symm x)) (n + 1))).symm.trans
        ((congrArg (fun φ => φ.hom (relativeHomology.ofChain ℝ univ
          (interiorIncl h ⁻¹' D.Vᶜ)ᶜ (subset_univ _) (n + 1) c)) (map_eq_of_pairHomotopy ℝ
            (f := (interiorIncl h).comp (ContinuousMap.id X)) (g := f) hm' hm
            (D.collapseHomotopy.comp ⟨fun p => (interiorIncl h p.1, p.2), by fun_prop⟩)
            (fun y => D.collapseHomotopy_zero _) (fun y => D.collapseHomotopy_one _)
            (fun y hy t e => hxV (mem_singleton_iff.1 e ▸
              D.collapseHomotopy_mem _ (not_not.1 hy) t)) (n + 1)).symm).trans ?_))
      rw [(isCycleModulo_mono hsub hc).2]
      exact congrArg (fun φ => φ.hom (relativeHomology.ofChain ℝ univ
        (interiorIncl h ⁻¹' D.Vᶜ)ᶜ (subset_univ _) (n + 1) c))
        (relativeHomology.map_comp ℝ (ContinuousMap.id X) (interiorIncl h) (subset_univ _)
          (subset_univ ({x}ᶜ : Set X)) (subset_univ _) (mapsTo_univ _ _) (fun _ hy => hsub hy)
          (mapsTo_univ _ _) hgx (n + 1))
    refine e.trans ?_
    rw [hcx, ← relativeHomology.changeCoeff_map, restrictLocal,
      ← relativeHomology.changeCoeff_map]
    exact congrArg _ ((hμX x).trans (hz (h.symm x)).symm)
  have hn : simplicialVolume μ ≤
      relativeHomology.gromovNorm univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
        (relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)) :=
    csInf_le ⟨0, by rintro r ⟨_, -, -, rfl⟩; exact gromovNorm_nonneg _⟩ ⟨c₀, hc₀, hz, rfl⟩
  refine hn.trans (le_trans ?_ (relativeChainNorm_pushUniv_le f hf c))
  exact csInf_le ⟨0, by
    rintro r ⟨_, -, -, rfl⟩
    exact SingularSubdivision.relativeChainNorm_nonneg _⟩
    ⟨_, isCycleModulo_pushUniv f hf hc, hclass, rfl⟩

end Manifold3.GromovThurston
