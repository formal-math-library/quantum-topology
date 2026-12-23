import Canon.Other.Proofs.Lemmas.FiniteGauge.Components
import Canon.Other.Proofs.Lemmas.FiniteGauge.StateSpace

/-!
# Bundles, chains and choices on a disjoint union

A bundle restricts along an open embedding, a chain of a disjoint union is the sum of chains of
the two parts, and the two parts of a fundamental cycle are fundamental cycles; so a choice over a
disjoint union restricts to choices over the parts, compatibly with transition factors.
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon.FiniteGauge.PrincipalBundle

variable {G : Type} [Group G] {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

/-- The restriction of a bundle along an open embedding. -/
def comapEmbedding (P : PrincipalBundle G Z) (j : C(X, Z)) (hj : IsOpenEmbedding j) :
    PrincipalBundle G X :=
  let R := P.restrict ⟨range j, hj.isOpen_range⟩
  let e : X ≃ₜ range j := hj.isEmbedding.toHomeomorph
  { TotalSpace := R.TotalSpace
    proj := e.symm ∘ R.proj
    isQuotientCoveringMap :=
      { toIsQuotientMap := e.symm.isQuotientMap.comp R.isQuotientCoveringMap.toIsQuotientMap
        continuous_const_smul := R.isQuotientCoveringMap.continuous_const_smul
        apply_eq_iff_mem_orbit :=
          e.symm.injective.eq_iff.trans R.isQuotientCoveringMap.apply_eq_iff_mem_orbit
        disjoint := R.isQuotientCoveringMap.disjoint } }

variable (P : PrincipalBundle G Z) (j : C(X, Z)) (hj : IsOpenEmbedding j)

/-- The inclusion of the restricted bundle. -/
def comapEmbeddingMap (p : (P.comapEmbedding j hj).TotalSpace) : P.TotalSpace :=
  Subtype.val p

theorem continuous_comapEmbeddingMap : Continuous (P.comapEmbeddingMap j hj) :=
  continuous_subtype_val

theorem comapEmbeddingMap_smul (g : Gᵐᵒᵖ) (p : (P.comapEmbedding j hj).TotalSpace) :
    P.comapEmbeddingMap j hj (g • p) = g • P.comapEmbeddingMap j hj p :=
  rfl

theorem proj_comapEmbeddingMap (p : (P.comapEmbedding j hj).TotalSpace) :
    P.proj (P.comapEmbeddingMap j hj p) = j ((P.comapEmbedding j hj).proj p) :=
  (congrArg Subtype.val (hj.isEmbedding.toHomeomorph.apply_symm_apply
    ((P.restrict ⟨range j, hj.isOpen_range⟩).proj p))).symm

/-- A continuous equivariant map over the base is an isomorphism. -/
theorem exists_iso_of_equivariant {Q R : PrincipalBundle G X} (i : Q.TotalSpace → R.TotalSpace)
    (hi : Continuous i) (hs : ∀ (g : Gᵐᵒᵖ) q, i (g • q) = g • i q)
    (hp : ∀ q, R.proj (i q) = Q.proj q) : ∃ φ : Q.Iso R, ∀ q, φ q = i q := by
  have hbij : Function.Bijective i := by
    refine ⟨fun p q h ↦ ?_, fun r ↦ ?_⟩
    · obtain ⟨g, rfl⟩ : ∃ g : Gᵐᵒᵖ, g • q = p := Q.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
        (by rw [← hp, ← hp, h])
      have := R.isQuotientCoveringMap.isCancelSMul
      rw [IsCancelSMul.right_cancel g 1 (i q) (by rw [← hs, h, one_smul]), one_smul]
    · obtain ⟨q, hq⟩ := Q.isQuotientCoveringMap.surjective (R.proj r)
      obtain ⟨g, hg⟩ := R.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
        (show R.proj r = R.proj (i q) by rw [hp, hq])
      exact ⟨g • q, (hs g q).trans hg⟩
  have hcomp : IsLocalHomeomorph (R.proj ∘ i) := by
    rw [show R.proj ∘ i = Q.proj from funext hp]
    exact Q.isCoveringMap.isLocalHomeomorph
  exact ⟨⟨(hcomp.of_comp R.isCoveringMap.isLocalHomeomorph hi).toHomeomorphOfBijective hbij,
    hs, hp⟩, fun _ ↦ rfl⟩

/-- A bundle with a map over an open embedding is the restriction. -/
theorem exists_iso_comapEmbedding {Q : PrincipalBundle G X} (i : Q.TotalSpace → P.TotalSpace)
    (hi : Continuous i) (hs : ∀ (g : Gᵐᵒᵖ) q, i (g • q) = g • i q)
    (hp : ∀ q, P.proj (i q) = j (Q.proj q)) :
    ∃ φ : Q.Iso (P.comapEmbedding j hj), ∀ q, P.comapEmbeddingMap j hj (φ q) = i q := by
  let i' : Q.TotalSpace → (P.comapEmbedding j hj).TotalSpace :=
    fun q ↦ ⟨i q, show P.proj (i q) ∈ range j from ⟨_, (hp q).symm⟩⟩
  obtain ⟨φ, hφ⟩ := exists_iso_of_equivariant (Q := Q) (R := P.comapEmbedding j hj) i'
    (hi.subtype_mk _) (fun g q ↦ Subtype.ext (hs g q)) fun q ↦
      hj.injective ((P.proj_comapEmbeddingMap j hj (i' q)).symm.trans (hp q))
  exact ⟨φ, fun q ↦ congrArg Subtype.val (hφ q)⟩

variable {P j} {Q : PrincipalBundle G X} {i : Q.TotalSpace → P.TotalSpace} {n : ℕ}

/-- Pullback cochains read along a map of bundles. -/
theorem pullbackEval_pushChain (hi : Continuous i) (hp : ∀ q, P.proj (i q) = j (Q.proj q))
    {f : CircleCochain G n} {ψ : P.TotalSpace → G} (hψ : P.IsLabelling ψ)
    (a : singularChains X n) :
    P.pullbackEval f ψ (pushChain j n a) = Q.pullbackEval f (ψ ∘ i) a := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (P.pullbackEval f ψ).comp (pushChain j n)) fun σ ↦ ?_) a
  rw [AddMonoidHom.comp_apply, pushChain_toChain, pullbackEval, pullbackEval, evalChain_toChain,
    evalChain_toChain]
  exact P.pullbackCochain_eq f hψ (τ := (⟨i, hi⟩ : C(Q.TotalSpace, P.TotalSpace)).comp (Q.lift σ))
    fun s ↦ (hp _).trans (congrArg j (Q.proj_lift σ s))

/-- Prisms between labellings read along a map of bundles. -/
theorem labellingPrism_pushChain (hi : Continuous i) (hp : ∀ q, P.proj (i q) = j (Q.proj q))
    (f : CircleCochain G (n + 1)) {ψ ψ' : P.TotalSpace → G} (hψ : P.IsLabelling ψ)
    (hψ' : P.IsLabelling ψ') (a : singularChains X n) :
    evalChain (P.labellingPrism f ψ ψ') (pushChain j n a) =
      evalChain (Q.labellingPrism f (ψ ∘ i) (ψ' ∘ i)) a := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (evalChain (P.labellingPrism f ψ ψ')).comp (pushChain j n)) fun σ ↦ ?_) a
  rw [AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain, evalChain_toChain]
  obtain ⟨g, hg⟩ := P.exists_smul_lift (σ := j.comp σ)
    (τ := (⟨i, hi⟩ : C(Q.TotalSpace, P.TotalSpace)).comp (Q.lift σ))
    fun s ↦ (hp _).trans (congrArg j (Q.proj_lift σ s))
  have key : ∀ θ, P.IsLabelling θ → Q.vertexLabels (θ ∘ i) σ =
      fun k ↦ P.vertexLabels θ (j.comp σ) k * g.unop := fun θ hθ ↦ by
    funext k
    have := hg (simplexVertex k)
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at this
    simp only [vertexLabels, Function.comp_apply]
    rw [this, ← MulOpposite.op_unop g]
    exact hθ _ _
  rw [labellingPrism, labellingPrism, key ψ hψ, key ψ' hψ', prismSum_edgeLabels_mul_right]

end Canon.FiniteGauge.PrincipalBundle

namespace Canon

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The simplices in the image of an embedding, seen in the source. -/
def chainPreimage (j : C(X, Z)) (hj : IsEmbedding j) (n : ℕ) :
    singularChains Z n →+ singularChains X n :=
  (pushChain (hj.toHomeomorph.symm : C(range j, X)) n).comp (chainRestriction (range j) n)

theorem chainPreimage_toChain (j : C(X, Z)) (hj : IsEmbedding j) {n : ℕ}
    (σ : SingularSimplex X n) :
    chainPreimage j hj n (SingularSimplex.toChain (j.comp σ)) = σ.toChain := by
  rw [chainPreimage, AddMonoidHom.comp_apply, chainRestriction, evalChain_toChain,
    dif_pos (by rintro _ ⟨t, rfl⟩; exact mem_range_self _), pushChain_toChain]
  exact congrArg _ (ContinuousMap.ext fun t ↦ hj.toHomeomorph.symm_apply_apply (σ t))

theorem chainPreimage_pushChain (j : C(X, Z)) (hj : IsEmbedding j) {n : ℕ}
    (a : singularChains X n) : chainPreimage j hj n (pushChain j n a) = a :=
  DFunLike.congr_fun (singularChains_addHom_ext (g := AddMonoidHom.id _)
    (f := (chainPreimage j hj n).comp (pushChain j n)) fun σ ↦ by
      rw [AddMonoidHom.comp_apply, pushChain_toChain, chainPreimage_toChain]
      rfl) a

theorem chainPreimage_mem_chainsWithin (j : C(X, Z)) (hj : IsEmbedding j) {n : ℕ} {A : Set Z}
    {c : singularChains Z n} (hc : c ∈ chainsWithin A n) :
    chainPreimage j hj n c ∈ chainsWithin (⇑j ⁻¹' A : Set X) n := by
  refine chainsOf_le
    (H := AddSubgroup.comap (chainPreimage j hj n) (chainsWithin (⇑j ⁻¹' A : Set X) n)) ?_ hc
  intro σ hσ
  show chainPreimage j hj n σ.toChain ∈ chainsWithin (⇑j ⁻¹' A : Set X) n
  rw [chainPreimage, AddMonoidHom.comp_apply, chainRestriction, evalChain_toChain]
  split_ifs with h
  · rw [pushChain_toChain]
    refine toChain_mem_chainsOf ?_
    rintro _ ⟨t, rfl⟩
    show j (hj.toHomeomorph.symm ⟨σ t, _⟩) ∈ A
    rw [show j (hj.toHomeomorph.symm ⟨σ t, h ⟨t, rfl⟩⟩) = σ t from
      congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply _)]
    exact hσ ⟨t, rfl⟩
  · rw [map_zero]
    exact zero_mem _

variable {n : ℕ}

/-- The inclusion of the first part of a disjoint union. -/
abbrev inlMap : C(X, X ⊕ Y) := ⟨Sum.inl, continuous_inl⟩

/-- The inclusion of the second part of a disjoint union. -/
abbrev inrMap : C(Y, X ⊕ Y) := ⟨Sum.inr, continuous_inr⟩

/-- The part of a chain in the first summand. -/
abbrev leftPart : singularChains (X ⊕ Y) n →+ singularChains X n :=
  chainPreimage inlMap IsEmbedding.inl n

/-- The part of a chain in the second summand. -/
abbrev rightPart : singularChains (X ⊕ Y) n →+ singularChains Y n :=
  chainPreimage inrMap IsEmbedding.inr n

theorem chainPreimage_of_disjoint {j : C(X, Z)} (hj : IsEmbedding j) (k : C(Y, Z))
    (h : ∀ x y, j x ≠ k y) (b : singularChains Y n) :
    chainPreimage j hj n (pushChain k n b) = 0 :=
  DFunLike.congr_fun (singularChains_addHom_ext (g := 0)
    (f := (chainPreimage j hj n).comp (pushChain k n)) fun σ ↦ by
      have hne : ¬range (k.comp σ) ⊆ range j := fun hsub ↦ by
        obtain ⟨x, hx⟩ := hsub ⟨stdSimplex.vertex 0, rfl⟩
        exact h _ _ hx
      rw [AddMonoidHom.comp_apply, pushChain_toChain, chainPreimage, AddMonoidHom.comp_apply,
        chainRestriction, evalChain_toChain, dif_neg hne, map_zero]
      rfl) b

/-- A chain of a disjoint union is the sum of its two parts. -/
theorem pushChain_parts (c : singularChains (X ⊕ Y) n) :
    pushChain inlMap n (leftPart c) + pushChain inrMap n (rightPart c) = c :=
  DFunLike.congr_fun (singularChains_addHom_ext (g := AddMonoidHom.id _)
    (f := (pushChain inlMap n).comp (chainPreimage (inlMap (Y := Y)) IsEmbedding.inl n) +
      (pushChain inrMap n).comp (chainPreimage (inrMap (X := X)) IsEmbedding.inr n)) fun σ ↦ by
      have hσ := isPreconnected_range σ.continuous
      rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
      rcases hσ.subset_or_subset isOpen_range_inl isOpen_range_inr
        isCompl_range_inl_range_inr.disjoint
        (range_inl_union_range_inr ▸ subset_univ _) with h | h
      · choose g hg using fun t ↦ h ⟨t, rfl⟩
        let σ' : SingularSimplex X n := ⟨g, IsEmbedding.inl.continuous_iff.mpr (by
          rw [show (Sum.inl : X → X ⊕ Y) ∘ g = σ from funext hg]; exact σ.continuous)⟩
        have e : σ = inlMap.comp σ' := ContinuousMap.ext fun t ↦ (hg t).symm
        rw [e, ← pushChain_toChain, chainPreimage_pushChain,
          chainPreimage_of_disjoint _ _ fun _ _ ↦ Sum.inr_ne_inl, map_zero, add_zero]
        rfl
      · choose g hg using fun t ↦ h ⟨t, rfl⟩
        let σ' : SingularSimplex Y n := ⟨g, IsEmbedding.inr.continuous_iff.mpr (by
          rw [show (Sum.inr : Y → X ⊕ Y) ∘ g = σ from funext hg]; exact σ.continuous)⟩
        have e : σ = inrMap.comp σ' := ContinuousMap.ext fun t ↦ (hg t).symm
        rw [e, ← pushChain_toChain, chainPreimage_pushChain,
          chainPreimage_of_disjoint _ _ fun _ _ ↦ Sum.inl_ne_inr, map_zero, zero_add]
        rfl) c

theorem leftPart_add (a : singularChains X n) (b : singularChains Y n) :
    leftPart (pushChain inlMap n a + pushChain inrMap n b) = a := by
  rw [map_add, chainPreimage_pushChain, chainPreimage_of_disjoint _ _ fun _ _ ↦ Sum.inl_ne_inr,
    add_zero]

theorem rightPart_add (a : singularChains X n) (b : singularChains Y n) :
    rightPart (pushChain inlMap n a + pushChain inrMap n b) = b := by
  rw [map_add, chainPreimage_pushChain, chainPreimage_of_disjoint _ _ fun _ _ ↦ Sum.inr_ne_inl,
    zero_add]

theorem singularBoundary_parts (c : singularChains (X ⊕ Y) (n + 1)) :
    singularBoundary X n (leftPart c) = leftPart (singularBoundary (X ⊕ Y) n c) ∧
      singularBoundary Y n (rightPart c) = rightPart (singularBoundary (X ⊕ Y) n c) := by
  conv => enter [1, 2]; rw [← pushChain_parts c, map_add, ← pushChain_singularBoundary,
    ← pushChain_singularBoundary, leftPart_add]
  conv => enter [2, 2]; rw [← pushChain_parts c, map_add, ← pushChain_singularBoundary,
    ← pushChain_singularBoundary, rightPart_add]
  exact ⟨rfl, rfl⟩

section Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H X] [IsManifold I 1 X] [ChartedSpace H Y] [IsManifold I 1 Y]
  [BoundarylessManifold I X] [BoundarylessManifold I Y]
  {o : ManifoldOrientation I X} {o' : ManifoldOrientation I Y}

/-- The first part of a fundamental cycle of a disjoint union is a fundamental cycle. -/
theorem IsFundamentalCycle.leftPart {c : singularChains (X ⊕ Y) n}
    (h : IsFundamentalCycle (o.sum o') c) : IsFundamentalCycle o (leftPart c) := by
  refine ⟨?_, fun x _ ↦ ?_⟩
  · have hd : (singularChainComplex X).d n (n - 1) (Canon.leftPart c) = 0 := by
      cases n with
      | zero => rw [(singularChainComplex X).shape 0 0 (by simp)]; rfl
      | succ m =>
        show singularBoundary X m (Canon.leftPart c) = 0
        rw [(singularBoundary_parts c).1,
          show singularBoundary (X ⊕ Y) m c = 0 from h.isSingularCycle, map_zero]
    rw [hd]
    exact zero_mem _
  · obtain ⟨σ, s, b, ⟨hE, v, hsub, hp, hσ, hs⟩, hb⟩ :=
      h.2 (Sum.inl x) BoundarylessManifold.isInteriorPoint
    have htar : (extChartAt I (Sum.inl x : X ⊕ Y)).target = (extChartAt I x).target := by
      simp [extChartAt, ChartedSpace.sum_chartAt_inl]
    have hsymm : ∀ y ∈ (extChartAt I x).target,
        (extChartAt I (Sum.inl x : X ⊕ Y)).symm y = Sum.inl ((extChartAt I x).symm y) :=
      fun y hy ↦ by
      simp [extChartAt, ChartedSpace.sum_chartAt_inl]
    have hmem : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t k • v k ∈ (extChartAt I x).target :=
      fun t ↦ htar ▸ hsub (mem_convexHull_of_exists_fintype (fun k ↦ (t : Fin (n + 1) → ℝ) k) v
        t.2.1 (stdSimplex.sum_eq_one t) (fun k ↦ mem_range_self k) rfl)
    let σ' : SingularSimplex X n := ⟨fun t ↦ (extChartAt I x).symm (∑ k, t k • v k),
      IsEmbedding.inl.continuous_iff.mpr (by
        refine σ.continuous.congr fun t ↦ ?_
        rw [hσ t, hsymm _ (hmem t)]
        rfl)⟩
    have e : σ = inlMap.comp σ' :=
      ContinuousMap.ext fun t ↦ (hσ t).trans (hsymm _ (hmem t))
    rw [e] at hb
    refine ⟨σ', s, Canon.leftPart b, ⟨hE, v, htar ▸ hsub, ?_, fun t ↦ rfl, hs⟩, ?_⟩
    · obtain ⟨t, ht, htx⟩ := hp
      exact ⟨t, ht, htx.trans (by simp [extChartAt, ChartedSpace.sum_chartAt_inl,
        Sum.inl_injective.extend_apply])⟩
    · rw [(singularBoundary_parts b).1,
        ← chainPreimage_toChain (inlMap (Y := Y)) IsEmbedding.inl σ',
        ← map_zsmul, ← map_sub, ← map_sub]
      exact chainsWithin_mono (A := (inlMap (Y := Y)) ⁻¹' {Sum.inl x}ᶜ)
        (fun y hy hyx ↦ hy (congrArg Sum.inl hyx))
        (chainPreimage_mem_chainsWithin _ _ hb)

/-- The second part of a fundamental cycle of a disjoint union is a fundamental cycle. -/
theorem IsFundamentalCycle.rightPart {c : singularChains (X ⊕ Y) n}
    (h : IsFundamentalCycle (o.sum o') c) : IsFundamentalCycle o' (rightPart c) := by
  refine ⟨?_, fun y _ ↦ ?_⟩
  · have hd : (singularChainComplex Y).d n (n - 1) (Canon.rightPart c) = 0 := by
      cases n with
      | zero => rw [(singularChainComplex Y).shape 0 0 (by simp)]; rfl
      | succ m =>
        show singularBoundary Y m (Canon.rightPart c) = 0
        rw [(singularBoundary_parts c).2,
          show singularBoundary (X ⊕ Y) m c = 0 from h.isSingularCycle, map_zero]
    rw [hd]
    exact zero_mem _
  · obtain ⟨σ, s, b, ⟨hE, v, hsub, hp, hσ, hs⟩, hb⟩ :=
      h.2 (Sum.inr y) BoundarylessManifold.isInteriorPoint
    have htar : (extChartAt I (Sum.inr y : X ⊕ Y)).target = (extChartAt I y).target := by
      simp [extChartAt, ChartedSpace.sum_chartAt_inr]
    have hsymm : ∀ z ∈ (extChartAt I y).target,
        (extChartAt I (Sum.inr y : X ⊕ Y)).symm z = Sum.inr ((extChartAt I y).symm z) :=
      fun z hz ↦ by
      simp [extChartAt, ChartedSpace.sum_chartAt_inr]
    have hmem : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t k • v k ∈ (extChartAt I y).target :=
      fun t ↦ htar ▸ hsub (mem_convexHull_of_exists_fintype (fun k ↦ (t : Fin (n + 1) → ℝ) k) v
        t.2.1 (stdSimplex.sum_eq_one t) (fun k ↦ mem_range_self k) rfl)
    let σ' : SingularSimplex Y n := ⟨fun t ↦ (extChartAt I y).symm (∑ k, t k • v k),
      IsEmbedding.inr.continuous_iff.mpr (by
        refine σ.continuous.congr fun t ↦ ?_
        rw [hσ t, hsymm _ (hmem t)]
        rfl)⟩
    have e : σ = inrMap.comp σ' :=
      ContinuousMap.ext fun t ↦ (hσ t).trans (hsymm _ (hmem t))
    rw [e] at hb
    refine ⟨σ', s, Canon.rightPart b, ⟨hE, v, htar ▸ hsub, ?_, fun t ↦ rfl, hs⟩, ?_⟩
    · obtain ⟨t, ht, htx⟩ := hp
      exact ⟨t, ht, htx.trans (by simp [extChartAt, ChartedSpace.sum_chartAt_inr,
        Sum.inr_injective.extend_apply])⟩
    · rw [(singularBoundary_parts b).2,
        ← chainPreimage_toChain (inrMap (X := X)) IsEmbedding.inr σ',
        ← map_zsmul, ← map_sub, ← map_sub]
      exact chainsWithin_mono (A := (inrMap (X := X)) ⁻¹' {Sum.inr y}ᶜ)
        (fun z hz hzy ↦ hz (congrArg Sum.inr hzy))
        (chainPreimage_mem_chainsWithin _ _ hb)

end Manifold

namespace FiniteGauge

variable {G : Type} [Group G] {d : ℕ} {M N : ClosedOrientedManifold d}

variable (P : PrincipalBundle G (M.disjointUnion N).carrier)

/-- The restriction of a bundle to the first part. -/
abbrev leftBundle : PrincipalBundle G M.carrier :=
  P.comapEmbedding (X := M.carrier) inlMap IsOpenEmbedding.inl

/-- The restriction of a bundle to the second part. -/
abbrev rightBundle : PrincipalBundle G N.carrier :=
  P.comapEmbedding (X := N.carrier) inrMap IsOpenEmbedding.inr

variable {P}

/-- The first part of a choice. -/
def leftChoice (t : P.LineChoice d (M.disjointUnion N).orientation) :
    (leftBundle P).LineChoice d M.orientation where
  label := t.label ∘ P.comapEmbeddingMap inlMap IsOpenEmbedding.inl
  isLabelling g _ := t.isLabelling g _
  cycle := leftPart t.cycle
  isFundamentalCycle := IsFundamentalCycle.leftPart (o' := N.orientation) t.isFundamentalCycle

/-- The second part of a choice. -/
def rightChoice (t : P.LineChoice d (M.disjointUnion N).orientation) :
    (rightBundle P).LineChoice d N.orientation where
  label := t.label ∘ P.comapEmbeddingMap inrMap IsOpenEmbedding.inr
  isLabelling g _ := t.isLabelling g _
  cycle := rightPart t.cycle
  isFundamentalCycle := IsFundamentalCycle.rightPart (o := M.orientation) t.isFundamentalCycle

/-- A transition factor of a disjoint union is the product of those of its parts. -/
theorem transitionFactor_parts (f : CircleCochain G (d + 1))
    (t t' : P.LineChoice d (M.disjointUnion N).orientation)
    (a : singularChains (M.disjointUnion N).carrier (d + 1)) :
    P.transitionFactor f t t' a =
      (leftBundle P).transitionFactor f (leftChoice t) (leftChoice t') (leftPart a) *
        (rightBundle P).transitionFactor f (rightChoice t) (rightChoice t') (rightPart a) := by
  have e : ∀ {n : ℕ} (c : singularChains (M.carrier ⊕ N.carrier) n),
      c = pushChain inlMap n (leftPart c) + pushChain inrMap n (rightPart c) := fun c ↦
    (pushChain_parts c).symm
  have e₁ : P.pullbackEval f t.label a =
      (leftBundle P).pullbackEval f (leftChoice t).label (leftPart a) +
        (rightBundle P).pullbackEval f (rightChoice t).label (rightPart a) := by
    conv_lhs => rw [e a]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·)
      (PrincipalBundle.pullbackEval_pushChain
        (P.continuous_comapEmbeddingMap inlMap IsOpenEmbedding.inl)
      (P.proj_comapEmbeddingMap inlMap IsOpenEmbedding.inl) t.isLabelling _)
      (PrincipalBundle.pullbackEval_pushChain
        (P.continuous_comapEmbeddingMap inrMap IsOpenEmbedding.inr)
      (P.proj_comapEmbeddingMap inrMap IsOpenEmbedding.inr) t.isLabelling _))
  have e₂ : evalChain (P.labellingPrism f t.label t'.label) t'.cycle =
      evalChain ((leftBundle P).labellingPrism f (leftChoice t).label (leftChoice t').label)
          (leftChoice t').cycle +
        evalChain ((rightBundle P).labellingPrism f (rightChoice t).label (rightChoice t').label)
          (rightChoice t').cycle := by
    conv_lhs => rw [e t'.cycle]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·)
      (PrincipalBundle.labellingPrism_pushChain
        (P.continuous_comapEmbeddingMap inlMap IsOpenEmbedding.inl)
      (P.proj_comapEmbeddingMap inlMap IsOpenEmbedding.inl) f t.isLabelling t'.isLabelling _)
      (PrincipalBundle.labellingPrism_pushChain
        (P.continuous_comapEmbeddingMap inrMap IsOpenEmbedding.inr)
      (P.proj_comapEmbeddingMap inrMap IsOpenEmbedding.inr) f t.isLabelling t'.isLabelling _))
  simp only [PrincipalBundle.transitionFactor]
  rw [e₁, e₂, ← Circle.coe_mul, ← toMul_add]
  congr 2
  abel

variable [Finite G] {f : CircleCochain G (d + 1)}
  {X₀ : ClosedOrientedManifold d}

/-- A state takes one value at isomorphic bundles with corresponding choices. -/
theorem state_apply_comap (v : (twistedStateSpace X₀.orientation f).1)
    {Q Q' : PrincipalBundle G X₀.carrier} (φ : Q.Iso Q')
    (t : Q'.LineChoice d X₀.orientation) :
    v.1 Q.isoClass ⟨Q, rfl⟩ (t.comap φ) = v.1 Q'.isoClass ⟨Q', rfl⟩ t := by
  obtain ⟨_, hs⟩ := (stateSpaceEquivInvariantSections X₀.orientation f v).2
  exact congrArg (fun s : (Q'.transgressionLine X₀.orientation f).1 ↦ s.1 t) (hs Q Q' φ)

/-- The value of a state at a choice is that at a choice with the same data. -/
theorem state_line_mem (v : (twistedStateSpace X₀.orientation f).1)
    (Q : PrincipalBundle G X₀.carrier) :
    v.1 Q.isoClass ⟨Q, rfl⟩ ∈ (Q.transgressionLine X₀.orientation f).1 :=
  (stateSpaceEquivInvariantSections X₀.orientation f v).2.1 Q

theorem productState_mem (v : (twistedStateSpace M.orientation f).1)
    (w : (twistedStateSpace N.orientation f).1)
    (t t' : P.LineChoice d (M.disjointUnion N).orientation)
    (a : singularChains (M.disjointUnion N).carrier (d + 1))
    (ha : t'.cycle = t.cycle + singularBoundary (M.disjointUnion N).carrier d a) :
    v.1 _ ⟨leftBundle P, rfl⟩ (leftChoice t') * w.1 _ ⟨rightBundle P, rfl⟩ (rightChoice t') =
      P.transitionFactor f t t' a *
        (v.1 _ ⟨leftBundle P, rfl⟩ (leftChoice t) *
          w.1 _ ⟨rightBundle P, rfl⟩ (rightChoice t)) := by
  have hl : (leftChoice t').cycle =
      (leftChoice t).cycle + singularBoundary M.carrier d (leftPart a) :=
    (congrArg (fun c ↦ leftPart c) ha).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) rfl (singularBoundary_parts a).1.symm))
  have hr : (rightChoice t').cycle =
      (rightChoice t).cycle + singularBoundary N.carrier d (rightPart a) :=
    (congrArg (fun c ↦ rightPart c) ha).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) rfl (singularBoundary_parts a).2.symm))
  refine (congrArg₂ (· * ·) (state_line_mem v (leftBundle P) (leftChoice t) (leftChoice t')
    (leftPart a) hl) (state_line_mem w (rightBundle P) (rightChoice t) (rightChoice t')
    (rightPart a) hr)).trans ?_
  exact (mul_mul_mul_comm _ _ _ _).trans
    (congrArg (· * _) (transitionFactor_parts f t t' a).symm)

theorem productState_comap (v : (twistedStateSpace M.orientation f).1)
    (w : (twistedStateSpace N.orientation f).1)
    {P' : PrincipalBundle G (M.disjointUnion N).carrier} (φ : P.Iso P')
    (t : P'.LineChoice d (M.disjointUnion N).orientation) :
    v.1 _ ⟨leftBundle P, rfl⟩ (leftChoice (t.comap φ)) *
        w.1 _ ⟨rightBundle P, rfl⟩ (rightChoice (t.comap φ)) =
      v.1 _ ⟨leftBundle P', rfl⟩ (leftChoice t) * w.1 _ ⟨rightBundle P', rfl⟩ (rightChoice t) := by
  obtain ⟨φl, hl⟩ := PrincipalBundle.exists_iso_comapEmbedding P' inlMap IsOpenEmbedding.inl
    (Q := leftBundle P) (fun q ↦ φ (P.comapEmbeddingMap inlMap IsOpenEmbedding.inl q))
    (φ.toHomeomorph.continuous.comp (P.continuous_comapEmbeddingMap _ _))
    (fun g q ↦ φ.map_smul g _)
    (fun q ↦ (φ.proj_apply _).trans (P.proj_comapEmbeddingMap _ _ q))
  obtain ⟨φr, hr⟩ := PrincipalBundle.exists_iso_comapEmbedding P' inrMap IsOpenEmbedding.inr
    (Q := rightBundle P) (fun q ↦ φ (P.comapEmbeddingMap inrMap IsOpenEmbedding.inr q))
    (φ.toHomeomorph.continuous.comp (P.continuous_comapEmbeddingMap _ _))
    (fun g q ↦ φ.map_smul g _)
    (fun q ↦ (φ.proj_apply _).trans (P.proj_comapEmbeddingMap _ _ q))
  have el : leftChoice (t.comap φ) = (leftChoice t).comap φl :=
    PrincipalBundle.LineChoice.ext' (funext fun q ↦ congrArg t.label (hl q).symm) rfl
  have er : rightChoice (t.comap φ) = (rightChoice t).comap φr :=
    PrincipalBundle.LineChoice.ext' (funext fun q ↦ congrArg t.label (hr q).symm) rfl
  rw [el, er]
  exact congrArg₂ (· * ·) (state_apply_comap v φl _) (state_apply_comap w φr _)

/-- The product of a state of each part on the disjoint union: at a choice, the product of the
values at its two parts. -/
def productState (v : (twistedStateSpace M.orientation f).1)
    (w : (twistedStateSpace N.orientation f).1) :
    (twistedStateSpace (M.disjointUnion N).orientation f).1 :=
  (stateSpaceEquivInvariantSections (M.disjointUnion N).orientation f).symm
    ⟨fun P t ↦ v.1 _ ⟨leftBundle P, rfl⟩ (leftChoice t) *
        w.1 _ ⟨rightBundle P, rfl⟩ (rightChoice t),
      fun _ t t' a ha ↦ productState_mem v w t t' a ha,
      fun _ _ φ ↦ Subtype.ext (funext fun t ↦ productState_comap v w φ t)⟩

theorem productState_apply (v : (twistedStateSpace M.orientation f).1)
    (w : (twistedStateSpace N.orientation f).1)
    (t : P.LineChoice d (M.disjointUnion N).orientation) :
    (productState v w).1 P.isoClass ⟨P, rfl⟩ t = v.1 _ ⟨leftBundle P, rfl⟩ (leftChoice t) *
      w.1 _ ⟨rightBundle P, rfl⟩ (rightChoice t) :=
  rfl

/-- States with the same values at every bundle are equal. -/
theorem state_ext_isoClass {u u' : (twistedStateSpace X₀.orientation f).1}
    (h : ∀ (P : PrincipalBundle G X₀.carrier) (t : P.LineChoice d X₀.orientation),
      u.1 P.isoClass ⟨P, rfl⟩ t = u'.1 P.isoClass ⟨P, rfl⟩ t) : u = u' :=
  Subtype.ext (funext fun _ ↦ funext fun P ↦ funext fun t ↦
    ((congrFun (apply_isoClass u.1 P.2) t).symm.trans (h P.1 t)).trans
      (congrFun (apply_isoClass u'.1 P.2) t))

end FiniteGauge

end Canon

end
