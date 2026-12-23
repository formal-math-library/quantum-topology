import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood

/-!
# A slab and a collar that agree along the rim of a surface

Near its rim a surface has a slab and the boundary of the manifold a collar such that, up to a
height `depth`, the slab is a product along the collar and the level is kept by the projection.

## Main definitions

* `Canon.CutFrame`: the slab with the collar.

## Main results

* `Canon.exists_cutFrame_of_product`: a given product neighbourhood, scaled down, as slab.
* `Canon.IsSmoothTwoSidedSurface.nonempty_cutFrame`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A slab of half width three of a surface and a collar of the boundary along which, up to the
height `depth`, the slab is a product. -/
structure CutFrame (S : Set M) where
  /-- The collar. -/
  collar : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M
  /-- The projection of the collar. -/
  proj : M → M
  /-- The height in the collar. -/
  height : M → ℝ
  /-- The slab. -/
  slab : S × Ioo (-3 : ℝ) 3 → M
  /-- The signed height in the slab. -/
  level : M → ℝ
  /-- The projection of the slab. -/
  retr : M → M
  /-- The height up to which slab and collar agree. -/
  depth : ℝ
  /-- The collar is smooth and keeps the surface. -/
  isCollar : IsSurfaceCollar S collar proj height
  /-- The collar contains the boundary. -/
  boundary_subset : manifoldBoundary 3 M ⊆ range collar
  /-- The depth is positive. -/
  depth_pos : 0 < depth
  /-- The depth is inside the collar. -/
  depth_lt : depth < 1
  /-- The slab is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding slab
  /-- Its middle is the surface. -/
  slab_zero : ∀ s : S, slab (s, ⟨0, by norm_num⟩) = s
  /-- The level is the height in the slab. -/
  level_slab : ∀ p, level (slab p) = p.2
  /-- The projection of the slab forgets the height. -/
  retr_slab : ∀ p, retr (slab p) = p.1
  /-- The projection of the slab is continuous. -/
  continuousOn_retr : ContinuousOn retr (range slab)
  /-- The level is smooth. -/
  smooth_level : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ level (range slab)
  /-- The level has no critical point in the slab. -/
  regular : ∀ z ∈ range slab, ∃ v : EuclideanSpace ℝ (Fin 3),
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) level z v ≠ (0 : ℝ)
  /-- The slab meets the boundary over the rim. -/
  slab_mem_boundary : ∀ p, slab p ∈ manifoldBoundary 3 M ↔ (p.1 : M) ∈ manifoldBoundary 3 M
  /-- Up to the depth the slab is a product along the collar. -/
  collar_mem_slab : ∀ p, (p.2 : ℝ) ≤ depth → (collar p ∈ range slab ↔ (p.1 : M) ∈ range slab)
  /-- There the projection keeps the level. -/
  level_proj : ∀ p, (p.2 : ℝ) ≤ depth → (p.1 : M) ∈ range slab →
    ∀ᶠ z in 𝓝 (collar p), level (proj z) = level z

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A function that is a coordinate of a chart has no critical point there. -/
theorem exists_mfderiv_ne_zero_of_coordinate {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {f : M → ℝ} {i : Fin 3}
    (hef : ∀ y ∈ e.source, (e y).val i = f y) {x : M} (hx : x ∈ e.source) :
    ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := by
  have hd : e.MDifferentiable (𝓡∂ 3) (𝓡∂ 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  obtain ⟨v, hv⟩ := (hd.mfderiv_bijective hx).2 (EuclideanSpace.single i (1 : ℝ))
  have h := (((EuclideanSpace.proj (𝕜 := ℝ) i).hasMFDerivAt).comp x
    ((𝓡∂ 3).hasMFDerivAt.comp x ((hd.mdifferentiableAt hx).hasMFDerivAt))).congr_of_eventuallyEq
      (eventuallyEq_of_mem (e.open_source.mem_nhds hx) fun y hy => (hef y hy).symm)
  refine ⟨v, fun h0 => ?_⟩
  rw [h.mfderiv] at h0
  replace h0 : EuclideanSpace.proj (𝕜 := ℝ) i (mfderiv (𝓡∂ 3) (𝓡∂ 3) e x v) = 0 := h0
  rw [hv] at h0
  simp at h0

/-- A product neighbourhood of a smooth two-sided surface in a compact manifold gives, scaled
down, a slab that agrees with a collar. -/
theorem exists_cutFrame_of_product [T2Space M] [CompactSpace M] {S U : Set M} {f : M → ℝ}
    (hScl : IsClosed S) (hU : IsOpen U) (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hSf : S = {x ∈ U | f x = 0})
    (hreg : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ))
    {ε : ℝ} {r : M → M} {k : S × Ioo (-1 : ℝ) 1 → M} (hε : 0 < ε) (hk : IsOpenEmbedding k)
    (hkU : range k ⊆ U) (hr : ContinuousOn r (range k))
    (hrk : ∀ s t, r (k (s, t)) = s ∧ f (k (s, t)) = ε * t)
    (hk0 : ∀ s : S, k (s, ⟨0, by norm_num⟩) = s)
    (hkb : ∀ s t, k (s, t) ∈ (𝓡∂ 3).boundary M ↔ (s : M) ∈ (𝓡∂ 3).boundary M) :
    ∃ (D : CutFrame S) (d : ℝ), 0 < d ∧ d ≤ 1 / 3 ∧ ∀ s (t : Ioo (-3 : ℝ) 3)
      (h : d * t ∈ Ioo (-1 : ℝ) 1), D.slab (s, t) = k (s, ⟨d * t, h⟩) := by
  obtain ⟨c, ρ, τ, W, hcol, hbc, hW, hSW, hWU, hfρ⟩ :=
    IsSmoothTwoSidedSurface.exists_boundaryCollar hScl hU hf hSf hreg
  have hSk : S ⊆ range k := fun x hx => ⟨_, hk0 ⟨x, hx⟩⟩
  set R : Set M := ⋃ (e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M)
    (_ : ∀ y ∈ e.source, (e y).val 2 = f y), e.source
  have hR : IsOpen R :=
    isOpen_iUnion fun e => isOpen_iUnion fun _ => isOpen_iUnion fun _ => e.open_source
  have hSR : S ⊆ R := fun x hx => by
    obtain ⟨e, he, hxe, -, heq⟩ :=
      exists_levelChart hU hf (by rw [hSf] at hx; exact hx.1) (hreg x hx)
    exact mem_iUnion₂.2 ⟨e, he, mem_iUnion.2 ⟨heq, hxe⟩⟩
  have hco := hcol.isOpenEmbedding
  set P : Set (manifoldBoundary 3 M × Ico (0 : ℝ) 1) :=
    c ⁻¹' (W ∩ range k) ∩ (fun p => (p.1 : M)) ⁻¹' (W ∩ range k)
  have hP : IsOpen P := ((hW.inter hk.isOpen_range).preimage hco.continuous).inter
    ((hW.inter hk.isOpen_range).preimage (by fun_prop))
  have hbcl : IsClosed (manifoldBoundary 3 M) := by
    rw [manifoldBoundary_eq_boundary]
    exact (𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)
  have : CompactSpace (manifoldBoundary 3 M) := isCompact_iff_compactSpace.1 hbcl.isCompact
  have : CompactSpace S := isCompact_iff_compactSpace.1 hScl.isCompact
  set Z : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' S
  obtain ⟨V, J, -, hJ, hZV, h0J, hVJ⟩ := generalized_tube_lemma
    (hScl.preimage continuous_subtype_val : IsClosed Z).isCompact
    (isCompact_singleton (x := (⟨0, by simp⟩ : Ico (0 : ℝ) 1))) hP (by
      rintro ⟨a, t⟩ ⟨ha, rfl : t = _⟩
      have h1 : (a : M) ∈ W ∩ range k := ⟨hSW ⟨ha, a.2⟩, hSk ha⟩
      exact ⟨show c (a, _) ∈ W ∩ range k by rwa [hcol.apply_zero], h1⟩)
  obtain ⟨J', hJ', rfl⟩ := isOpen_induced_iff.1 hJ
  obtain ⟨η, hη, hηJ⟩ := Metric.isOpen_iff.1 hJ' 0 (h0J rfl)
  set T := min (η / 2) (1 / 2) with hT
  have hT0 : 0 < T := lt_min (half_pos hη) (by norm_num)
  have hTJ : ∀ t : Ico (0 : ℝ) 1, (t : ℝ) ≤ T → (t : ℝ) ∈ J' := fun t ht => hηJ <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
    linarith [min_le_left (η / 2) (1 / 2 : ℝ)]
  set Q : Set (manifoldBoundary 3 M × Ico (0 : ℝ) 1) := {p | (p.2 : ℝ) ≤ T} \ P
  have hQ : IsCompact Q := by
    refine IsCompact.diff ?_ hP
    have h : IsCompact {t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ T} := by
      refine Subtype.isCompact_iff.2 ?_
      convert isCompact_Icc (a := (0 : ℝ)) (b := T) using 1
      ext t
      exact ⟨fun ⟨u, hu, e⟩ => e ▸ ⟨u.2.1, hu⟩, fun ht =>
        ⟨⟨t, ht.1, ht.2.trans_lt ((min_le_right _ _).trans_lt (by norm_num))⟩, ht.2, rfl⟩⟩
    convert (isCompact_univ (X := manifoldBoundary 3 M)).prod h using 1
    ext p
    simp
  set O : Set M := (c '' Q ∪ (fun p => (p.1 : M)) '' Q)ᶜ ∩ R
  have hO : IsOpen O :=
    (((hQ.image hco.continuous).union (hQ.image (by fun_prop))).isClosed.isOpen_compl).inter hR
  have hSO : S ⊆ O := fun x hx => ⟨by
    have key : ∀ p : manifoldBoundary 3 M × Ico (0 : ℝ) 1, (p.1 : M) ∈ S → p ∉ Q := fun p hp hpQ =>
      hpQ.2 (hVJ (mk_mem_prod (hZV hp) (hTJ _ hpQ.1)))
    rintro (⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩)
    · exact key p ((hcol.mem_iff p).1 (hpx ▸ hx)) hp
    · exact key p (show (p.1 : M) ∈ S from (show (p.1 : M) = x from hpx) ▸ hx) hp, hSR hx⟩
  obtain ⟨_, I₀, -, hI₀, hu, h0I, hI⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1))) (hO.preimage hk.continuous)
    (by
      rintro ⟨s, t⟩ ⟨-, rfl : t = _⟩
      exact show k (s, _) ∈ O from (hk0 s).symm ▸ hSO s.2)
  obtain ⟨I', hI', rfl⟩ := isOpen_induced_iff.1 hI₀
  obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 hI' 0 (h0I rfl)
  set b := min δ 1
  have hb : 0 < b := lt_min hδ one_pos
  have hbmem : ∀ t : Ioo (-3 : ℝ) 3, |b / 3 * t| < b := fun t => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < b / 3), div_mul_eq_mul_div, div_lt_iff₀
      three_pos]
    exact mul_lt_mul_of_pos_left (abs_lt.2 t.2) hb
  let μ : Ioo (-3 : ℝ) 3 → Ioo (-1 : ℝ) 1 := fun t =>
    ⟨b / 3 * t, abs_lt.1 ((hbmem t).trans_le (min_le_right _ _))⟩
  have hμ : IsOpenEmbedding μ := .of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal
    ((Homeomorph.mulLeft₀ (b / 3) (by positivity)).isOpenEmbedding.comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal)
  let K : S × Ioo (-3 : ℝ) 3 → M := fun p => k (p.1, μ p.2)
  have hK : IsOpenEmbedding K := hk.comp (IsOpenEmbedding.id.prodMap hμ)
  have hKO : range K ⊆ O := by
    rintro _ ⟨⟨s, t⟩, rfl⟩
    refine hI (mk_mem_prod (hu (mem_univ s)) (hδI ?_))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (hbmem t).trans_le (min_le_left _ _)
  let g : M → ℝ := fun z => 3 / (ε * b) * f z
  have hgK : ∀ p, g (K p) = p.2 := fun p => by
    simp only [g, K, μ, (hrk _ _).2]
    field_simp
  have hrange : ∀ z ∈ range k, z ∈ range K ↔ |g z| < 3 := by
    rintro _ ⟨⟨s, t⟩, rfl⟩
    refine ⟨fun ⟨p, hp⟩ => hp ▸ (hgK p).symm ▸ abs_lt.2 p.2.2, fun h => ?_⟩
    have e : g (k (s, t)) = 3 / b * t := by
      simp only [g, (hrk s t).2]
      field_simp
    rw [e] at h
    refine ⟨(s, ⟨3 / b * t, abs_lt.1 h⟩), ?_⟩
    simp only [K, μ]
    congr 2
    ext
    show b / 3 * (3 / b * (t : ℝ)) = t
    field_simp
  have hKk : range K ⊆ range k := range_subset_iff.2 fun p => mem_range_self _
  have hg : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g U := contMDiffOn_const.mul hf
  have hcase : ∀ p : manifoldBoundary 3 M × Ico (0 : ℝ) 1, (p.2 : ℝ) ≤ T →
      p ∈ P ∨ c p ∉ range K ∧ (p.1 : M) ∉ range K := fun p hp => (em (p ∈ P)).imp id fun h =>
    ⟨fun hm => (hKO hm).1 (.inl ⟨p, ⟨hp, h⟩, rfl⟩), fun hm => (hKO hm).1 (.inr ⟨p, ⟨hp, h⟩, rfl⟩)⟩
  refine ⟨{
    collar := c
    proj := ρ
    height := τ
    slab := K
    level := g
    retr := r
    depth := T
    isCollar := hcol
    boundary_subset := hbc
    depth_pos := hT0
    depth_lt := (min_le_right _ _).trans_lt (by norm_num)
    isOpenEmbedding := hK
    slab_zero := fun s => by
      show k (s, μ _) = s
      rw [show μ ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ from Subtype.ext (mul_zero _), hk0]
    level_slab := hgK
    retr_slab := fun p => (hrk _ _).1
    continuousOn_retr := hr.mono hKk
    smooth_level := hg.mono (hKk.trans hkU)
    regular := fun z hz => ?_
    slab_mem_boundary := fun p => by
      show k (p.1, _) ∈ _ ↔ _
      simp only [manifoldBoundary_eq_boundary]
      exact hkb _ _
    collar_mem_slab := fun p hp => ?_
    level_proj := fun p hp hpK => ?_ }, b / 3, by positivity, ?_, fun _ _ _ => rfl⟩
  · obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 (hKO hz).2
    obtain ⟨heq, hze⟩ := mem_iUnion.1 hze
    obtain ⟨v, hv⟩ := exists_mfderiv_ne_zero_of_coordinate he heq hze
    refine ⟨v, ?_⟩
    show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ((3 / (ε * b)) • f) z v ≠ (0 : ℝ)
    rw [const_smul_mfderiv ((hf.contMDiffAt (hU.mem_nhds (hkU (hKk hz)))).mdifferentiableAt
      (by simp)) (3 / (ε * b))]
    show (3 / (ε * b) : ℝ) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f z v) ≠ (0 : ℝ)
    exact mul_ne_zero (by positivity) hv
  · rcases hcase p hp with ⟨⟨hpW, hpk⟩, -, hqk⟩ | ⟨h1, h2⟩
    · have : g (p.1 : M) = g (c p) := by
        simp only [g, ← hfρ _ ⟨mem_range_self p, hpW⟩, hcol.proj_apply]
      rw [hrange _ hpk, hrange _ hqk, this]
    · exact iff_of_false h1 h2
  · rcases hcase p hp with ⟨⟨hpW, -⟩, -⟩ | ⟨-, h2⟩
    · filter_upwards [hco.isOpen_range.mem_nhds (mem_range_self p), hW.mem_nhds hpW] with z hz hzW
      simp only [g, hfρ z ⟨hz, hzW⟩]
    · exact absurd hpK h2
  · linarith [min_le_right δ 1]

/-- A smooth two-sided surface in a compact manifold has a slab and a collar that agree. -/
theorem IsSmoothTwoSidedSurface.nonempty_cutFrame [T2Space M] [CompactSpace M] {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) : Nonempty (CutFrame S) := by
  obtain ⟨hScl, U, f, hU, hf, hSf, hreg⟩ := hS
  obtain ⟨ε, r, k, hε, hk, hkU, -, hr, hrk, hk0, hkb⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood hScl hU hf hSf hreg
  obtain ⟨D, -⟩ := exists_cutFrame_of_product hScl hU hf hSf hreg hε hk hkU hr.continuousOn hrk
    hk0 hkb
  exact ⟨D⟩

end Canon
