/-
Gluing two manifolds along a region of gauge at most one in their boundaries.
-/
import Canon.Lemmas.Topology.GluedSpaceCollar
import Canon.Lemmas.TopManifold.GlueCobordism
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.GaugeFold

/-!
# Gluing along a compact region of the boundaries

Let `j₁`, `j₂` embed an `n`-manifold `N` with a gauge into the boundaries of two compact
`(n + 1)`-manifolds.  Gluing these along the region `Y = {γ ≤ 1}` gives a compact manifold whose
boundary consists of the two boundaries without the open cores.  The seam has collars
`[0, ∞) × Y` in both pieces, obtained from collars of `N` by folding the corner, so that the
homology of the glued space is computed by the cover by the two thickened pieces.

## Main results

* `TopologicalFour.SolvableAlgebraic.RegionGluing.exists_seamCollar`: the collar of the seam.
* `TopologicalFour.SolvableAlgebraic.RegionGluing.isTopologicalManifold_glued`,
  `TopologicalFour.SolvableAlgebraic.RegionGluing.boundary_glued`,
  `TopologicalFour.SolvableAlgebraic.RegionGluing.connectedSpace_glued`: the glued manifold.
* `TopologicalFour.SolvableAlgebraic.RegionGluing.isOpenEmbedding_coreBicollar`: collars of the
  core in the two pieces make an open product neighbourhood of it in the glued manifold.
-/

open Set Function Topology TopManifold
open scoped NNReal

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- A space `Y` with a collar `[0, ∞) × Y` in a manifold `W` makes `ℝ × Y` a manifold, whose
boundary consists of the times over the points at which the collar runs in the boundary. -/
theorem halfSpace_chart_real_prod_of_collar {n : ℕ} [NeZero n] {Y W : Type*} [TopologicalSpace Y]
    [TopologicalSpace W] (hW : IsTopologicalManifold n W) {c : ℝ≥0 × Y → W}
    (hc : IsOpenEmbedding c) {P : Y → Prop} (hb : ∀ p, c p ∈ boundary n W ↔ p.1 = 0 ∨ P p.2)
    (s : ℝ) (y : Y) :
    (∃ Φ : OpenPartialHomeomorph (ℝ × Y) (EuclideanHalfSpace n), (s, y) ∈ Φ.source) ∧
      ((s, y) ∈ boundary n (ℝ × Y) ↔ P y) := by
  set U : Set (ℝ × Y) := Ioi (s - 1) ×ˢ univ with hUdef
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  let g : U → ℝ≥0 × Y := fun q =>
    (⟨q.1.1 - (s - 1), sub_nonneg.2 (le_of_lt q.2.1)⟩, q.1.2)
  have hι : IsEmbedding fun p : ℝ≥0 × Y => ((p.1 : ℝ), p.2) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  let T : ℝ × Y ≃ₜ ℝ × Y := (Homeomorph.subRight (s - 1)).prodCongr (Homeomorph.refl Y)
  have hT : IsOpenEmbedding fun q : U => T q.1 :=
    T.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal
  have hgc : Continuous g := by fun_prop
  have hg : IsOpenEmbedding g := by
    refine ⟨IsEmbedding.of_comp hgc hι.continuous hT.isEmbedding, ?_⟩
    have : range g = (fun p : ℝ≥0 × Y => ((p.1 : ℝ), p.2)) ⁻¹' range fun q : U => T q.1 := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q, rfl⟩
      · rintro ⟨q, hq⟩
        exact ⟨q, hι.injective hq⟩
    rw [this]
    exact hT.isOpen_range.preimage hι.continuous
  let u : U := ⟨(s, y), show s - 1 < s by linarith, trivial⟩
  refine ⟨(hW.of_isOpenEmbedding (hc.comp hg)).exists_halfSpace_chart_apply
    hU.isOpenEmbedding_subtypeVal u, ?_⟩
  rw [← mem_preimage (f := ((↑) : U → ℝ × Y)) (a := u), ← boundary_subtype_of_isOpen hU,
    ← mem_boundary_iff_of_isOpenEmbedding (hc.comp hg) u, comp_apply, hb]
  refine ⟨fun h => h.resolve_left fun h0 => ?_, Or.inr⟩
  have : s - (s - 1) = 0 := congrArg Subtype.val h0
  linarith

namespace RegionGluing

variable {n : ℕ} {N : Type*} [TopologicalSpace N] (Γ : GaugeScale N) {W W₁ W₂ : Type*}

/-- The restriction of a map of `N` to the region. -/
def seam (j : N → W) (p : Γ.region) : W := j p

/-- Two spaces glued along the regions given by `j₁` and `j₂`. -/
abbrev Glued (j₁ : N → W₁) (j₂ : N → W₂) := GluedSpace (seam Γ j₁) (seam Γ j₂)

/-- The seam of an injective map is injective. -/
theorem seam_injective {j : N → W} (hj : Injective j) : Injective (seam Γ j) :=
  fun _ _ h => Subtype.ext (hj h)

/-- The image of the seam map is the image of the region. -/
theorem range_seam (j : N → W) : range (seam Γ j) = j '' Γ.region :=
  (image_eq_range j Γ.region).symm

variable [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂]
  {j : N → W} {j₁ : N → W₁} {j₂ : N → W₂}

/-- A compact region is closed in a Hausdorff space. -/
theorem isClosedEmbedding_seam [T2Space W] (hY : IsCompact Γ.region) (hj : IsEmbedding j) :
    IsClosedEmbedding (seam Γ j) :=
  have := isCompact_iff_compactSpace.1 hY
  (hj.comp IsEmbedding.subtypeVal).continuous.isClosedEmbedding (seam_injective Γ hj.injective)

omit [TopologicalSpace W₁] [TopologicalSpace W₂] in
/-- The first piece and the second agree exactly on the regions. -/
theorem inl_eq_inr_iff (hj₁ : Injective j₁) (hj₂ : Injective j₂) {x : W₁} {y : W₂} :
    GluedSpace.inl (seam Γ j₁) (seam Γ j₂) x = GluedSpace.inr (seam Γ j₁) (seam Γ j₂) y ↔
      ∃ z, Γ.gauge z ≤ 1 ∧ j₁ z = x ∧ j₂ z = y := by
  refine (GluedSpace.inl_eq_inr_iff (seam_injective Γ hj₁) (seam_injective Γ hj₂)).trans ⟨?_, ?_⟩
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨z, z.2, rfl, rfl⟩
  · rintro ⟨z, hz, rfl, rfl⟩
    exact ⟨⟨z, hz⟩, rfl, rfl⟩

/-- A point of the region lies outside the image of the core exactly on the rim. -/
theorem seam_mem_boundary_diff_iff (hj : Injective j) [NeZero n]
    (hs : range j ⊆ boundary n W) (p : Γ.region) :
    seam Γ j p ∈ boundary n W \ j '' Γ.core ↔ Γ.gauge p = 1 := by
  rw [seam, mem_sdiff, hj.mem_set_image]
  exact ⟨fun h => le_antisymm p.2 (not_lt.1 h.2),
    fun h => ⟨hs (mem_range_self _), fun hlt => (show Γ.gauge p < 1 from hlt).ne h⟩⟩

/-- A region in the boundary of a compact manifold has a collar; it meets the boundary in its
bottom and its side. -/
theorem exists_seamCollar [CompactSpace W] (hW : IsTopologicalManifold (n + 1) W)
    (hN : ∀ x : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), x ∈ φ.source)
    (hj : IsEmbedding j) (hs : range j ⊆ boundary (n + 1) W) :
    ∃ c : C(ℝ≥0 × Γ.region, W), IsOpenEmbedding c ∧ (∀ p, c (0, p) = seam Γ j p) ∧
      ∀ p, c p ∈ boundary (n + 1) W ↔ p.1 = 0 ∨ Γ.gauge p.2 = 1 := by
  obtain ⟨c, hc, hc0, hcb⟩ := exists_collar_of_isEmbedding hW hN hj hs
  refine ⟨c.comp (Γ.fold : C(_, _)), hc.comp Γ.fold.isOpenEmbedding, fun p => ?_, fun p => ?_⟩
  · show c (Γ.fold (0, p)) = _
    rw [Γ.fold_zero, hc0]
    rfl
  · show c (Γ.fold p) ∈ _ ↔ _
    rw [← Γ.fold_fst_eq_zero_iff]
    refine ⟨hcb _, fun h => ?_⟩
    rw [show Γ.fold p = (0, (Γ.fold p).2) from Prod.ext h rfl, hc0]
    exact hs (mem_range_self _)

variable [CompactSpace W₁] [CompactSpace W₂]
  (hN : ∀ x : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), x ∈ φ.source)
  (hY : IsCompact Γ.region)
  (hW₁ : IsTopologicalManifold (n + 1) W₁) (hj₁ : IsEmbedding j₁)
  (hs₁ : range j₁ ⊆ boundary (n + 1) W₁)
  (hW₂ : IsTopologicalManifold (n + 1) W₂) (hj₂ : IsEmbedding j₂)
  (hs₂ : range j₂ ⊆ boundary (n + 1) W₂)

include hY hW₁ hj₁ hW₂ hj₂

/-- The glued space is Hausdorff. -/
theorem t2Space_glued : T2Space (Glued Γ j₁ j₂) :=
  have := hW₁.t2Space
  have := hW₂.t2Space
  GluedSpace.t2Space (isClosedEmbedding_seam Γ hY hj₁) (isClosedEmbedding_seam Γ hY hj₂)

include hN hs₁ hs₂

private theorem isTopologicalManifold_and_boundary :
    IsTopologicalManifold (n + 1) (Glued Γ j₁ j₂) ∧ boundary (n + 1) (Glued Γ j₁ j₂) =
      GluedSpace.inl (seam Γ j₁) (seam Γ j₂) '' (boundary (n + 1) W₁ \ j₁ '' Γ.core) ∪
        GluedSpace.inr (seam Γ j₁) (seam Γ j₂) '' (boundary (n + 1) W₂ \ j₂ '' Γ.core) := by
  have := hW₁.t2Space
  have := hW₂.t2Space
  have ha := isClosedEmbedding_seam Γ hY hj₁
  have hb := isClosedEmbedding_seam Γ hY hj₂
  have := t2Space_glued Γ hY hW₁ hj₁ hW₂ hj₂
  obtain ⟨c₁, hc₁, h₁, hb₁⟩ := exists_seamCollar Γ hW₁ hN hj₁ hs₁
  obtain ⟨c₂, hc₂, h₂, hb₂⟩ := exists_seamCollar Γ hW₂ hN hj₂ hs₂
  have eA := GluedSpace.isOpenEmbedding_inl_compl ha hb
  have eB := GluedSpace.isOpenEmbedding_inr_compl ha hb
  have eC := GluedSpace.isOpenEmbedding_bicollar ha.injective hb.injective hc₁ hc₂ h₁ h₂
  have hA := hW₁.of_isOpen ha.isClosed_range.isOpen_compl
  have hB := hW₂.of_isOpen hb.isClosed_range.isOpen_compl
  have hC := halfSpace_chart_real_prod_of_collar hW₁ hc₁ (P := fun p => Γ.gauge p = 1) hb₁
  refine ⟨isTopologicalManifold_of_compactSpace fun x => ?_, ?_⟩
  · rcases GluedSpace.exists_eq_inl_compl_or_bicollar_or_inr_compl (c₂ := c₂) h₁ x with
      ⟨v, rfl⟩ | ⟨⟨s, y⟩, rfl⟩ | ⟨v, rfl⟩
    · exact hA.exists_halfSpace_chart_apply eA v
    · have : Nonempty (ℝ × Γ.region) := ⟨(s, y)⟩
      obtain ⟨Φ, hΦ⟩ := (hC s y).1
      refine ⟨(eC.toOpenPartialHomeomorph _).symm.trans Φ, ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨by simp, ?_⟩
      rw [mem_preimage, eC.toOpenPartialHomeomorph_left_inv]
      exact hΦ
    · exact hB.exists_halfSpace_chart_apply eB v
  ext x
  rcases GluedSpace.exists_eq_inl_compl_or_bicollar_or_inr_compl (c₂ := c₂) h₁ x with
    ⟨v, rfl⟩ | ⟨⟨s, y⟩, rfl⟩ | ⟨v, rfl⟩
  · refine (mem_boundary_iff_of_isOpenEmbedding eA v).trans ?_
    rw [boundary_subtype_of_isOpen ha.isClosed_range.isOpen_compl]
    constructor
    · refine fun hv => Or.inl ⟨v, ⟨hv, ?_⟩, rfl⟩
      rintro ⟨z, hz, hzv⟩
      exact v.2 ((range_seam Γ j₁).superset ⟨z, Γ.core_subset_region hz, hzv⟩)
    · rintro (⟨z, hz, hzv⟩ | ⟨z, hz, hzv⟩)
      · rw [mem_preimage, ← GluedSpace.inl_injective ha.injective hb.injective hzv]
        exact hz.1
      · obtain ⟨y, hy, -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 hzv.symm
        exact absurd ⟨y, hy.symm⟩ v.2
  · refine (mem_boundary_iff_of_isOpenEmbedding eC (s, y)).trans ?_
    rw [(hC s y).2]
    constructor
    · intro hy
      by_cases hs0 : s ≤ 0
      · rw [GluedSpace.bicollar_of_nonpos hs0]
        refine Or.inl ⟨_, ⟨(hb₁ _).2 (Or.inr hy), ?_⟩, rfl⟩
        rintro ⟨z, hz, hzc⟩
        have hc : c₁ (0, ⟨z, Γ.core_subset_region hz⟩) = c₁ ((-s).toNNReal, y) :=
          (h₁ _).trans hzc
        have hyz := congrArg (fun q => Γ.gauge q.2) (hc₁.injective hc)
        exact (show Γ.gauge z < 1 from hz).ne (hyz.trans hy)
      · rw [GluedSpace.bicollar_of_nonneg h₁ h₂ (not_le.1 hs0).le]
        refine Or.inr ⟨_, ⟨(hb₂ _).2 (Or.inr hy), ?_⟩, rfl⟩
        rintro ⟨z, hz, hzc⟩
        have hc : c₂ (0, ⟨z, Γ.core_subset_region hz⟩) = c₂ (s.toNNReal, y) :=
          (h₂ _).trans hzc
        have hyz := congrArg (fun q => Γ.gauge q.2) (hc₂.injective hc)
        exact (show Γ.gauge z < 1 from hz).ne (hyz.trans hy)
    · rintro (⟨z, hz, hzv⟩ | ⟨z, hz, hzv⟩)
      · obtain ⟨hs0, rfl⟩ :=
          (GluedSpace.inl_eq_bicollar_iff ha.injective hb.injective hc₂.injective h₂).1 hzv
        refine ((hb₁ _).1 hz.1).elim (fun h0 => ?_) id
        rw [show ((-s).toNNReal, y) = (0, y) from Prod.ext h0 rfl, h₁] at hz
        exact (seam_mem_boundary_diff_iff Γ hj₁.injective hs₁ y).1 hz
      · obtain ⟨hs0, rfl⟩ :=
          (GluedSpace.inr_eq_bicollar_iff ha.injective hb.injective hc₁.injective h₁ h₂).1 hzv
        refine ((hb₂ _).1 hz.1).elim (fun h0 => ?_) id
        rw [show (s.toNNReal, y) = (0, y) from Prod.ext h0 rfl, h₂] at hz
        exact (seam_mem_boundary_diff_iff Γ hj₂.injective hs₂ y).1 hz
  · refine (mem_boundary_iff_of_isOpenEmbedding eB v).trans ?_
    rw [boundary_subtype_of_isOpen hb.isClosed_range.isOpen_compl]
    constructor
    · refine fun hv => Or.inr ⟨v, ⟨hv, ?_⟩, rfl⟩
      rintro ⟨z, hz, hzv⟩
      exact v.2 ((range_seam Γ j₂).superset ⟨z, Γ.core_subset_region hz, hzv⟩)
    · rintro (⟨z, hz, hzv⟩ | ⟨z, hz, hzv⟩)
      · obtain ⟨y, -, hy⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 hzv
        exact absurd ⟨y, hy.symm⟩ v.2
      · rw [mem_preimage, ← GluedSpace.inr_injective ha.injective hb.injective hzv]
        exact hz.1

/-- Gluing along regions in the boundaries gives a manifold. -/
theorem isTopologicalManifold_glued : IsTopologicalManifold (n + 1) (Glued Γ j₁ j₂) :=
  (isTopologicalManifold_and_boundary Γ hN hY hW₁ hj₁ hs₁ hW₂ hj₂ hs₂).1

/-- The boundary of the glued manifold consists of the boundaries of the two pieces without the
cores of the regions. -/
theorem boundary_glued : boundary (n + 1) (Glued Γ j₁ j₂) =
    GluedSpace.inl (seam Γ j₁) (seam Γ j₂) '' (boundary (n + 1) W₁ \ j₁ '' Γ.core) ∪
      GluedSpace.inr (seam Γ j₁) (seam Γ j₂) '' (boundary (n + 1) W₂ \ j₂ '' Γ.core) :=
  (isTopologicalManifold_and_boundary Γ hN hY hW₁ hj₁ hs₁ hW₂ hj₂ hs₂).2

omit hN hY hW₁ hW₂ hj₁ hj₂ hs₁ hs₂

omit [CompactSpace W₁] [CompactSpace W₂] in
/-- Two connected spaces glued along a non-empty region form a connected space. -/
theorem connectedSpace_glued [ConnectedSpace W₁] [ConnectedSpace W₂] (p : Γ.region) :
    ConnectedSpace (Glued Γ j₁ j₂) := by
  have hu : range (GluedSpace.inl (seam Γ j₁) (seam Γ j₂)) ∪
      range (GluedSpace.inr (seam Γ j₁) (seam Γ j₂)) = univ :=
    eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).imp
      (fun ⟨p, hp⟩ => ⟨p, hp.symm⟩) fun ⟨q, hq⟩ => ⟨q, hq.symm⟩
  rw [connectedSpace_iff_univ, ← hu]
  exact IsConnected.union ⟨_, mem_range_self (seam Γ j₁ p), seam Γ j₂ p,
    (GluedSpace.inl_seam p).symm⟩ (isConnected_range GluedSpace.continuous_inl)
    (isConnected_range GluedSpace.continuous_inr)

/-- The two-sided collar of the core made of one-sided collars in the two pieces. -/
def coreBicollar (j₁ : N → W₁) (j₂ : N → W₂) (d₁ : ℝ≥0 × Γ.core → W₁) (d₂ : ℝ≥0 × Γ.core → W₂)
    (p : ℝ × Γ.core) : Glued Γ j₁ j₂ :=
  if p.1 ≤ 0 then GluedSpace.inl _ _ (d₁ ((-p.1).toNNReal, p.2))
  else GluedSpace.inr _ _ (d₂ (p.1.toNNReal, p.2))

omit [CompactSpace W₁] [CompactSpace W₂] in
/-- **A product neighbourhood of the core.**  Collars of the core in the two pieces that leave
the boundaries at once fit to an open embedding of `ℝ × {γ < 1}` in the glued space. -/
theorem isOpenEmbedding_coreBicollar [NeZero n] (hj₁ : Injective j₁) (hj₂ : Injective j₂)
    (hs₁ : range j₁ ⊆ boundary n W₁) (hs₂ : range j₂ ⊆ boundary n W₂)
    {d₁ : ℝ≥0 × Γ.core → W₁} {d₂ : ℝ≥0 × Γ.core → W₂} (hd₁ : IsOpenEmbedding d₁)
    (hd₂ : IsOpenEmbedding d₂) (h₁ : ∀ x, d₁ (0, x) = j₁ x) (h₂ : ∀ x, d₂ (0, x) = j₂ x)
    (hb₁ : ∀ p, d₁ p ∈ boundary n W₁ → p.1 = 0) (hb₂ : ∀ p, d₂ p ∈ boundary n W₂ → p.1 = 0) :
    IsOpenEmbedding (coreBicollar Γ j₁ j₂ d₁ d₂) := by
  set φ := coreBicollar Γ j₁ j₂ d₁ d₂
  have ha := seam_injective Γ hj₁
  have hb := seam_injective Γ hj₂
  have h0 : ∀ x : Γ.core, GluedSpace.inl (seam Γ j₁) (seam Γ j₂) (d₁ (0, x)) =
      GluedSpace.inr _ _ (d₂ (0, x)) := fun x => by
    rw [h₁, h₂]
    exact GluedSpace.inl_seam (⟨x, Γ.core_subset_region x.2⟩ : Γ.region)
  have hn : ∀ s x, 0 ≤ s → φ (s, x) = GluedSpace.inr _ _ (d₂ (s.toNNReal, x)) := by
    intro s x hs
    rcases hs.eq_or_lt with rfl | hs
    · simp [φ, coreBicollar, h0]
    · simp [φ, coreBicollar, not_le.2 hs]
  have hp : ∀ s x, s ≤ 0 → φ (s, x) = GluedSpace.inl _ _ (d₁ ((-s).toNNReal, x)) :=
    fun s x hs => by simp [φ, coreBicollar, hs]
  have hl : ∀ a s x, GluedSpace.inl _ _ a = φ (s, x) ↔ s ≤ 0 ∧ a = d₁ ((-s).toNNReal, x) := by
    intro a s x
    refine ⟨fun h => ?_, fun ⟨hs, e⟩ => by rw [hp s x hs, e]⟩
    rcases le_or_gt s 0 with hs | hs
    · rw [hp s x hs] at h
      exact ⟨hs, GluedSpace.inl_injective ha hb h⟩
    · rw [hn s x hs.le] at h
      obtain ⟨z, -, hz⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 h
      have := hb₂ _ (hz.symm ▸ (hs₂ (mem_range_self _) : seam Γ j₂ z ∈ boundary n W₂))
      exact absurd (Real.toNNReal_eq_zero.1 this) (not_le.2 hs)
  have hr : ∀ b s x, GluedSpace.inr _ _ b = φ (s, x) ↔ 0 ≤ s ∧ b = d₂ (s.toNNReal, x) := by
    intro b s x
    refine ⟨fun h => ?_, fun ⟨hs, e⟩ => by rw [hn s x hs, e]⟩
    rcases le_or_gt 0 s with hs | hs
    · rw [hn s x hs] at h
      exact ⟨hs, GluedSpace.inr_injective ha hb h⟩
    · rw [hp s x hs.le] at h
      obtain ⟨z, hz, -⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 h.symm
      have := hb₁ _ (hz.symm ▸ (hs₁ (mem_range_self _) : seam Γ j₁ z ∈ boundary n W₁))
      exact absurd (Real.toNNReal_eq_zero.1 this) (by linarith)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ fun U hU => ?_
  · show Continuous (coreBicollar Γ j₁ j₂ d₁ d₂)
    unfold coreBicollar
    refine Continuous.if_le ?_ ?_ continuous_fst continuous_const fun p hp => ?_
    · exact GluedSpace.continuous_inl.comp
        (hd₁.continuous.comp ((continuous_real_toNNReal.comp continuous_fst.neg).prodMk
          continuous_snd))
    · exact GluedSpace.continuous_inr.comp
        (hd₂.continuous.comp ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd))
    · simp [hp, h0]
  · rintro ⟨s, x⟩ ⟨s', x'⟩ h
    rcases le_total s 0 with hs | hs
    · rw [hp s x hs] at h
      obtain ⟨hs', e⟩ := (hl _ _ _).1 h
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hd₁.injective e)
      have := (Real.toNNReal_eq_toNNReal_iff (by linarith) (by linarith)).1 e₁
      exact Prod.ext (by simpa using this) e₂
    · rw [hn s x hs] at h
      obtain ⟨hs', e⟩ := (hr _ _ _).1 h
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hd₂.injective e)
      exact Prod.ext ((Real.toNNReal_eq_toNNReal_iff hs hs').1 e₁) e₂
  · have e₁ : GluedSpace.inl (seam Γ j₁) (seam Γ j₂) ⁻¹' (φ '' U) =
        d₁ '' ((fun q : ℝ≥0 × Γ.core => ((-(q.1 : ℝ)), q.2)) ⁻¹' U) := by
      ext a
      constructor
      · rintro ⟨⟨s, x⟩, hU', h⟩
        obtain ⟨hs, rfl⟩ := (hl _ _ _).1 h.symm
        exact ⟨((-s).toNNReal, x), by simpa [hs] using hU', rfl⟩
      · rintro ⟨⟨t, x⟩, hU', rfl⟩
        exact ⟨(-(t : ℝ), x), hU', by rw [hp _ x (by simp)]; simp⟩
    have e₂ : GluedSpace.inr (seam Γ j₁) (seam Γ j₂) ⁻¹' (φ '' U) =
        d₂ '' ((fun q : ℝ≥0 × Γ.core => ((q.1 : ℝ), q.2)) ⁻¹' U) := by
      ext b
      constructor
      · rintro ⟨⟨s, x⟩, hU', h⟩
        obtain ⟨hs, rfl⟩ := (hr _ _ _).1 h.symm
        exact ⟨(s.toNNReal, x), by simpa [hs] using hU', rfl⟩
      · rintro ⟨⟨t, x⟩, hU', rfl⟩
        exact ⟨((t : ℝ), x), hU', by rw [hn _ x t.coe_nonneg]; simp⟩
    rw [GluedSpace.isOpen_iff, e₁, e₂]
    exact ⟨hd₁.isOpenMap _ (hU.preimage
      ((NNReal.continuous_coe.comp continuous_fst).neg.prodMk continuous_snd)),
      hd₂.isOpenMap _ (hU.preimage
        ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd))⟩

end RegionGluing

end TopologicalFour.SolvableAlgebraic
