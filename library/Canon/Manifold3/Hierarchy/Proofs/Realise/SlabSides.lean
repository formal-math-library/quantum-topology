/-
The two sides of a slab in a manifold pushed in along a collar.
-/
import Canon.Manifold3.Hierarchy.Proofs.Realise.AdaptedChart
import Canon.Manifold3.Hierarchy.Proofs.Realise.CutComplex
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutFunction

/-!
# The sides of a slab

The manifold pushed in by a small height of the collar is divided by the levels zero and two of
the slab.  Each of these sets is near every point an intersection of half spaces of a chart, each
side is the closure of its inner part, and a homeomorphism mapping the four sets into themselves
maps them onto themselves.

## Main results

* `NormalSurfaces.Haken.exists_sides_chart`, `NormalSurfaces.Haken.sides_invariant`,
  `NormalSurfaces.Haken.subset_closure_openUpper`.
-/

noncomputable section

open Set Filter Topology Metric Canon
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S : Set M} (D : CutFrame S) (ε : ℝ)

/-- The part of the manifold off the open collar of a height. -/
def pushedIn : Set M :=
  (D.collar '' {q | (q.2 : ℝ) < ε})ᶜ

/-- The closed collar of a height. -/
def collarPart : Set M :=
  D.collar '' {q | (q.2 : ℝ) ≤ ε}

/-- The points of the slab with levels in a set. -/
def levelSet (T : Set ℝ) : Set M :=
  D.slab '' {q | (q.2 : ℝ) ∈ T}

/-- The upper side: levels between zero and two. -/
def upperSide : Set M :=
  pushedIn D ε ∩ levelSet D (Icc 0 2)

/-- The lower side: all but the levels strictly between zero and two. -/
def lowerSide : Set M :=
  pushedIn D ε \ levelSet D (Ioo 0 2)

/-- The inner part of the upper side. -/
def openUpper : Set M :=
  levelSet D (Ioo 0 2) \ collarPart D ε

/-- The inner part of the lower side. -/
def openLower : Set M :=
  (levelSet D (Icc 0 2))ᶜ \ collarPart D ε

/-- The pushed-in manifold, the collar and the two sides. -/
def sideSets : Fin 4 → Set M :=
  ![pushedIn D ε, collarPart D ε, upperSide D ε, lowerSide D ε]

variable {D ε}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the slab has a level in a set if its level is in it. -/
theorem mem_levelSet_iff {T : Set ℝ} {z : M} :
    z ∈ levelSet D T ↔ z ∈ range D.slab ∧ D.level z ∈ T := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨mem_range_self q, (D.level_slab q).symm ▸ hq⟩
  · rintro ⟨⟨q, rfl⟩, hq⟩
    rw [D.level_slab] at hq
    exact ⟨q, hq, rfl⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the collar is in the pushed-in manifold from the height on. -/
theorem collar_mem_pushedIn_iff {q : manifoldBoundary 3 M × Ico (0 : ℝ) 1} :
    D.collar q ∈ pushedIn D ε ↔ ε ≤ q.2 := by
  simp only [pushedIn, mem_compl_iff, D.isCollar.isOpenEmbedding.injective.mem_set_image,
    mem_ofPred_eq, not_lt]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the collar is in the closed collar up to the height. -/
theorem collar_mem_collarPart_iff {q : manifoldBoundary 3 M × Ico (0 : ℝ) 1} :
    D.collar q ∈ collarPart D ε ↔ (q.2 : ℝ) ≤ ε := by
  simp only [collarPart, D.isCollar.isOpenEmbedding.injective.mem_set_image, mem_ofPred_eq]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Up to the depth the levels are constant along the collar. -/
theorem collar_mem_levelSet_iff {T : Set ℝ} {q : manifoldBoundary 3 M × Ico (0 : ℝ) 1}
    (hq : (q.2 : ℝ) ≤ D.depth) : D.collar q ∈ levelSet D T ↔ (q.1 : M) ∈ levelSet D T := by
  rw [mem_levelSet_iff, mem_levelSet_iff, D.collar_mem_slab q hq]
  refine and_congr_right fun h => ?_
  have := (D.level_proj q hq h).self_of_nhds
  rw [D.isCollar.proj_apply] at this
  rw [this]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- More levels give a larger set. -/
theorem levelSet_mono {T T' : Set ℝ} (h : T ⊆ T') : levelSet D T ⊆ levelSet D T' :=
  image_mono fun _ hq => h hq

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Open sets of levels give open sets. -/
theorem isOpen_levelSet {T : Set ℝ} (hT : IsOpen T) : IsOpen (levelSet D T) :=
  D.isOpenEmbedding.isOpenMap _ (hT.preimage (by fun_prop))

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The pushed-in manifold is closed. -/
theorem isClosed_pushedIn : IsClosed (pushedIn D ε) :=
  (D.isCollar.isOpenEmbedding.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The two sides make up the pushed-in manifold. -/
theorem upperSide_union_lowerSide : upperSide D ε ∪ lowerSide D ε = pushedIn D ε := by
  refine Subset.antisymm (union_subset inter_subset_left sdiff_subset) fun z hz => ?_
  by_cases h : z ∈ levelSet D (Ioo 0 2)
  · exact .inl ⟨hz, levelSet_mono Ioo_subset_Icc_self h⟩
  · exact .inr ⟨hz, h⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point off the closed collar is in the pushed-in manifold. -/
theorem compl_collarPart_subset : (collarPart D ε)ᶜ ⊆ pushedIn D ε :=
  compl_subset_compl.2 (image_mono fun q hq => le_of_lt (show (q.2 : ℝ) < ε from hq))

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The pushed-in manifold has no boundary point. -/
theorem isInteriorPoint_of_mem_pushedIn (hε : 0 < ε) {p : M} (hp : p ∈ pushedIn D ε) :
    (𝓡∂ 3).IsInteriorPoint p := by
  show p ∈ (𝓡∂ 3).interior M
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← manifoldBoundary_eq_boundary]
  intro hb
  exact hp ⟨(⟨p, hb⟩, ⟨0, by simp⟩), hε, D.isCollar.apply_zero _⟩

variable [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
/-- The levels of a closed interval in the slab form a compact set. -/
theorem isCompact_levelSet_Icc (hS : IsClosed S) {a b : ℝ} (ha : -3 < a) (hb : b < 3) :
    IsCompact (levelSet D (Icc a b)) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have h : IsCompact {t : Ioo (-3 : ℝ) 3 | (t : ℝ) ∈ Icc a b} := by
    refine Subtype.isCompact_iff.2 ?_
    convert isCompact_Icc (a := a) (b := b) using 1
    ext t
    exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu,
      fun ht => ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, ht, rfl⟩⟩
  refine IsCompact.image ?_ D.isOpenEmbedding.continuous
  convert (isCompact_univ (X := S)).prod h using 1
  ext q
  simp

/-- The closed collar is closed. -/
theorem isClosed_collarPart (hεd : ε < D.depth) : IsClosed (collarPart D ε) :=
  (D.isCompact_collar_le (hεd.trans D.depth_lt)).isClosed

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The upper side is closed. -/
theorem isClosed_upperSide (hS : IsClosed S) : IsClosed (upperSide D ε) :=
  isClosed_pushedIn.inter (isCompact_levelSet_Icc hS (by norm_num) (by norm_num)).isClosed

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The lower side is closed. -/
theorem isClosed_lowerSide : IsClosed (lowerSide D ε) :=
  isClosed_pushedIn.inter (isOpen_levelSet isOpen_Ioo).isClosed_compl

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A point of the collar at the height is approached from above. -/
theorem collar_mem_closure {W : Set M} {q : manifoldBoundary 3 M × Ico (0 : ℝ) 1}
    (hW : ∀ᶠ t in 𝓝[>] (q.2 : ℝ), ∀ ht : t ∈ Ico (0 : ℝ) 1, D.collar (q.1, ⟨t, ht⟩) ∈ W) :
    D.collar q ∈ closure W := by
  let c : ℝ → M := fun t => if ht : t ∈ Ico (0 : ℝ) 1 then D.collar (q.1, ⟨t, ht⟩) else D.collar q
  have hmem : ∀ᶠ t in 𝓝[>] (q.2 : ℝ), t ∈ Ico (0 : ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhdsGT q.2.2.2) fun t ht => ⟨q.2.2.1.trans ht.1.le, ht.2⟩
  have hc : Tendsto c (𝓝[>] (q.2 : ℝ)) (𝓝 (D.collar q)) := by
    have hcont : ContinuousWithinAt c (Ico (0 : ℝ) 1) q.2 := by
      refine ContinuousOn.continuousWithinAt (continuousOn_iff_continuous_domRestrict.2 ?_) q.2.2
      have : (Ico (0 : ℝ) 1).domRestrict c = fun t => D.collar (q.1, t) := funext fun t => by
        simp only [domRestrict_apply, c, dif_pos t.2]
      rw [this]
      exact D.isCollar.isOpenEmbedding.continuous.comp (by fun_prop)
    have hval : c q.2 = D.collar q := by simp only [c, dif_pos q.2.2]
    rw [← hval]
    exact hcont.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hmem))
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [hmem, hW] with t ht htW
  simp only [c, dif_pos ht]
  exact htW ht

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A set of the pushed-in manifold that is a union of lines of the collar is the closure of its
part off the closed collar. -/
theorem subset_closure_diff_collarPart (hεd : ε < D.depth) {W : Set M}
    (hW : W ⊆ pushedIn D ε)
    (hline : ∀ q : manifoldBoundary 3 M × Ico (0 : ℝ) 1, (q.2 : ℝ) = ε → D.collar q ∈ W →
      ∀ t : Ico (0 : ℝ) 1, ε < t → (t : ℝ) ≤ D.depth → D.collar (q.1, t) ∈ W) :
    W ⊆ closure (W \ collarPart D ε) := by
  intro z hz
  by_cases hc : z ∈ collarPart D ε
  · obtain ⟨q, hq, rfl⟩ := hc
    have hqε : (q.2 : ℝ) = ε := le_antisymm hq (collar_mem_pushedIn_iff.1 (hW hz))
    refine collar_mem_closure ?_
    filter_upwards [Ioo_mem_nhdsGT (hqε ▸ hεd)] with t ht ht'
    refine ⟨hline q hqε hz ⟨t, ht'⟩ (hqε ▸ ht.1) ht.2.le, ?_⟩
    rw [collar_mem_collarPart_iff, not_le]
    exact hqε ▸ ht.1
  · exact subset_closure ⟨hz, hc⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Off the closed collar a point of the slab is approached by points of nearby levels. -/
theorem slab_mem_closure {W : Set M} {q : S × Ioo (-3 : ℝ) 3} {σ : Filter ℝ} [σ.NeBot]
    (hσ : σ ≤ 𝓝 (q.2 : ℝ))
    (hW : ∀ᶠ t in σ, ∀ ht : t ∈ Ioo (-3 : ℝ) 3, D.slab (q.1, ⟨t, ht⟩) ∈ W) :
    D.slab q ∈ closure W := by
  let c : ℝ → M := fun t => if ht : t ∈ Ioo (-3 : ℝ) 3 then D.slab (q.1, ⟨t, ht⟩) else D.slab q
  have hmem : Ioo (-3 : ℝ) 3 ∈ 𝓝 (q.2 : ℝ) := isOpen_Ioo.mem_nhds q.2.2
  have hc : Tendsto c σ (𝓝 (D.slab q)) := by
    have hcont : ContinuousOn c (Ioo (-3 : ℝ) 3) := by
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have : (Ioo (-3 : ℝ) 3).domRestrict c = fun t => D.slab (q.1, t) := funext fun t => by
        simp only [domRestrict_apply, c, dif_pos t.2]
      rw [this]
      exact D.isOpenEmbedding.continuous.comp (by fun_prop)
    have hval : c q.2 = D.slab q := by simp only [c, dif_pos q.2.2]
    rw [← hval]
    exact (hcont.continuousAt hmem).tendsto.mono_left hσ
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [hσ hmem, hW] with t ht htW
  simp only [c, dif_pos ht]
  exact htW ht

/-- The upper side is the closure of its inner part. -/
theorem subset_closure_openUpper (hεd : ε < D.depth) :
    upperSide D ε ⊆ closure (openUpper D ε) := by
  refine (subset_closure_diff_collarPart hεd inter_subset_left ?_).trans
    (closure_minimal (fun z hz => ?_) isClosed_closure)
  · rintro q hq ⟨-, hz⟩ t ht htd
    exact ⟨collar_mem_pushedIn_iff.2 ht.le, (collar_mem_levelSet_iff htd).2
      ((collar_mem_levelSet_iff (hq.le.trans hεd.le)).1 hz)⟩
  obtain ⟨⟨-, q, hq, rfl⟩, hqc⟩ := hz
  have hopen : ∀ᶠ t in 𝓝 (q.2 : ℝ), ∀ ht : t ∈ Ioo (-3 : ℝ) 3,
      D.slab (q.1, ⟨t, ht⟩) ∉ collarPart D ε := by
    have := (D.isOpenEmbedding.continuous.comp
      (show Continuous fun t : Ioo (-3 : ℝ) 3 => (q.1, t) by fun_prop)).continuousAt.eventually
        ((isClosed_collarPart hεd).isOpen_compl.mem_nhds (show D.slab (q.1, q.2) ∈ _ from hqc))
    rw [nhds_subtype, eventually_comap] at this
    filter_upwards [this] with t ht ht'
    exact ht ⟨t, ht'⟩ rfl
  obtain ⟨h0, h2⟩ : 0 ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 2 := hq
  rcases h0.eq_or_lt with e | h0'
  · refine slab_mem_closure (σ := 𝓝[>] (q.2 : ℝ)) nhdsWithin_le_nhds ?_
    filter_upwards [hopen.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT (show (q.2 : ℝ) < 2 by linarith)] with t ht htI ht'
    exact ⟨⟨_, ⟨e ▸ htI.1, htI.2⟩, rfl⟩, ht ht'⟩
  · refine slab_mem_closure (σ := 𝓝[<] (q.2 : ℝ)) nhdsWithin_le_nhds ?_
    filter_upwards [hopen.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT h0'] with t ht htI ht'
    exact ⟨⟨_, ⟨htI.1, htI.2.trans_le h2⟩, rfl⟩, ht ht'⟩

/-- The lower side is the closure of its inner part. -/
theorem subset_closure_openLower (hεd : ε < D.depth) :
    lowerSide D ε ⊆ closure (openLower D ε) := by
  refine (subset_closure_diff_collarPart hεd sdiff_subset ?_).trans
    (closure_minimal (fun z hz => ?_) isClosed_closure)
  · rintro q hq ⟨-, hz⟩ t ht htd
    exact ⟨collar_mem_pushedIn_iff.2 ht.le, fun h => hz ((collar_mem_levelSet_iff (q := q)
      (hq.le.trans hεd.le)).2 ((collar_mem_levelSet_iff (q := (q.1, t)) htd).1 h))⟩
  obtain ⟨⟨-, hnot⟩, hzc⟩ := hz
  by_cases hz02 : z ∈ levelSet D (Icc 0 2)
  swap
  · exact subset_closure ⟨hz02, hzc⟩
  obtain ⟨q, hq, rfl⟩ := hz02
  have hopen : ∀ᶠ t in 𝓝 (q.2 : ℝ), ∀ ht : t ∈ Ioo (-3 : ℝ) 3,
      D.slab (q.1, ⟨t, ht⟩) ∉ collarPart D ε := by
    have := (D.isOpenEmbedding.continuous.comp
      (show Continuous fun t : Ioo (-3 : ℝ) 3 => (q.1, t) by fun_prop)).continuousAt.eventually
        ((isClosed_collarPart hεd).isOpen_compl.mem_nhds (show D.slab (q.1, q.2) ∈ _ from hzc))
    rw [nhds_subtype, eventually_comap] at this
    filter_upwards [this] with t ht ht'
    exact ht ⟨t, ht'⟩ rfl
  have hout : ∀ t (ht' : t ∈ Ioo (-3 : ℝ) 3), t ∉ Icc (0 : ℝ) 2 →
      D.slab (q.1, ⟨t, ht'⟩) ∉ levelSet D (Icc 0 2) := fun t ht' hI h => by
    have := (mem_levelSet_iff.1 h).2
    rw [D.level_slab] at this
    exact hI this
  obtain ⟨h0, h2⟩ : 0 ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 2 := hq
  rcases h0.eq_or_lt with e | h0'
  · refine slab_mem_closure (σ := 𝓝[<] (q.2 : ℝ)) nhdsWithin_le_nhds ?_
    filter_upwards [hopen.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htI ht'
    exact ⟨hout t ht' fun h => not_le.2 (show t < (q.2 : ℝ) from htI) (e ▸ h.1), ht ht'⟩
  · have e : (q.2 : ℝ) = 2 :=
      h2.eq_or_lt.resolve_right fun h => hnot ⟨q, ⟨h0', h⟩, rfl⟩
    refine slab_mem_closure (σ := 𝓝[>] (q.2 : ℝ)) nhdsWithin_le_nhds ?_
    filter_upwards [hopen.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htI ht'
    exact ⟨hout t ht' fun h => not_le.2 (show (q.2 : ℝ) < t from htI) (e.symm ▸ h.2), ht ht'⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The surface in the pushed-in manifold is the closure of its part off the closed collar. -/
theorem subset_closure_surface (hεd : ε < D.depth) :
    S ∩ pushedIn D ε ⊆ closure (S \ collarPart D ε) :=
  (subset_closure_diff_collarPart hεd inter_subset_right fun q _ hz _ ht _ =>
    ⟨(D.isCollar.mem_iff _).2 ((D.isCollar.mem_iff q).1 hz.1), collar_mem_pushedIn_iff.2 ht.le⟩
    ).trans (closure_mono fun _ hz => ⟨hz.1.1, hz.2⟩)

/-- A homeomorphism mapping the four sets into themselves maps them onto themselves. -/
theorem sides_invariant (hε : 0 < ε) (hεd : ε < D.depth) (hS : IsClosed S) (Ψ : M ≃ₜ M)
    (hΨ : ∀ i, MapsTo Ψ (sideSets D ε i) (sideSets D ε i)) (i : Fin 4) (p : M)
    (hp : Ψ p ∈ sideSets D ε i) : p ∈ sideSets D ε i := by
  have hX : MapsTo Ψ (pushedIn D ε) (pushedIn D ε) := hΨ 0
  have hY : MapsTo Ψ (collarPart D ε) (collarPart D ε) := hΨ 1
  have hint : ∀ {A : Set M}, MapsTo Ψ A A → ∀ x ∈ interior A, Ψ x ∈ interior A := fun hA x hx =>
    interior_maximal (image_subset_iff.2 fun y hy => hA (interior_subset hy))
      (Ψ.isOpenMap _ isOpen_interior) (mem_image_of_mem Ψ hx)
  have hY' : interior (collarPart D ε) = (pushedIn D ε)ᶜ := by
    rw [pushedIn, compl_compl]
    refine Subset.antisymm (fun z hz => ?_) (interior_maximal
      (image_mono fun q hq => le_of_lt (show (q.2 : ℝ) < ε from hq))
      (D.isCollar.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)))
    by_contra hlt
    have hzW : z ∈ closure (pushedIn D ε \ collarPart D ε) :=
      subset_closure_diff_collarPart hεd subset_rfl
        (fun q _ _ t ht _ => collar_mem_pushedIn_iff.2 ht.le) hlt
    obtain ⟨y, hy, -, hy'⟩ := mem_closure_iff.1 hzW _ isOpen_interior hz
    exact hy' (interior_subset hy)
  have hX' : interior (pushedIn D ε) = (collarPart D ε)ᶜ := by
    refine Subset.antisymm (fun z hz hzc => ?_)
      (interior_maximal compl_collarPart_subset (isClosed_collarPart hεd).isOpen_compl)
    obtain ⟨q, hq, rfl⟩ := hzc
    have hqε : (q.2 : ℝ) = ε :=
      le_antisymm hq (collar_mem_pushedIn_iff.1 (interior_subset hz))
    have hev := (D.isCollar.isOpenEmbedding.continuous.comp
      (show Continuous fun t : Ico (0 : ℝ) 1 => (q.1, t) by fun_prop)).continuousAt.eventually
        (isOpen_interior.mem_nhds (show D.collar (q.1, q.2) ∈ interior (pushedIn D ε) from hz))
    rw [nhds_subtype, eventually_comap] at hev
    obtain ⟨t, ht, ht0, htε⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < q.2 by linarith))).exists
    exact (collar_mem_pushedIn_iff.1 (interior_subset
      (ht ⟨t, ht0.le, htε.trans q.2.2.2⟩ rfl))).not_gt (hqε ▸ htε)
  have hXinv : ∀ x, Ψ x ∈ pushedIn D ε → x ∈ pushedIn D ε := fun x hx => by
    by_contra hno
    have := hint hY x (hY'.symm ▸ hno)
    rw [hY'] at this
    exact this hx
  -- a side
  have hside : ∀ {F G U : Set M}, IsClosed F → MapsTo Ψ G G → F ∪ G = pushedIn D ε →
      U ⊆ pushedIn D ε → Disjoint U G → F ⊆ closure U → ∀ x, Ψ x ∈ F → x ∈ F := by
    intro F G U hF hG hFG hU hUG hFU x hx
    by_contra hno
    have hO : IsOpen (Ψ '' Fᶜ) := Ψ.isOpenMap _ hF.isOpen_compl
    obtain ⟨y, ⟨w, hw, rfl⟩, hyU⟩ := mem_closure_iff.1 (hFU hx) _ hO (mem_image_of_mem Ψ hno)
    have hwG : w ∈ G := (hFG.symm.subset (hXinv w (hU hyU))).resolve_left hw
    exact disjoint_left.1 hUG hyU (hG hwG)
  fin_cases i
  · exact hXinv p hp
  · show p ∈ collarPart D ε
    by_contra hno
    have := hint hX p (hX'.symm ▸ hno)
    rw [hX'] at this
    exact this hp
  · exact hside (isClosed_upperSide hS) (hΨ 3) upperSide_union_lowerSide
      (fun z hz => compl_collarPart_subset hz.2)
      (disjoint_left.2 fun z hz hz' => hz'.2 hz.1) (subset_closure_openUpper hεd) p hp
  · exact hside isClosed_lowerSide (hΨ 2) (by rw [union_comm]; exact upperSide_union_lowerSide)
      (fun z hz => compl_collarPart_subset hz.2)
      (disjoint_left.2 fun z hz hz' => hz.1 hz'.2) (subset_closure_openLower hεd) p hp

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [T2Space M] [CompactSpace M] in
/-- An intersection of two intersections of half spaces is one. -/
theorem halfSpaces_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set M}
    {f : M → E} {L : Finset (E →L[ℝ] ℝ)} {A B : Set M}
    (hA : Disjoint A U ∨ ∃ Λ ⊆ L, ∀ q ∈ U, q ∈ A ↔ ∀ ℓ ∈ Λ, 0 ≤ ℓ (f q))
    (hB : Disjoint B U ∨ ∃ Λ ⊆ L, ∀ q ∈ U, q ∈ B ↔ ∀ ℓ ∈ Λ, 0 ≤ ℓ (f q)) :
    Disjoint (A ∩ B) U ∨ ∃ Λ ⊆ L, ∀ q ∈ U, q ∈ A ∩ B ↔ ∀ ℓ ∈ Λ, 0 ≤ ℓ (f q) := by
  classical
  rcases hA with hA | ⟨ΛA, hΛA, hA⟩
  · exact .inl (hA.mono_left inter_subset_left)
  rcases hB with hB | ⟨ΛB, hΛB, hB⟩
  · exact .inl (hB.mono_left inter_subset_right)
  refine .inr ⟨ΛA ∪ ΛB, Finset.union_subset hΛA hΛB, fun q hq => ?_⟩
  simp [hA q hq, hB q hq, or_imp, forall_and]

/-- Near a point the height is below the depth on the closed collar, and the point is off it
otherwise. -/
theorem exists_collar_nhd (hεd : ε < D.depth) (p : M) :
    ∃ U, IsOpen U ∧ p ∈ U ∧
      (p ∈ collarPart D ε → U ⊆ range D.collar ∩ D.height ⁻¹' Iio D.depth) ∧
      (p ∉ collarPart D ε → U ⊆ (collarPart D ε)ᶜ) := by
  by_cases h : p ∈ collarPart D ε
  · refine ⟨_, D.isCollar.smooth_height.continuousOn.isOpen_inter_preimage
      D.isCollar.isOpenEmbedding.isOpen_range (isOpen_Iio (a := D.depth)),
      ⟨image_subset_range _ _ h, ?_⟩, fun _ => subset_rfl, fun h' => absurd h h'⟩
    obtain ⟨q, hq, rfl⟩ := h
    rw [mem_preimage, D.isCollar.height_apply]
    exact lt_of_le_of_lt hq hεd
  · exact ⟨_, (isClosed_collarPart hεd).isOpen_compl, h, fun h' => absurd h' h, fun _ => subset_rfl⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Near a point the level is near its value on the levels zero and two, and on one side of them
otherwise. -/
theorem exists_slab_nhd (hS : IsClosed S) (p : M) :
    ∃ U, IsOpen U ∧ p ∈ U ∧
      (p ∈ levelSet D {0, 2} →
        U ⊆ range D.slab ∩ D.level ⁻¹' Ioo (D.level p - 1) (D.level p + 1)) ∧
      (p ∉ levelSet D {0, 2} → U ⊆ levelSet D (Ioo 0 2) ∨ U ⊆ (levelSet D (Icc 0 2))ᶜ) := by
  by_cases h : p ∈ levelSet D {0, 2}
  · exact ⟨_, D.smooth_level.continuousOn.isOpen_inter_preimage D.isOpenEmbedding.isOpen_range
      (isOpen_Ioo (a := D.level p - 1) (b := D.level p + 1)),
      ⟨image_subset_range _ _ h, by linarith, by linarith⟩, fun _ => subset_rfl,
      fun h' => absurd h h'⟩
  by_cases h' : p ∈ levelSet D (Ioo 0 2)
  · exact ⟨_, isOpen_levelSet isOpen_Ioo, h', fun h'' => absurd h'' h, fun _ => .inl subset_rfl⟩
  refine ⟨_, (isCompact_levelSet_Icc hS (by norm_num) (by norm_num)).isClosed.isOpen_compl,
    fun hI => ?_, fun h'' => absurd h'' h, fun _ => .inr subset_rfl⟩
  obtain ⟨q, ⟨h0, h2⟩, rfl⟩ := hI
  rcases h0.eq_or_lt with e | h0'
  · exact h ⟨q, Or.inl e.symm, rfl⟩
  rcases h2.eq_or_lt with e | h2'
  exacts [h ⟨q, Or.inr e, rfl⟩, h' ⟨q, ⟨h0', h2'⟩, rfl⟩]

omit [T2Space M] [CompactSpace M] in
/-- The differentials of the height and the level take any two values where both are asked. -/
theorem exists_tangent_of_levels (hεd : ε < D.depth) (p : M) (a b : ℝ) :
    ∃ v, (p ∈ collarPart D ε → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height p v = a) ∧
      (p ∈ levelSet D {0, 2} → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level p v = b) := by
  let hh : Prop := p ∈ collarPart D ε
  let hl : Prop := p ∈ levelSet D {0, 2}
  let dh : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height p
  let dl : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level p
  show ∃ v, (hh → dh v = a) ∧ (hl → dl v = b)
  obtain ⟨u, hu⟩ : ∃ u, hl → dl u = b := by
    by_cases h : hl
    · obtain ⟨u, hu⟩ := D.regular p (image_subset_range _ _ h)
      have hu' : dl u ≠ 0 := hu
      exact ⟨(b / dl u) • u, fun _ => by rw [map_smul, smul_eq_mul, div_mul_cancel₀ b hu']⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  by_cases h : hh
  · obtain ⟨q, hq, hqp⟩ := id h
    obtain ⟨v, hv, hvh⟩ := D.exists_vertical (image_subset_range _ _ h)
    have hv' : dh v ≠ 0 := hvh
    refine ⟨u + ((a - dh u) / dh v) • v, fun _ => ?_, fun hll => ?_⟩
    · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv', add_sub_cancel]
    have hlev : dl v = 0 := by
      subst hqp
      have hqd : (q.2 : ℝ) ≤ D.depth := le_trans hq hεd.le
      have hqs := (D.collar_mem_slab q hqd).1 (image_subset_range _ _ hll)
      have hpr := ((D.isCollar.smooth_proj.contMDiffAt
        (D.isCollar.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self q))
          ).mdifferentiableAt (by simp)).hasMFDerivAt
      have hlp : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.proj (D.collar q)) := by
        rw [D.isCollar.proj_apply]
        exact (D.smooth_level.contMDiffAt (D.isOpenEmbedding.isOpen_range.mem_nhds hqs)
          ).mdifferentiableAt (by simp)
      show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.collar q) v = (0 : ℝ)
      rw [((hlp.hasMFDerivAt.comp _ hpr).congr_of_eventuallyEq
        (EventuallyEq.symm (D.level_proj q hqd hqs))).mfderiv]
      exact (congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.proj (D.collar q))) hv).trans
        (map_zero _)
    rw [map_add, map_smul, hlev, smul_zero, add_zero, hu hll]
  · exact ⟨u, fun h' => absurd h' h, hu⟩

/-- About each point of the pushed-in manifold there is a chart in which each of the four sets is
missed or is an intersection of half spaces. -/
theorem exists_sides_chart (hε : 0 < ε) (hεd : ε < D.depth) (hS : IsClosed S) {p : M}
    (hp : p ∈ pushedIn D ε) :
    ∃ φ : OpenPartialHomeomorph M (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ),
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ) ∞ φ
        φ.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ) (𝓡∂ 3) ∞ φ.symm
        φ.target ∧
      closedBall 0 3 ⊆ φ.target ∧ p ∈ φ.source ∧ φ p = 0 ∧
      ∃ L : Finset ((Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ) →L[ℝ] ℝ), ∀ i,
        Disjoint (sideSets D ε i) φ.source ∨
          ∃ Λ ⊆ L, ∀ q ∈ φ.source, q ∈ sideSets D ε i ↔ ∀ ℓ ∈ Λ, 0 ≤ ℓ (φ q) := by
  classical
  let hh : Prop := p ∈ collarPart D ε
  let hl : Prop := p ∈ levelSet D {0, 2}
  obtain ⟨Uh, hUho, hpUh, hUhC, hUhN⟩ := exists_collar_nhd hεd p
  obtain ⟨Ul, hUlo, hpUl, hUlC, hUlN⟩ := exists_slab_nhd (D := D) hS p
  let ι : Type := {j : Bool // (j = false ∧ hh) ∨ (j = true ∧ hl)}
  let f : ι → M → ℝ := fun j => if j.1 then D.level else D.height
  have hf : ∀ j, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (f j) (Uh ∩ Ul) := by
    rintro ⟨j, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact D.isCollar.smooth_height.mono fun z hz => (hUhC h hz.1).1
    · exact D.smooth_level.mono fun z hz => (hUlC h hz.2).1
  obtain ⟨φ, ℓ, hφ, hφ', hball, hps, hp0, hsub, -, hℓ⟩ := exists_linearChart (I := 𝓡∂ 3)
    (hUho.inter hUlo) hf ⟨hpUh, hpUl⟩ (isInteriorPoint_of_mem_pushedIn hε hp) fun w => by
      obtain ⟨v, h1, h2⟩ := exists_tangent_of_levels (D := D) hεd p
        (if h : hh then w ⟨false, .inl ⟨rfl, h⟩⟩ else 0)
        (if h : hl then w ⟨true, .inr ⟨rfl, h⟩⟩ else 0)
      refine ⟨v, ?_⟩
      rintro ⟨j, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
      · exact (h1 h).trans (dif_pos h)
      · exact (h2 h).trans (dif_pos h)
  have hin : ∀ q ∈ φ.source, q ∈ Uh ∧ q ∈ Ul := fun q hq => hsub hq
  let g : ι → (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ) →L[ℝ] ℝ := fun j =>
    (ContinuousLinearMap.proj j).comp ℓ
  let L : Finset ((Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ) →L[ℝ] ℝ) :=
    Finset.univ.image g ∪ Finset.univ.image (-g)
  let Rep : Set M → Prop := fun A =>
    Disjoint A φ.source ∨ ∃ Λ ⊆ L, ∀ q ∈ φ.source, q ∈ A ↔ ∀ ℓ' ∈ Λ, 0 ≤ ℓ' (φ q)
  have hall : ∀ {A : Set M}, φ.source ⊆ A → Rep A := fun h =>
    .inr ⟨∅, Finset.empty_subset _, fun q hq => iff_of_true (h hq) (by simp)⟩
  have hle : ∀ {A : Set M} (j : ι), (∀ q ∈ φ.source, q ∈ A ↔ f j p ≤ f j q) → Rep A :=
    fun {A} j h => .inr ⟨{g j}, Finset.singleton_subset_iff.2
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))), fun q hq => by
        simp [g, h q hq, hℓ q hq]⟩
  have hge : ∀ {A : Set M} (j : ι), (∀ q ∈ φ.source, q ∈ A ↔ f j q ≤ f j p) → Rep A :=
    fun {A} j h => .inr ⟨{-g j}, Finset.singleton_subset_iff.2
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))), fun q hq => by
        simp [g, h q hq, hℓ q hq]⟩
  have hcollar : Rep (pushedIn D ε) ∧ Rep (collarPart D ε) := by
    by_cases h : hh
    · obtain ⟨q, hq, hqp⟩ := id h
      have hpε : D.height p = ε := by
        rw [← hqp, D.isCollar.height_apply]
        exact le_antisymm hq (collar_mem_pushedIn_iff.1 (hqp.symm ▸ hp))
      have hsrc : ∀ z ∈ φ.source, ∃ q, D.collar q = z := fun z hz =>
        (hUhC h (hin z hz).1).1
      refine ⟨hle ⟨false, .inl ⟨rfl, h⟩⟩ fun z hz => ?_,
        hge ⟨false, .inl ⟨rfl, h⟩⟩ fun z hz => ?_⟩ <;>
        obtain ⟨q', rfl⟩ := hsrc z hz <;>
        simp [f, collar_mem_pushedIn_iff, collar_mem_collarPart_iff, hpε, D.isCollar.height_apply]
    · have hsrc : φ.source ⊆ (collarPart D ε)ᶜ := fun z hz => hUhN h (hin z hz).1
      exact ⟨hall (hsrc.trans compl_collarPart_subset),
        .inl (disjoint_right.2 fun z hz => hsrc hz)⟩
  have hslab : Rep (levelSet D (Icc 0 2)) ∧ Rep (levelSet D (Ioo 0 2))ᶜ := by
    by_cases h : hl
    · have hlp : D.level p = 0 ∨ D.level p = 2 := (mem_levelSet_iff.1 h).2
      have hsrc : ∀ z ∈ φ.source,
          z ∈ range D.slab ∧ D.level z ∈ Ioo (D.level p - 1) (D.level p + 1) := fun z hz =>
        hUlC h (hin z hz).2
      rcases hlp with e | e
      · refine ⟨hle ⟨true, .inr ⟨rfl, h⟩⟩ fun z hz => ?_,
          hge ⟨true, .inr ⟨rfl, h⟩⟩ fun z hz => ?_⟩ <;>
          obtain ⟨hz1, hz2, hz3⟩ := hsrc z hz <;>
          simp only [f, e, mem_compl_iff, mem_levelSet_iff, hz1, true_and, if_true, mem_Icc,
            mem_Ioo] <;> rw [e] at hz2 hz3
        · exact ⟨fun h' => h'.1, fun h' => ⟨h', by linarith⟩⟩
        · exact ⟨fun h' => not_lt.1 fun h0 => h' ⟨h0, by linarith⟩, fun h' h'' => h''.1.not_ge h'⟩
      · refine ⟨hge ⟨true, .inr ⟨rfl, h⟩⟩ fun z hz => ?_,
          hle ⟨true, .inr ⟨rfl, h⟩⟩ fun z hz => ?_⟩ <;>
          obtain ⟨hz1, hz2, hz3⟩ := hsrc z hz <;>
          simp only [f, e, mem_compl_iff, mem_levelSet_iff, hz1, true_and, if_true, mem_Icc,
            mem_Ioo] <;> rw [e] at hz2 hz3
        · exact ⟨fun h' => h'.2, fun h' => ⟨by linarith, h'⟩⟩
        · exact ⟨fun h' => not_lt.1 fun h0 => h' ⟨by linarith, h0⟩, fun h' h'' => h''.2.not_ge h'⟩
    · have hsrc : φ.source ⊆ Ul := fun z hz => (hin z hz).2
      rcases hUlN h with h' | h'
      · exact ⟨hall ((hsrc.trans h').trans (levelSet_mono Ioo_subset_Icc_self)),
          .inl (disjoint_right.2 fun z hz hz' => hz' (h' (hsrc hz)))⟩
      · exact ⟨.inl (disjoint_right.2 fun z hz hz' => h' (hsrc hz) hz'),
          hall ((hsrc.trans h').trans (compl_subset_compl.2 (levelSet_mono Ioo_subset_Icc_self)))⟩
  refine ⟨φ, hφ, hφ', hball, hps, hp0, L, ?_⟩
  intro i
  fin_cases i
  exacts [hcollar.1, hcollar.2, halfSpaces_inter hcollar.1 hslab.1,
    halfSpaces_inter hcollar.1 hslab.2]

end NormalSurfaces.Haken
