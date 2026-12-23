import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.RimDegree

/-!
# The runs and sides of a cut surface along the link

Between two consecutive points of a trace the boundary of the cut surface is one run of the
graph. The surface starts above at each over end and changes its side at every endpoint and
letter, so it is above on the runs that join a letter to the endpoint after it and over a
crossing, and below on those that join it to the endpoint before it and under a crossing.

## Main results

* `Canon.Flyping.FrameCells.IsCut.top_run`, `Canon.Flyping.FrameCells.IsCut.bottom_run`
* `Canon.Flyping.FrameCells.IsCut.boundary_run`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C : Type*} {F : Frame C} {S : FrameCells F E} {T R : Finset (Finset E)}
  {M : Marks F}

namespace Trace

variable (Tr : S.Trace T M) {k : C × Bool} {m : ℕ}

/-- A point that is neither an endpoint nor a letter. -/
def IsPlain (x : E) : Prop :=
  (∀ p, Tr.rim p.1 (Tr.endPlace p) ≠ x) ∧ ∀ l, Tr.rim l.1 (Tr.letterPlace l) ≠ x

/-- The number of points on an edge up to a place. -/
def numBefore (k : C × Bool) (i : ℕ) : ℕ :=
  ((univ : Finset (Fin (M.numEnds k))).filter fun a => Tr.endPlace ⟨k, a⟩ ≤ i).card +
    ((univ : Finset (Fin (M.numLetters k))).filter fun b => Tr.letterPlace ⟨k, b⟩ ≤ i).card

/-- A place of an edge is plain when no point is put there. -/
theorem isPlain_of_places (hT : IsSurface T) (hm : m ≤ Tr.rimLength k)
    (he : ∀ a, Tr.endPlace ⟨k, a⟩ ≠ m) (hl : ∀ b, Tr.letterPlace ⟨k, b⟩ ≠ m) :
    Tr.IsPlain (Tr.rim k m) := by
  refine ⟨fun ⟨k', a⟩ h => ?_, fun ⟨k', b⟩ h => ?_⟩
  · obtain ⟨rfl, hab⟩ := Tr.eq_of_rim_eq hT (Tr.endPlace_mem ⟨k', a⟩).1
      (Tr.endPlace_mem ⟨k', a⟩).2 hm h
    exact he a hab
  · obtain ⟨rfl, hab⟩ := Tr.eq_of_rim_eq hT (Tr.letterPlace_mem ⟨k', b⟩).1
      (Tr.letterPlace_mem ⟨k', b⟩).2 hm h
    exact hl b hab

/-- The ends of an edge are plain. -/
theorem isPlain_zero (hT : IsSurface T) (k : C × Bool) : Tr.IsPlain (Tr.rim k 0) :=
  Tr.isPlain_of_places hT (Nat.zero_le _) (fun a => (Tr.endPlace_mem ⟨k, a⟩).1.ne')
    fun b => (Tr.letterPlace_mem ⟨k, b⟩).1.ne'

/-- The ends of an edge are plain. -/
theorem isPlain_last (hT : IsSurface T) (k : C × Bool) :
    Tr.IsPlain (Tr.rim k (Tr.rimLength k)) :=
  Tr.isPlain_of_places hT le_rfl (fun a => (Tr.endPlace_mem ⟨k, a⟩).2.ne)
    fun b => (Tr.letterPlace_mem ⟨k, b⟩).2.ne

/-- The count does not change at a plain place. -/
theorem numBefore_succ_of_plain (h : Tr.IsPlain (Tr.rim k (m + 1))) :
    Tr.numBefore k (m + 1) = Tr.numBefore k m := by
  rw [numBefore, numBefore]
  congr 2 <;> refine filter_congr fun a _ => ⟨fun ha => ?_, fun ha => ha.trans (Nat.le_succ m)⟩
  · exact Nat.le_of_lt_succ (ha.lt_of_ne fun e => h.1 ⟨k, a⟩ (by rw [e]))
  · exact Nat.le_of_lt_succ (ha.lt_of_ne fun e => h.2 ⟨k, a⟩ (by rw [e]))

/-- The count grows by one at a point. -/
theorem numBefore_succ_of_mark (h : (∃ a, Tr.endPlace ⟨k, a⟩ = m + 1) ∨
    ∃ b, Tr.letterPlace ⟨k, b⟩ = m + 1) : Tr.numBefore k (m + 1) = Tr.numBefore k m + 1 := by
  classical
  have key : ∀ {ι : Type} [Fintype ι] (P : ι → ℕ) (_ : Function.Injective P),
      ((univ : Finset ι).filter fun a => P a ≤ m + 1).card =
        ((univ : Finset ι).filter fun a => P a ≤ m).card +
          ((univ : Finset ι).filter fun a => P a = m + 1).card ∧
      ((univ : Finset ι).filter fun a => P a = m + 1).card ≤ 1 := by
    intro ι _ P hP
    refine ⟨?_, card_le_one.2 fun a ha b hb => hP ((mem_filter.1 ha).2.trans
      (mem_filter.1 hb).2.symm)⟩
    rw [← card_union_of_disjoint (disjoint_filter.2 fun a _ h1 h2 => by omega)]
    congr 1
    ext a
    simp only [mem_filter, mem_union, mem_univ, true_and]
    omega
  obtain ⟨he, he1⟩ := key _ (Tr.endPlace_strictMono k).injective
  obtain ⟨hl, hl1⟩ := key _ (Tr.letterPlace_strictMono k).injective
  rw [numBefore, numBefore, he, hl]
  rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
  · have : 0 < ((univ : Finset (Fin (M.numEnds k))).filter
        fun a => Tr.endPlace ⟨k, a⟩ = m + 1).card :=
      card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ _, ha⟩⟩
    have : ((univ : Finset (Fin (M.numLetters k))).filter
        fun b => Tr.letterPlace ⟨k, b⟩ = m + 1).card = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun b _ hb =>
        Tr.endPlace_ne_letterPlace k a b (ha.trans hb.symm))
    omega
  · have : 0 < ((univ : Finset (Fin (M.numLetters k))).filter
        fun b => Tr.letterPlace ⟨k, b⟩ = m + 1).card :=
      card_pos.2 ⟨b, mem_filter.2 ⟨mem_univ _, hb⟩⟩
    have : ((univ : Finset (Fin (M.numEnds k))).filter
        fun a => Tr.endPlace ⟨k, a⟩ = m + 1).card = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ ha =>
        Tr.endPlace_ne_letterPlace k a b (ha.trans hb.symm))
    omega

/-- At a letter the count is even. -/
theorem even_numBefore_letter (k : C × Bool) (j : Fin (M.numLetters k))
    (hj : (j : ℕ) < M.numEnds k) : Even (Tr.numBefore k (Tr.letterPlace ⟨k, j⟩)) := by
  have he : ((univ : Finset (Fin (M.numEnds k))).filter
      fun a => Tr.endPlace ⟨k, a⟩ ≤ Tr.letterPlace ⟨k, j⟩) = Iic ⟨j, hj⟩ := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
    exact ⟨fun ha => not_lt.1 fun h => (Tr.letterPlace_lt k a j h).not_ge ha,
      fun ha => (Tr.endPlace_lt k a j ha).le⟩
  have hl : ((univ : Finset (Fin (M.numLetters k))).filter
      fun b => Tr.letterPlace ⟨k, b⟩ ≤ Tr.letterPlace ⟨k, j⟩) = Iic j := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_Iic]
    exact (Tr.letterPlace_strictMono k).le_iff_le
  rw [numBefore, he, hl, Fin.card_Iic, Fin.card_Iic]
  exact ⟨_, rfl⟩

/-- At an endpoint with a letter after it the count is odd. -/
theorem odd_numBefore_end (k : C × Bool) (i : Fin (M.numEnds k))
    (hi : (i : ℕ) < M.numLetters k) : Odd (Tr.numBefore k (Tr.endPlace ⟨k, i⟩)) := by
  have he : ((univ : Finset (Fin (M.numEnds k))).filter
      fun a => Tr.endPlace ⟨k, a⟩ ≤ Tr.endPlace ⟨k, i⟩) = Iic i := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_Iic]
    exact (Tr.endPlace_strictMono k).le_iff_le
  have hl : ((univ : Finset (Fin (M.numLetters k))).filter
      fun b => Tr.letterPlace ⟨k, b⟩ ≤ Tr.endPlace ⟨k, i⟩) = Iio ⟨i, hi⟩ := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]
    exact ⟨fun hb => not_le.1 fun h => (Tr.endPlace_lt k i b h).not_ge hb,
      fun hb => (Tr.letterPlace_lt k i b hb).le⟩
  rw [numBefore, he, hl, Fin.card_Iic, Fin.card_Iio]
  exact ⟨i, by simp only; omega⟩

/-- After all points of an edge the count is odd. -/
theorem odd_numBefore_of_le (he : ∀ a, Tr.endPlace ⟨k, a⟩ ≤ m)
    (hl : ∀ b, Tr.letterPlace ⟨k, b⟩ ≤ m) : Odd (Tr.numBefore k m) := by
  rw [numBefore, filter_true_of_mem fun a _ => he a, filter_true_of_mem fun b _ => hl b,
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  by_cases hn : M.numEnds k = 0
  · exact ⟨0, by simp [Marks.numLetters, Marks.listLength, Tr.band_eq, hn]⟩
  · exact ⟨M.numEnds k - 1, by
      simp [Marks.numLetters, Marks.listLength, Tr.band_eq, hn]; omega⟩

/-- Each edge has a point, the first one. -/
theorem exists_first (node : M.TopPoint → E)
    (hend : ∀ p, node (.inl (.inl p)) = Tr.rim p.1 (Tr.endPlace p))
    (hletter : ∀ l, node (.inr l) = Tr.rim l.1 (Tr.letterPlace l)) (hT : IsSurface T)
    {k : C × Bool} {a : M.TopPoint} (ha : .inl a = M.firstPoint k) :
    ∃ m, 0 < m ∧ m < Tr.rimLength k ∧ node a = Tr.rim k m ∧
      (∀ i < m, Tr.IsPlain (Tr.rim k i)) ∧ Tr.numBefore k (m - 1) = 0 := by
  have key : ∀ m, 0 < m → m < Tr.rimLength k → (∀ a, m ≤ Tr.endPlace ⟨k, a⟩) →
      (∀ b, m ≤ Tr.letterPlace ⟨k, b⟩) →
      (∀ i < m, Tr.IsPlain (Tr.rim k i)) ∧ Tr.numBefore k (m - 1) = 0 := by
    intro m hm0 hm he hl
    refine ⟨fun i hi => Tr.isPlain_of_places hT (hi.trans hm).le (fun a => ?_) fun b => ?_, ?_⟩
    · have := he a; omega
    · have := hl b; omega
    · simp only [numBefore, Nat.add_eq_zero_iff, card_eq_zero, filter_eq_empty_iff, not_le]
      exact ⟨fun a _ => by have := he a; omega, fun b _ => by have := hl b; omega⟩
  unfold Marks.firstPoint at ha
  by_cases hn : M.numEnds k = 0
  · rw [dif_pos (by simp [Marks.listLength, Tr.band_eq, hn])] at ha
    obtain rfl := Sum.inl_injective ha
    refine ⟨_, (Tr.letterPlace_mem _).1, (Tr.letterPlace_mem _).2, hletter _,
      key _ (Tr.letterPlace_mem _).1 (Tr.letterPlace_mem _).2 (fun a => ?_) fun b => ?_⟩
    · exact absurd a.isLt (by omega)
    · exact (Tr.letterPlace_strictMono k).monotone (Nat.zero_le _)
  · rw [dif_neg (by simp [Marks.listLength, Tr.band_eq, hn])] at ha
    simp only [Marks.listPoint, Tr.band_eq, Bool.false_eq_true, dif_neg, not_false_eq_true,
      Sum.inl.injEq] at ha
    subst ha
    refine ⟨_, (Tr.endPlace_mem _).1, (Tr.endPlace_mem _).2, hend _,
      key _ (Tr.endPlace_mem _).1 (Tr.endPlace_mem _).2 (fun a => ?_) fun b => ?_⟩
    · exact (Tr.endPlace_strictMono k).monotone (Nat.zero_le _)
    · exact (Tr.endPlace_lt k _ b (Nat.zero_le _)).le

/-- Each edge has a point, the last one. -/
theorem exists_last (node : M.TopPoint → E)
    (hend : ∀ p, node (.inl (.inl p)) = Tr.rim p.1 (Tr.endPlace p))
    (hletter : ∀ l, node (.inr l) = Tr.rim l.1 (Tr.letterPlace l)) (hT : IsSurface T)
    {k : C × Bool} {a : M.TopPoint} (ha : .inl a = M.lastPoint k) :
    ∃ m, 0 < m ∧ m < Tr.rimLength k ∧ node a = Tr.rim k m ∧
      (∀ i, m < i → i ≤ Tr.rimLength k → Tr.IsPlain (Tr.rim k i)) ∧
      Odd (Tr.numBefore k m) := by
  have key : ∀ m, (∀ a, Tr.endPlace ⟨k, a⟩ ≤ m) → (∀ b, Tr.letterPlace ⟨k, b⟩ ≤ m) →
      (∀ i, m < i → i ≤ Tr.rimLength k → Tr.IsPlain (Tr.rim k i)) ∧ Odd (Tr.numBefore k m) := by
    intro m he hl
    refine ⟨fun i hi hi' => Tr.isPlain_of_places hT hi' (fun a => ?_) fun b => ?_,
      Tr.odd_numBefore_of_le he hl⟩
    · have := he a; omega
    · have := hl b; omega
  unfold Marks.lastPoint at ha
  by_cases hn : M.numEnds k = 0
  · rw [dif_pos (by simp [Marks.listLength, Tr.band_eq, hn])] at ha
    obtain rfl := Sum.inl_injective ha
    refine ⟨_, (Tr.letterPlace_mem _).1, (Tr.letterPlace_mem _).2, hletter _,
      key _ (fun a => absurd a.isLt (by omega)) fun b =>
        (Tr.letterPlace_strictMono k).monotone (show b ≤ ⟨0, _⟩ from ?_)⟩
    have hb := b.isLt
    simp [Marks.numLetters, Marks.listLength, Tr.band_eq, hn] at hb
    exact Fin.le_def.2 (by omega)
  · rw [dif_neg (by simp [Marks.listLength, Tr.band_eq, hn])] at ha
    simp only [Marks.listPoint, Tr.band_eq, Bool.false_eq_true, dif_neg, not_false_eq_true,
      Sum.inl.injEq] at ha
    subst ha
    refine ⟨_, (Tr.endPlace_mem _).1, (Tr.endPlace_mem _).2, hend _,
      key _ (fun a => ?_) fun b => ?_⟩
    · refine (Tr.endPlace_strictMono k).monotone (Fin.le_def.2 ?_)
      have := a.isLt
      simp [Marks.listLength, Tr.band_eq]
      omega
    · refine (Tr.letterPlace_lt k _ b ?_).le
      have hb := b.isLt
      simp [Marks.numLetters, Marks.listLength, Tr.band_eq, hn] at hb ⊢
      omega

end Trace

namespace IsCut

variable (h : S.IsCut T R) (Tr : S.Trace T M) {k : C × Bool} {i j : ℕ} {d d' : Finset E}
  {side : Finset E → Bool}

include h in
/-- A step of a chain is a segment cut by the refinement. -/
theorem isCutSegment (hi : i < Tr.rimLength k) :
    IsCutSegment R (Tr.rim k i) (Tr.rim k (i + 1)) := by
  set f : Finset E := {Tr.rim k i, Tr.rim k (i + 1)}
  have hfb : f ∈ boundary T := (Tr.mem_boundary _).2 ⟨k, Tr.step_mem hi⟩
  have hseg : segment ℝ (Tr.rim k i) (Tr.rim k (i + 1)) = convexHull ℝ (f : Set E) := by
    rw [coe_pair, convexHull_pair]
  obtain ⟨-, t, ht, hft⟩ := mem_edges.1 (boundary_subset_edges hfb)
  refine ⟨Tr.rim_ne hi, hseg ▸ (convexHull_mono (coe_subset.2 hft)).trans
    (h.refinement.subset_space t ht), fun s hs W hW hz v hv => ?_⟩
  rw [hseg] at hz ⊢
  set e := s.filter (0 < W ·)
  have hvs : v ∈ s := by_contra fun hvs => hv.ne' (hW.eq_zero v hvs)
  have hze : ∑ u ∈ s, W u • u ∈ openFace e := by
    refine ⟨W, fun u hu => (mem_filter.1 hu).2, ?_, ?_⟩
    · rw [← hW.sum_eq]
      exact sum_subset (filter_subset _ _) fun u hu hu' =>
        le_antisymm (not_lt.1 fun h => hu' (mem_filter.2 ⟨hu, h⟩)) (hW.nonneg u)
    · exact sum_subset (filter_subset _ _) fun u hu hu' => by
        rw [le_antisymm (not_lt.1 fun h => hu' (mem_filter.2 ⟨hu, h⟩)) (hW.nonneg u), zero_smul]
  obtain ⟨b, hb, hzb⟩ := Set.mem_iUnion₂.1
    (h.refinement.boundary_subset_space f hfb hz)
  obtain ⟨f', hf', hbf⟩ := h.refinement.boundary_exists_superset b hb
  obtain ⟨-, t', ht', hft'⟩ := mem_edges.1 (boundary_subset_edges hf')
  obtain ⟨-, s', hs', hbs'⟩ := mem_edges.1 (boundary_subset_edges hb)
  obtain ⟨g, hgf, -, hzg⟩ := exists_mem_openFace hz
  have hgf' : g ⊆ f' := h.isTransverse.isEmbedded.subset_of_mem_openFace ht ht'
    (hgf.trans hft) hft' hzg (hbf hzb)
  by_cases hg2 : g = f
  · have hff : f = f' := eq_of_subset_of_card_le (hg2 ▸ hgf') (by
      rw [(mem_edges.1 (boundary_subset_edges hf')).1,
        (mem_edges.1 (boundary_subset_edges hfb)).1])
    exact hff.symm ▸ hbf (subset_convexHull ℝ _ (h.refinement.isEmbedded.subset_of_mem_openFace hs
      hs' (filter_subset _ _) hbs' hze hzb (mem_filter.2 ⟨hvs, hv⟩)))
  · have hlt := card_lt_card (hgf.ssubset_of_ne hg2)
    rw [(mem_edges.1 (boundary_subset_edges hfb)).1] at hlt
    obtain ⟨y, hy⟩ := card_eq_one.1 (show g.card = 1 by
      have : 0 < g.card := card_pos.2 (by
        obtain ⟨w, -, hw₁, -⟩ := hzg
        exact nonempty_of_sum_ne_zero (hw₁ ▸ one_ne_zero))
      omega)
    subst hy
    rw [openFace_singleton, Set.mem_singleton_iff] at hzg
    have hyR : y ∈ vertices R := h.refinement.vertices_subset
      (mem_vertices.2 ⟨t, ht, hft (hgf (mem_singleton_self y))⟩)
    obtain ⟨s'', hs'', hys''⟩ := mem_vertices.1 hyR
    have := h.refinement.isEmbedded.subset_of_mem_openFace hs hs'' (filter_subset _ _)
      (singleton_subset_iff.2 hys'') hze (by simp [hzg]) (mem_filter.2 ⟨hvs, hv⟩)
    rw [mem_singleton] at this
    subst this
    exact hzg ▸ hz

include h in
/-- The edges inside a step are boundary edges. -/
theorem mem_boundary_of_subedges (hi : i < Tr.rimLength k)
    (hd : d ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1))) : d ∈ boundary R := by
  by_contra hb
  obtain ⟨hde, hdseg⟩ := mem_subedges.1 hd
  obtain ⟨m, hm⟩ := openFace_nonempty (s := d) (card_pos.1 (by rw [(mem_edges.1 hde).1]; norm_num))
  refine h.notMem_linkSet hde hb hm (Tr.convexHull_subset_linkSet (Tr.step_mem hi) ?_)
  rw [coe_pair, convexHull_pair]
  exact convexHull_min hdseg (convex_segment _ _) (openFace_subset_convexHull _ hm)

include h in
/-- A step has an edge at its first point. -/
theorem exists_subedge_left (hi : i < Tr.rimLength k) :
    ∃ d ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)), Tr.rim k i ∈ d := by
  obtain ⟨d, hd⟩ := card_pos.1
    ((h.isCutSegment Tr hi).card_subedges_at_end h.refinement.isEmbedded ▸ Nat.one_pos)
  exact ⟨d, (mem_filter.1 hd).1, (mem_filter.1 hd).2⟩

include h in
/-- A step has an edge at its last point. -/
theorem exists_subedge_right (hi : i < Tr.rimLength k) :
    ∃ d ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)), Tr.rim k (i + 1) ∈ d := by
  obtain ⟨d, hd⟩ := card_pos.1
    ((h.isCutSegment Tr hi).symm.card_subedges_at_end h.refinement.isEmbedded ▸ Nat.one_pos)
  exact ⟨d, subedges_comm (D := R) ▸ (mem_filter.1 hd).1, (mem_filter.1 hd).2⟩

include h in
/-- At a plain point of the link two boundary edges follow each other. -/
theorem plain_run (hb' : d' ∈ boundary R) {x : E} (hxd : x ∈ d)
    (hxd' : x ∈ d') (hx : Tr.IsPlain x) : Run (S.cutGraph R) d d' := by
  have hG : d' ∈ S.cutGraph R := mem_cutGraph.2 (.inl hb')
  refine .single ⟨x, hxd, hxd', (h.card_plain Tr (mem_vertices.2 ⟨d', hG, hxd'⟩) ?_ hx.1 hx.2).1.le,
    hG⟩
  rw [← h.boundary_space]
  exact Set.mem_biUnion hb' (subset_convexHull ℝ _ hxd')

include h in
/-- The edges inside one step run into each other. -/
theorem subedges_run (hi : i < Tr.rimLength k)
    (hd : d ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)))
    (hd' : d' ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1))) : Run (S.cutGraph R) d d' := by
  have hseg := h.isCutSegment Tr hi
  have hR := h.refinement.isEmbedded
  set p := Tr.rim k i with hp
  set q := Tr.rim k (i + 1) with hq
  obtain ⟨e₀, he₀, hpe₀⟩ := h.exists_subedge_left Tr hi
  suffices key : ∀ v, Relation.ReflTransGen (EdgeLinked (subedges R p q)) p v →
      ∀ e ∈ subedges R p q, v ∈ e → Run (S.cutGraph R) e₀ e by
    obtain ⟨v, hv⟩ := card_pos.1 (by rw [(mem_edges.1 (mem_subedges.1 hd).1).1]; norm_num :
      0 < d.card)
    obtain ⟨v', hv'⟩ := card_pos.1 (by rw [(mem_edges.1 (mem_subedges.1 hd').1).1]; norm_num :
      0 < d'.card)
    exact (Run.symm (key v (hseg.linked_of_mem hR hd hv) d hd hv)
      (mem_cutGraph.2 (.inl (h.mem_boundary_of_subedges Tr hi he₀)))).trans
      (key v' (hseg.linked_of_mem hR hd' hv') d' hd' hv')
  intro v hv
  induction hv with
  | refl =>
    intro e he hpe
    obtain ⟨c, hc⟩ := card_eq_one.1 (hseg.card_subedges_at_end hR)
    rw [show e₀ = c from mem_singleton.1 (hc ▸ mem_filter.2 ⟨he₀, hpe₀⟩),
      show e = c from mem_singleton.1 (hc ▸ mem_filter.2 ⟨he, hpe⟩)]
    exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨e₁, he₁, hae, hbe⟩ := hab
    intro e he hbe'
    refine (ih e₁ he₁ hae).trans ?_
    rcases eq_or_ne b q with rfl | hbq
    · obtain ⟨c, hc⟩ := card_eq_one.1 (hseg.symm.card_subedges_at_end hR)
      rw [show e₁ = c from mem_singleton.1 (hc ▸ mem_filter.2 ⟨subedges_comm (D := R) ▸ he₁, hbe⟩),
        show e = c from mem_singleton.1 (hc ▸ mem_filter.2 ⟨subedges_comm (D := R) ▸ he, hbe'⟩)]
    rcases eq_or_ne b p with rfl | hbp
    · obtain ⟨c, hc⟩ := card_eq_one.1 (hseg.card_subedges_at_end hR)
      rw [show e₁ = c from mem_singleton.1 (hc ▸ mem_filter.2 ⟨he₁, hbe⟩),
        show e = c from mem_singleton.1 (hc ▸ mem_filter.2 ⟨he, hbe'⟩)]
    refine h.plain_run Tr
      (h.mem_boundary_of_subedges Tr hi he) hbe hbe' ?_
    have hmem : ∀ k' m, m ≤ Tr.rimLength k' → Tr.rim k' m ≠ b := by
      rintro k' m hm rfl
      obtain ⟨-, t, ht, hft⟩ := mem_edges.1
        (boundary_subset_edges ((Tr.mem_boundary _).2 ⟨k, Tr.step_mem hi⟩))
      have hvT : Tr.rim k' m ∈ vertices T := by
        have := Tr.rimLength_pos (k := k')
        obtain ⟨a, ha, hma⟩ : ∃ a < Tr.rimLength k', m = a ∨ m = a + 1 := by
          rcases hm.eq_or_lt with rfl | hm
          exacts [⟨Tr.rimLength k' - 1, by omega, .inr (by omega)⟩, ⟨m, hm, .inl rfl⟩]
        refine vertices_boundary_subset (mem_vertices.2
          ⟨_, (Tr.mem_boundary _).2 ⟨k', Tr.step_mem ha⟩, ?_⟩)
        rcases hma with rfl | rfl <;> simp
      have hin := h.isTransverse.isEmbedded.mem_of_mem_face ht hft hvT
        (by rw [coe_pair, convexHull_pair]; exact (mem_subedges.1 he).2 hbe')
      simp only [mem_insert, mem_singleton] at hin
      exact hin.elim hbp hbq
    exact ⟨fun p => hmem p.1 _ (Tr.endPlace_mem p).2.le,
      fun l => hmem l.1 _ (Tr.letterPlace_mem l).2.le⟩

include h in
/-- The edges between two places with plain places between run into each other. -/
theorem stretch_run (hij : i ≤ j) (hj : j < Tr.rimLength k)
    (hplain : ∀ m, i < m → m ≤ j → Tr.IsPlain (Tr.rim k m))
    (hd : d ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)))
    (hd' : d' ∈ subedges R (Tr.rim k j) (Tr.rim k (j + 1))) : Run (S.cutGraph R) d d' := by
  induction j, hij using Nat.le_induction generalizing d' with
  | base => exact h.subedges_run Tr hj hd hd'
  | succ j hij ih =>
    obtain ⟨e, he, hxe⟩ := h.exists_subedge_right Tr (show j < Tr.rimLength k by omega)
    obtain ⟨e', he', hxe'⟩ := h.exists_subedge_left Tr hj
    exact (ih (by omega) (fun m h1 h2 => hplain m h1 (by omega)) he).trans
      ((h.plain_run Tr
        (h.mem_boundary_of_subedges Tr hj he') hxe hxe' (hplain _ (by omega) le_rfl)).trans
        (h.subedges_run Tr hj he' hd'))

include h in
/-- Each boundary edge is inside a step. -/
theorem exists_step (hd : d ∈ boundary R) :
    ∃ k, ∃ i < Tr.rimLength k, d ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)) := by
  obtain ⟨f, hf, hdf⟩ := h.refinement.boundary_exists_superset d hd
  obtain ⟨k, hk⟩ := (Tr.mem_boundary f).1 hf
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
  refine ⟨k, i, mem_range.1 hi, mem_subedges.2 ⟨boundary_subset_edges hd, ?_⟩⟩
  rw [← convexHull_pair, ← coe_pair]
  exact (subset_convexHull ℝ _).trans hdf

/-- The triangle of a boundary edge keeps its side along runs. -/
theorem side_eq_of_run (hs : Sided R (S.cutGraph R) side) (hd : d ∈ boundary R)
    (hrun : Run (S.cutGraph R) d d') {t t' : Finset E} (ht : t ∈ R) (hdt : d ⊆ t) (ht' : t' ∈ R)
    (hdt' : d' ⊆ t') : side t' = side t := by
  obtain ⟨w, hw, hdw, hwσ⟩ := hs.exists_of_run hrun (mem_cutGraph.2 (.inl hd)) ht' hdt'
  have h1 : (R.filter (d ⊆ ·)).card = 1 := (mem_filter.1 hd).2
  obtain ⟨c, hc⟩ := card_eq_one.1 h1
  rw [show t = c from mem_singleton.1 (hc ▸ mem_filter.2 ⟨ht, hdt⟩), ← hwσ,
    show w = c from mem_singleton.1 (hc ▸ mem_filter.2 ⟨hw, hdw⟩)]

include h in
/-- The surface starts above at the over end of an edge. -/
theorem side_start (hside : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S.parity z = 0))
    (hd0 : Tr.rim k 0 ∈ d) {t : Finset E} (ht : t ∈ R) (hdt : d ⊆ t) : side t = true := by
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (Tr.parity_start k)
  obtain ⟨z, hzt, hzV⟩ := exists_mem_openFace_inter
    (subset_convexHull ℝ (t : Set E) (hdt hd0)) hVo hxV
  obtain ⟨t₀, ht₀, htt₀⟩ := h.refinement.exists_superset t ht
  rw [hside t ht z hzt, decide_eq_true_eq]
  exact hV z hzV t₀ ht₀ (htt₀ (openFace_subset_convexHull _ hzt)) (h.notMem_space ht hzt)

include h in
/-- Where one edge leaves the boundary the side changes. -/
theorem side_flip (hs : Sided R (S.cutGraph R) side) {x : E} (hne : d ≠ d') (hd : d ∈ boundary R)
    (hd' : d' ∈ boundary R) (hxd : x ∈ d) (hxd' : x ∈ d') {c : Finset E}
    (huniq : ∀ e ∈ S.cutGraph R, x ∈ e → e ∉ boundary R → e = c)
    {t t' : Finset E} (ht : t ∈ R) (hdt : d ⊆ t) (ht' : t' ∈ R) (hdt' : d' ⊆ t')
    {e : Finset E} (he : e ∈ S.cutGraph R) (hxe : x ∈ e) (heb : e ∉ boundary R) :
    side t' = !side t := by
  classical
  by_contra hne'
  have hσ : side t' = side t := by revert hne'; cases side t' <;> cases side t <;> simp
  obtain ⟨u, hu, heu, huσ⟩ := hs.exists_of_side he heb (!side t)
  obtain ⟨A, hA, hA2, -⟩ := hs.exists_touched ⟨e, he, hxe⟩ hu (heu hxe)
  have hbd : ({d, d'} : Finset (Finset E)) = (boundary R).filter (x ∈ ·) :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff, hd, hd', hxd, hxd'])
      (by rw [h.refinement.isSurface.card_boundary_eq_two (mem_vertices.2 ⟨d, hd, hxd⟩),
        card_pair hne])
  have hsub : A ⊆ {c} := fun a ha => by
    obtain ⟨haG, hxa, w, hw, haw, hwσ⟩ := mem_filter.1 (hA ha)
    by_cases hab : a ∈ boundary R
    · exfalso
      have hmem : a ∈ ({d, d'} : Finset (Finset E)) := hbd ▸ mem_filter.2 ⟨hab, hxa⟩
      rw [huσ] at hwσ
      simp only [mem_insert, mem_singleton] at hmem
      have hone : ∀ {b : Finset E}, b ∈ boundary R → ∀ {w w'}, w ∈ R → b ⊆ w → w' ∈ R → b ⊆ w' →
          w = w' := fun {b} hb {w w'} hw hbw hw' hbw' =>
        card_le_one.1 (mem_filter.1 hb).2.le _ (mem_filter.2 ⟨hw, hbw⟩) _
          (mem_filter.2 ⟨hw', hbw'⟩)
      rcases hmem with rfl | rfl
      · rw [hone hab hw haw ht hdt] at hwσ
        revert hwσ; cases side t <;> simp
      · rw [hone hab hw haw ht' hdt', hσ] at hwσ
        revert hwσ; cases side t <;> simp
    · exact mem_singleton.2 (huniq a haG hxa hab)
  have := card_le_card hsub
  simp at this
  omega

include h in
/-- The side along an edge changes at each point and starts above. -/
theorem side_eq_even (hs : Sided R (S.cutGraph R) side)
    (hside : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S.parity z = 0))
    (hi : i < Tr.rimLength k) (hd : d ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)))
    {t : Finset E} (ht : t ∈ R) (hdt : d ⊆ t) : side t = decide (Even (Tr.numBefore k i)) := by
  induction i generalizing d t with
  | zero =>
    obtain ⟨e, he, hxe⟩ := h.exists_subedge_left Tr hi
    obtain ⟨u, hu, heu⟩ := (mem_edges.1 (mem_subedges.1 he).1).2
    rw [side_eq_of_run hs (h.mem_boundary_of_subedges Tr hi he) (h.subedges_run Tr hi he hd)
      hu heu ht hdt, h.side_start Tr hside hxe hu heu]
    have h0 : Tr.numBefore k 0 = 0 := by
      simp only [Trace.numBefore, Nat.add_eq_zero_iff, card_eq_zero, filter_eq_empty_iff, not_le]
      exact ⟨fun a _ => (Tr.endPlace_mem ⟨k, a⟩).1, fun b _ => (Tr.letterPlace_mem ⟨k, b⟩).1⟩
    simp [h0]
  | succ i ih =>
    have hi' : i < Tr.rimLength k := by omega
    obtain ⟨e, he, hxe⟩ := h.exists_subedge_right Tr hi'
    obtain ⟨e', he', hxe'⟩ := h.exists_subedge_left Tr hi
    obtain ⟨u, hu, heu⟩ := (mem_edges.1 (mem_subedges.1 he).1).2
    obtain ⟨u', hu', heu'⟩ := (mem_edges.1 (mem_subedges.1 he').1).2
    have hb := h.mem_boundary_of_subedges Tr hi' he
    have hb' := h.mem_boundary_of_subedges Tr hi he'
    rw [side_eq_of_run hs hb' (h.subedges_run Tr hi he' hd) hu' heu' ht hdt]
    have hne : e ≠ e' := fun hee => by
      obtain ⟨z, hz⟩ := openFace_nonempty (s := e) ⟨_, hxe⟩
      have hin : ∀ {a}, (e : Set E) ⊆ segment ℝ (Tr.rim k a) (Tr.rim k (a + 1)) → z ∈
          convexHull ℝ (↑({Tr.rim k a, Tr.rim k (a + 1)} : Finset E) : Set E) := fun {a} ha => by
        rw [coe_pair, convexHull_pair]
        exact convexHull_min ha (convex_segment _ _) (openFace_subset_convexHull _ hz)
      have h1 := hin (mem_subedges.1 he).2
      have h2 := hin (mem_subedges.1 (hee ▸ he' : e ∈ subedges R _ _)).2
      obtain ⟨-, t₁, ht₁, hft₁⟩ := mem_edges.1
        (boundary_subset_edges ((Tr.mem_boundary _).2 ⟨k, Tr.step_mem hi'⟩))
      obtain ⟨-, t₂, ht₂, hft₂⟩ := mem_edges.1
        (boundary_subset_edges ((Tr.mem_boundary _).2 ⟨k, Tr.step_mem hi⟩))
      have hint := h.isTransverse.isEmbedded.convexHull_inter t₁ ht₁ t₂ ht₂
        ⟨by simpa using convexHull_mono (coe_subset.2 hft₁) h1,
          by simpa using convexHull_mono (coe_subset.2 hft₂) h2⟩
      obtain ⟨g, hg, -, hzg⟩ := exists_mem_openFace h1
      have hg₂ := h.isTransverse.isEmbedded.subset_of_mem_openFace ht₁ ht₂ (hg.trans hft₁) hft₂
        hzg h2
      have hgx : g ⊆ {Tr.rim k (i + 1)} := fun a ha => by
        have a₁ := hg ha
        have a₂ := hg₂ ha
        simp only [mem_insert, mem_singleton] at a₁ a₂ ⊢
        rcases a₁ with rfl | rfl
        · rcases a₂ with e | e <;>
            have := Tr.rim_injOn k (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) e <;> omega
        · rfl
      have hzx : z = Tr.rim k (i + 1) := by
        have := convexHull_mono (coe_subset.2 hgx) (openFace_subset_convexHull _ hzg)
        simpa using this
      obtain ⟨s', hs', hes⟩ := (mem_edges.1 (mem_subedges.1 he).1).2
      have := card_le_card (h.refinement.isEmbedded.subset_of_mem_openFace hs' hs' hes
        (singleton_subset_iff.2 (hes hxe)) hz (by simp [hzx]))
      rw [(mem_edges.1 (mem_subedges.1 he).1).1, card_singleton] at this
      omega
    by_cases hm : (∃ a, Tr.endPlace ⟨k, a⟩ = i + 1) ∨ ∃ b, Tr.letterPlace ⟨k, b⟩ = i + 1
    · classical
      obtain ⟨c, hcG, hxc, hcb, huniq⟩ : ∃ c ∈ S.cutGraph R, Tr.rim k (i + 1) ∈ c ∧
          c ∉ boundary R ∧ ∀ e ∈ S.cutGraph R, Tr.rim k (i + 1) ∈ e → e ∉ boundary R → e = c := by
        rcases hm with ⟨a, ha⟩ | ⟨b, hb⟩
        · obtain ⟨-, -, c, hc, hxc, hu⟩ := h.card_end Tr ⟨k, a⟩
          have hc' := mem_sdiff.1 (mem_filter.1 hc).1
          simp only [ha] at hxc hu
          exact ⟨c, hc'.1, hxc, hc'.2, hu⟩
        · obtain ⟨-, -, c, hc, hxc, hu⟩ := h.card_letter Tr ⟨k, b⟩
          have hc' := mem_sdiff.1 (mem_filter.1 hc).1
          simp only [hb] at hxc hu
          exact ⟨c, hc'.1, hxc, hc'.2, hu⟩
      rw [h.side_flip hs hne hb hb' hxe hxe' huniq hu heu hu' heu' hcG hxc hcb,
        ih hi' he hu heu, Tr.numBefore_succ_of_mark hm]
      by_cases heven : Even (Tr.numBefore k i) <;> simp [Nat.even_add_one, heven]
    · push Not at hm
      have hpl := Tr.isPlain_of_places h.isTransverse.isSurface hi.le hm.1 hm.2
      rw [side_eq_of_run hs hb (h.plain_run Tr hb' hxe hxe' hpl) hu heu hu' heu',
        ih hi' he hu heu, Tr.numBefore_succ_of_plain hpl]

include h in
/-- Between two places with plain places between there is a run, on the side counted at the
first. -/
theorem exists_run_between (hs : Sided R (S.cutGraph R) side)
    (hside : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S.parity z = 0))
    (hij : i < j) (hj : j ≤ Tr.rimLength k)
    (hplain : ∀ m, i < m → m < j → Tr.IsPlain (Tr.rim k m)) :
    ∃ e ∈ boundary R, ∃ f ∈ boundary R, Tr.rim k i ∈ e ∧ Tr.rim k j ∈ f ∧
      Run (S.cutGraph R) e f ∧ Run (S.cutGraph R) f e ∧
      (∃ s ∈ R, e ⊆ s ∧ side s = decide (Even (Tr.numBefore k i))) ∧
      ∃ s ∈ R, f ⊆ s ∧ side s = decide (Even (Tr.numBefore k i)) := by
  obtain ⟨j, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨e, he, hxe⟩ := h.exists_subedge_left Tr (k := k) (i := i) (by omega)
  obtain ⟨f, hf, hxf⟩ := h.exists_subedge_right Tr (k := k) (i := j) (by omega)
  have hrun := h.stretch_run Tr (by omega) (by omega)
    (fun m h1 h2 => hplain m h1 (by omega)) he hf
  have hbe := h.mem_boundary_of_subedges Tr (by omega) he
  obtain ⟨u, hu, heu⟩ := (mem_edges.1 (mem_subedges.1 he).1).2
  obtain ⟨v, hv, hfv⟩ := (mem_edges.1 (mem_subedges.1 hf).1).2
  have hσ := h.side_eq_even Tr hs hside (by omega) he hu heu
  exact ⟨e, hbe, f, h.mem_boundary_of_subedges Tr (by omega) hf, hxe, hxf, hrun,
    hrun.symm (mem_cutGraph.2 (.inl hbe)), ⟨u, hu, heu, hσ⟩,
    v, hv, hfv, (side_eq_of_run hs hbe hrun hu heu hv hfv).trans hσ⟩

variable {node : M.TopPoint → E}
  (hend : ∀ p, node (.inl (.inl p)) = Tr.rim p.1 (Tr.endPlace p))
  (hletter : ∀ l, node (.inr l) = Tr.rim l.1 (Tr.letterPlace l))

include h hend hletter in
/-- **The runs above.** -/
theorem top_run (hs : Sided R (S.cutGraph R) side)
    (hside : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S.parity z = 0))
    (a b : M.TopPoint) (hab : M.TopLink (.inl a) (.inl b)) :
    ∃ e f, node a ∈ e ∧ node b ∈ f ∧ Run (S.cutGraph R) e f ∧ e ∈ S.cutGraph R ∧
      ∃ s ∈ R, e ⊆ s ∧ side s = true := by
  have hT := h.isTransverse.isSurface
  generalize hA : (Sum.inl a : M.Point) = A at hab
  generalize hB : (Sum.inl b : M.Point) = B at hab
  cases hab with
  | rung l hl =>
    obtain rfl := Sum.inl_injective hA
    simp only [Marks.listPoint, Tr.band_eq, Bool.false_eq_true, dif_neg, not_false_eq_true,
      Sum.inl.injEq] at hB
    subst hB
    obtain ⟨k, j⟩ := l
    have hl' : (j : ℕ) + 1 < M.numEnds k := by
      simpa [Marks.listLength, Tr.band_eq] using hl
    obtain ⟨e, he, f, -, hxe, hxf, hrun, -, ⟨u, hu, heu, hσ⟩, -⟩ := h.exists_run_between Tr hs hside
      (k := k) (i := Tr.letterPlace ⟨k, j⟩) (j := Tr.endPlace ⟨k, ⟨j + 1, hl'⟩⟩)
      (Tr.letterPlace_lt k _ j (Nat.lt_succ_self _)) (Tr.endPlace_mem _).2.le fun m h1 h2 => by
        refine Tr.isPlain_of_places hT (h2.trans (Tr.endPlace_mem _).2).le (fun i hi => ?_)
          fun i hi => ?_
        · rcases le_or_gt (i : ℕ) j with hij | hij
          · have := Tr.endPlace_lt k i j hij; omega
          · have := (Tr.endPlace_strictMono k).monotone
              (show (⟨j + 1, hl'⟩ : Fin _) ≤ i from hij)
            omega
        · rcases le_or_gt (i : ℕ) j with hij | hij
          · have := (Tr.letterPlace_strictMono k).monotone (show i ≤ j from hij)
            omega
          · have := Tr.endPlace_lt k ⟨j + 1, hl'⟩ i hij; omega
    exact ⟨e, f, hletter _ ▸ hxe, hend _ ▸ hxf, hrun, mem_cutGraph.2 (.inl he), u, hu, heu,
      hσ.trans (decide_eq_true (Tr.even_numBefore_letter k j (by omega)))⟩
  | across c hc =>
    obtain ⟨m, hm0, hm, hma, hplain, hcount⟩ := Tr.exists_first node hend hletter hT hA
    obtain ⟨m', hm0', hm', hmb, hplain', hcount'⟩ := Tr.exists_first node hend hletter hT hB
    obtain ⟨e, he, f, hf, hxe, hxf, -, hfe, -, u, hu, hfu, hσ⟩ := h.exists_run_between Tr hs hside
      (k := (c, false)) hm0 hm.le fun i _ hi => hplain i hi
    obtain ⟨e', he', f', -, hxe', hxf', hef', -⟩ := h.exists_run_between Tr hs hside
      (k := (c, true)) hm0' hm'.le fun i _ hi => hplain' i hi
    have h0 : Tr.rim (c, false) 0 = Tr.rim (c, true) 0 := by
      rw [Tr.rim_zero, Tr.rim_zero, S.link_zero, S.link_zero]
    refine ⟨f, f', hma ▸ hxf, hmb ▸ hxf', hfe.trans ((h.plain_run Tr he' hxe (h0 ▸ hxe')
      (Tr.isPlain_zero hT _)).trans hef'), mem_cutGraph.2 (.inl hf), u, hu, hfu, hσ.trans ?_⟩
    have h00 : Tr.numBefore (c, false) 0 = 0 := by
      simp only [Trace.numBefore, Nat.add_eq_zero_iff, card_eq_zero, filter_eq_empty_iff, not_le]
      exact ⟨fun a _ => (Tr.endPlace_mem ⟨_, a⟩).1, fun b _ => (Tr.letterPlace_mem ⟨_, b⟩).1⟩
    simp [h00]

include h hend hletter in
/-- **The runs below.** -/
theorem bottom_run (hs : Sided R (S.cutGraph R) side)
    (hside : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S.parity z = 0))
    (a b : M.TopPoint) (hab : M.BottomLink (.inl a) (.inl b)) :
    ∃ e f, node a ∈ e ∧ node b ∈ f ∧ Run (S.cutGraph R) e f ∧ e ∈ S.cutGraph R ∧
      ∃ s ∈ R, e ⊆ s ∧ side s = false := by
  have hT := h.isTransverse.isSurface
  generalize hA : (Sum.inl a : M.Point) = A at hab
  generalize hB : (Sum.inl b : M.Point) = B at hab
  cases hab with
  | rung l hl =>
    obtain rfl := Sum.inl_injective hA
    simp only [Marks.listPoint, Tr.band_eq, Bool.false_eq_true, dif_neg, not_false_eq_true,
      Sum.inl.injEq] at hB
    subst hB
    obtain ⟨k, j⟩ := l
    have hl' : (j : ℕ) < M.numEnds k := by
      simpa [Marks.listLength, Tr.band_eq] using hl
    obtain ⟨e, -, f, hf, hxe, hxf, -, hfe, -, u, hu, hfu, hσ⟩ := h.exists_run_between Tr hs hside
      (k := k) (i := Tr.endPlace ⟨k, ⟨j, hl'⟩⟩) (j := Tr.letterPlace ⟨k, j⟩)
      (Tr.endPlace_lt k _ j le_rfl) (Tr.letterPlace_mem _).2.le fun m h1 h2 => by
        refine Tr.isPlain_of_places hT (h2.trans (Tr.letterPlace_mem _).2).le (fun i hi => ?_)
          fun i hi => ?_
        · rcases le_or_gt (i : ℕ) j with hij | hij
          · have := (Tr.endPlace_strictMono k).monotone
              (show i ≤ (⟨j, hl'⟩ : Fin _) from hij)
            omega
          · have := Tr.letterPlace_lt k i j hij; omega
        · rcases le_or_gt (j : ℕ) i with hij | hij
          · have := (Tr.letterPlace_strictMono k).monotone (show j ≤ i from hij)
            omega
          · have := Tr.letterPlace_lt k ⟨j, hl'⟩ i hij; omega
    exact ⟨f, e, hletter _ ▸ hxf, hend _ ▸ hxe, hfe, mem_cutGraph.2 (.inl hf), u, hu, hfu,
      hσ.trans (decide_eq_false
        (Nat.not_even_iff_odd.2 (Tr.odd_numBefore_end k ⟨j, hl'⟩ j.isLt)))⟩
  | across c hc =>
    obtain ⟨m, -, hm, hma, hplain, hcount⟩ := Tr.exists_last node hend hletter hT hA
    obtain ⟨m', -, hm', hmb, hplain', -⟩ := Tr.exists_last node hend hletter hT hB
    obtain ⟨e, he, f, hf, hxe, hxf, hef, -, ⟨u, hu, heu, hσ⟩, -⟩ := h.exists_run_between Tr hs hside
      (k := F.under.symm (c, false)) hm le_rfl fun i h1 h2 => hplain i h1 h2.le
    obtain ⟨e', -, f', hf', hxe', hxf', -, hfe', -⟩ := h.exists_run_between Tr hs hside
      (k := F.under.symm (c, true)) hm' le_rfl fun i h1 h2 => hplain' i h1 h2.le
    have h0 : Tr.rim (F.under.symm (c, false)) (Tr.rimLength (F.under.symm (c, false))) =
        Tr.rim (F.under.symm (c, true)) (Tr.rimLength (F.under.symm (c, true))) := by
      rw [Tr.rim_last, Tr.rim_last, S.link_last, S.link_last, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    exact ⟨e, e', hma ▸ hxe, hmb ▸ hxe', hef.trans ((h.plain_run Tr hf' hxf (h0 ▸ hxf')
      (Tr.isPlain_last hT _)).trans hfe'), mem_cutGraph.2 (.inl he), u, hu, heu,
      hσ.trans (decide_eq_false (Nat.not_even_iff_odd.2 hcount))⟩
  | toBand q hq => simp [Tr.band_eq] at hq

include h hend hletter in
/-- **Every boundary edge runs to a point.** -/
theorem boundary_run (f : Finset E) (hf : f ∈ boundary R) :
    ∃ a e, node a ∈ e ∧ (∀ v, a ≠ .inl (.inr v)) ∧ e ∈ boundary R ∧
      Run (S.cutGraph R) e f := by
  classical
  have hT := h.isTransverse.isSurface
  obtain ⟨k, i, hi, hfi⟩ := h.exists_step Tr hf
  have hnode : ∀ {m}, m ≤ Tr.rimLength k → ¬ Tr.IsPlain (Tr.rim k m) →
      ∃ a : M.TopPoint, node a = Tr.rim k m ∧ ∀ v, a ≠ .inl (.inr v) := by
    intro m hm hnp
    rw [Trace.IsPlain, not_and_or] at hnp
    push Not at hnp
    rcases hnp with ⟨p, hp⟩ | ⟨l, hl⟩
    exacts [⟨.inl (.inl p), (hend p).trans hp, fun v => by simp⟩,
      ⟨.inr l, (hletter l).trans hl, fun v => by simp⟩]
  by_cases hex : ∃ m, i < m ∧ m < Tr.rimLength k ∧ ¬ Tr.IsPlain (Tr.rim k m)
  · obtain ⟨hm1, hm2, hm3⟩ := Nat.find_spec hex
    obtain ⟨a, ha, hav⟩ := hnode hm2.le hm3
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    obtain ⟨e, he, hxe⟩ := h.exists_subedge_right Tr (k := k) (i := j) (by omega)
    have hrun := h.stretch_run Tr (j := j) (by omega) (by omega) (fun m h1 h2 => by
      by_contra hnp
      exact Nat.find_min hex (show m < Nat.find hex by omega) ⟨h1, by omega, hnp⟩) hfi he
    exact ⟨a, e, ha ▸ hj ▸ hxe, hav, h.mem_boundary_of_subedges Tr (by omega) he,
      hrun.symm (mem_cutGraph.2 (.inl hf))⟩
  · push Not at hex
    obtain ⟨a, ha, hlast⟩ : ∃ a : M.TopPoint, (.inl a : M.Point) = M.lastPoint k ∧
        ∀ v, a ≠ .inl (.inr v) := by
      unfold Marks.lastPoint
      by_cases hn : M.listLength k = 0
      · rw [dif_pos hn]; exact ⟨_, rfl, fun v => by simp⟩
      · rw [dif_neg hn]
        simp only [Marks.listPoint, Tr.band_eq, Bool.false_eq_true, dif_neg, not_false_eq_true]
        exact ⟨_, rfl, fun v => by simp⟩
    obtain ⟨m, hm0, hm, hma, hplain, -⟩ := Tr.exists_last node hend hletter hT ha
    obtain ⟨e, he, hxe⟩ := h.exists_subedge_left Tr hm
    have hmi : m ≤ i := by
      by_contra hlt
      have hp := hex m (by omega) hm
      cases a with
      | inl a => cases a with
        | inl p => exact hp.1 p ((hend p).symm.trans hma)
        | inr v => exact hlast v rfl
      | inr l => exact hp.2 l ((hletter l).symm.trans hma)
    exact ⟨a, e, hma ▸ hxe, hlast, h.mem_boundary_of_subedges Tr hm he,
      h.stretch_run Tr hmi hi (fun q h1 h2 => hplain q h1 (by omega)) he hfi⟩

end IsCut

end Canon.Flyping.FrameCells
