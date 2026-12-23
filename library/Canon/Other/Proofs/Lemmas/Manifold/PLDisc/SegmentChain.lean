import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Cut
import Mathlib.Data.Finset.Preimage

/-!
# A segment in the space of a refined surface is a chain of its edges

When a segment lies in the space of embedded triangles and each triangle meets it in the hull of
some of its own vertices, the edges inside the segment form a chain from one end to the other.

## Main definitions

* `Canon.PLDisc.IsCutSegment`: a segment in the space that the triangles meet in vertices.
* `Canon.PLDisc.subedges`: the edges inside a segment.

## Main results

* `Canon.PLDisc.IsCutSegment.card_subedges_at_end`,
  `Canon.PLDisc.IsCutSegment.card_subedges_at_inner`: one edge at an end, two inside.
* `Canon.PLDisc.IsCutSegment.linked`: the edges join the ends.
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  {D : Finset (Finset E)} {p q x : E}

/-- A segment in the space of the triangles which each triangle meets only with its vertices. -/
structure IsCutSegment (D : Finset (Finset E)) (p q : E) : Prop where
  ne : p ≠ q
  subset_space : segment ℝ p q ⊆ ⋃ s ∈ D, convexHull ℝ (s : Set E)
  carried : ∀ s ∈ D, ∀ W, IsWeight s W → ∑ v ∈ s, W v • v ∈ segment ℝ p q →
    ∀ v, 0 < W v → v ∈ segment ℝ p q

open Classical in
/-- The edges inside a segment. -/
def subedges (D : Finset (Finset E)) (p q : E) : Finset (Finset E) :=
  (edges D).filter fun f : Finset E => (f : Set E) ⊆ segment ℝ p q

/-- Membership among the edges inside a segment. -/
theorem mem_subedges {f : Finset E} :
    f ∈ subedges D p q ↔ f ∈ edges D ∧ (f : Set E) ⊆ segment ℝ p q := by
  classical
  exact mem_filter

/-- The edges inside a segment do not depend on its direction. -/
theorem subedges_comm : subedges D q p = subedges D p q := by
  ext f
  rw [mem_subedges, mem_subedges, segment_symm]

omit [DecidableEq E] in
/-- The reversed segment is cut as well. -/
theorem IsCutSegment.symm (h : IsCutSegment D p q) : IsCutSegment D q p :=
  ⟨h.ne.symm, segment_symm ℝ p q ▸ h.subset_space, segment_symm ℝ p q ▸ h.carried⟩

/-- A point of an open edge lies on no other edge. -/
theorem IsEmbedded.edge_eq_of_mem_openFace {D : Finset (Finset E)} (hD : IsEmbedded D id)
    {f g : Finset E} (hf : f ∈ edges D) (hg : g ∈ edges D) {w : E → ℝ} (hw : ∀ v ∈ f, 0 < w v)
    (hw₁ : ∑ v ∈ f, w v = 1) (hmem : ∑ v ∈ f, w v • v ∈ convexHull ℝ (g : Set E)) : f = g := by
  obtain ⟨hf2, s, hs, hfs⟩ := mem_edges.1 hf
  obtain ⟨hg2, t, ht, hgt⟩ := mem_edges.1 hg
  obtain ⟨W', hW', hW'z⟩ := exists_weight_of_mem_convexHull (x := id) (t := g) (by simpa using hmem)
  obtain ⟨hWt, hWtz⟩ := hW'.mono (x := id) hgt
  let W : E → ℝ := fun v => if v ∈ f then w v else 0
  have hWs : IsWeight s W := ⟨fun v => by
      simp only [W]; split_ifs with hv; exacts [(hw v hv).le, le_rfl],
    fun v hv => if_neg fun h => hv (hfs h),
    by simp [W, Finset.sum_ite_mem, Finset.inter_eq_right.2 hfs, hw₁]⟩
  have heq := hD.weight_eq hs ht hWs hWt (by
    simp only [id] at hW'z hWtz ⊢
    rw [hWtz, hW'z]
    simp [W, ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hfs])
  refine eq_of_subset_of_card_le (fun v hv => by_contra fun hvg => ?_) (by rw [hf2, hg2])
  have := congrFun heq v
  rw [hW'.eq_zero v hvg, show W v = w v from if_pos hv] at this
  exact (hw v hv).ne' this

/-- The midpoint of an edge lies on no other edge. -/
theorem IsEmbedded.edge_eq_of_midpoint_mem {D : Finset (Finset E)} (hD : IsEmbedded D id)
    {u v : E} {g : Finset E} (hf : ({u, v} : Finset E) ∈ edges D) (hg : g ∈ edges D)
    (hmem : (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v ∈ convexHull ℝ (g : Set E)) : {u, v} = g := by
  have hne : u ≠ v := fun e => by simpa [e] using (mem_edges.1 hf).1
  exact hD.edge_eq_of_mem_openFace hf hg (w := fun _ => 2⁻¹) (fun _ _ => by norm_num)
    (by rw [sum_pair hne]; norm_num) (by rwa [sum_pair hne])

/-- Edges of embedded triangles meet in the hull of their common ends. -/
theorem IsEmbedded.edge_inter {D : Finset (Finset E)} (hD : IsEmbedded D id) {e f : Finset E}
    (he : e ∈ edges D) (hf : f ∈ edges D) {z : E} (hze : z ∈ convexHull ℝ (e : Set E))
    (hzf : z ∈ convexHull ℝ (f : Set E)) : z ∈ convexHull ℝ ((e ∩ f : Finset E) : Set E) := by
  obtain ⟨-, s, hs, hes⟩ := mem_edges.1 he
  obtain ⟨-, t, ht, hft⟩ := mem_edges.1 hf
  obtain ⟨W, hW, hWz⟩ := exists_weight_of_mem_convexHull (x := id) (t := e) (by simpa using hze)
  obtain ⟨W', hW', hW'z⟩ := exists_weight_of_mem_convexHull (x := id) (t := f) (by simpa using hzf)
  obtain ⟨hWs, hWsz⟩ := hW.mono (x := id) hes
  obtain ⟨hWt, hWtz⟩ := hW'.mono (x := id) hft
  have heq := hD.weight_eq hs ht hWs hWt (by rw [hWsz, hWtz, hWz, hW'z])
  obtain ⟨hW₀, hW₀z⟩ := hW.restrict (x := id) inter_subset_left fun v hve hv => by
    rw [heq]
    exact hW'.eq_zero v fun hvf => hv (mem_inter.2 ⟨hve, hvf⟩)
  rw [← hWz, ← hW₀z]
  simpa using hW₀.sum_mem_convexHull id

/-- A point of the hull of the common ends of two edges is an end of both. -/
theorem mem_of_mem_convexHull_inter {e f : Finset E} (he : e.card = 2) (hf : f.card = 2)
    (hne : e ≠ f) {z : E} (hz : z ∈ convexHull ℝ ((e ∩ f : Finset E) : Set E)) :
    z ∈ e ∧ z ∈ f := by
  obtain hc | hc := Nat.lt_or_ge 1 (e ∩ f).card
  · refine absurd ?_ hne
    exact (eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega))
  rcases (e ∩ f).eq_empty_or_nonempty with h0 | ⟨c, hc'⟩
  · simp [h0] at hz
  · rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hc', fun y hy => card_le_one.1 hc y hy c hc'⟩,
      coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hz
    exact hz ▸ mem_inter.1 hc'

namespace IsCutSegment

open AffineMap (lineMap)

variable (h : IsCutSegment D p q) (hD : IsEmbedded D id)

open Classical in
/-- The places on the segment of the vertices. -/
private def times (D : Finset (Finset E)) (p q : E) : Finset ℝ :=
  if hne : p ≠ q then ((vertices D).preimage (lineMap p q)
    (AffineMap.lineMap_injective ℝ hne).injOn).filter (· ∈ Set.Icc (0 : ℝ) 1)
  else ∅

include h in
private theorem mem_times {t : ℝ} :
    t ∈ times D p q ↔ lineMap p q t ∈ vertices D ∧ t ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  simp [times, h.ne]

omit [DecidableEq E] in
include h in
private theorem mem_segment_iff {t : ℝ} :
    lineMap p q t ∈ segment ℝ p q ↔ t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [segment_eq_image_lineMap, (AffineMap.lineMap_injective ℝ h.ne).mem_set_image]

include h in
/-- The vertices of a triangle that carry a point of the segment lie on it. -/
private theorem exists_carriers {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ D, ∃ W : E → ℝ, ∃ τ : E → ℝ, IsWeight s W ∧
      ∑ v ∈ s, W v • v = lineMap p q t ∧ ∑ v ∈ s, W v * τ v = t ∧
      ∀ v, 0 < W v → v ∈ s ∧ τ v ∈ times D p q ∧ lineMap p q (τ v) = v := by
  have hz : lineMap p q t ∈ segment ℝ p q := h.mem_segment_iff.2 ht
  obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 (h.subset_space hz)
  obtain ⟨W, hW, hWz⟩ := exists_weight_of_mem_convexHull (x := id) (t := s) (by simpa using hzs)
  simp only [id] at hWz
  have hmem : ∀ v, ∃ τ : ℝ, 0 < W v → τ ∈ Set.Icc (0 : ℝ) 1 ∧ lineMap p q τ = v := fun v => by
    by_cases hv : 0 < W v
    · have := h.carried s hs W hW (hWz.symm ▸ hz) v hv
      rw [segment_eq_image_lineMap] at this
      obtain ⟨τ, hτ, e⟩ := this
      exact ⟨τ, fun _ => ⟨hτ, e⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose τ hτ using hmem
  refine ⟨s, hs, W, τ, hW, hWz, AffineMap.lineMap_injective ℝ h.ne ?_, fun v hv => ?_⟩
  · rw [← hWz]
    have : ∀ v ∈ s, W v • v = W v • p + (W v * τ v) • (q - p) := fun v _ => by
      rcases (hW.nonneg v).eq_or_lt with h0 | h0
      · simp [← h0]
      · conv_lhs => arg 2; rw [← (hτ v h0).2]
        rw [AffineMap.lineMap_apply_module']
        module
    rw [sum_congr rfl this, sum_add_distrib, ← sum_smul, ← sum_smul, hW.sum_eq,
      AffineMap.lineMap_apply_module']
    module
  · have hvs : v ∈ s := by_contra fun h => hv.ne' (hW.eq_zero v h)
    refine ⟨hvs, h.mem_times.2 ⟨?_, (hτ v hv).1⟩, (hτ v hv).2⟩
    rw [(hτ v hv).2]
    exact subset_vertices hs hvs

include h in
/-- The ends are vertices. -/
private theorem zero_mem_times : (0 : ℝ) ∈ times D p q := by
  obtain ⟨s, -, W, τ, hW, -, hsum, hτ⟩ := h.exists_carriers (Set.left_mem_Icc.2 zero_le_one)
  obtain ⟨v, hvs, hv⟩ : ∃ v ∈ s, 0 < W v := by
    by_contra! hc
    exact zero_ne_one ((sum_eq_zero fun v hv => le_antisymm (hc v hv) (hW.nonneg v)).symm.trans
      hW.sum_eq)
  have hnn : ∀ u ∈ s, 0 ≤ W u * τ u := fun u hu => by
    rcases (hW.nonneg u).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_nonneg h0.le (h.mem_times.1 (hτ u h0).2.1).2.1
  have := (sum_eq_zero_iff_of_nonneg hnn).1 hsum v hvs
  rw [mul_eq_zero, or_iff_right hv.ne'] at this
  exact this ▸ (hτ v hv).2.1

include h in
/-- The far end is a vertex. -/
private theorem one_mem_times : (1 : ℝ) ∈ times D p q := by
  have := h.symm.zero_mem_times
  rw [h.symm.mem_times, AffineMap.lineMap_apply_zero] at this
  exact h.mem_times.2 ⟨by rw [AffineMap.lineMap_apply_one]; exact this.1, by norm_num⟩

/-- Consecutive places. -/
private def Next (D : Finset (Finset E)) (p q : E) (a b : ℝ) : Prop :=
  a ∈ times D p q ∧ b ∈ times D p q ∧ a < b ∧ ∀ c ∈ times D p q, c ≤ a ∨ b ≤ c

include h hD in
/-- Consecutive places span an edge. -/
private theorem Next.mem_subedges {a b : ℝ} (hab : Next D p q a b) :
    ({lineMap p q a, lineMap p q b} : Finset E) ∈ subedges D p q := by
  obtain ⟨ha, hb, hlt, hbet⟩ := hab
  obtain ⟨ha', ha01⟩ := h.mem_times.1 ha
  obtain ⟨hb', hb01⟩ := h.mem_times.1 hb
  set m := (a + b) / 2 with hm
  obtain ⟨s, hs, W, τ, hW, -, hsum, hτ⟩ := h.exists_carriers (t := m)
    ⟨by linarith [ha01.1, hb01.1], by linarith [ha01.2, hb01.2]⟩
  have hnot : ∀ v, 0 < W v → τ v ≤ a ∨ b ≤ τ v := fun v hv => hbet _ (hτ v hv).2.1
  -- carriers on both sides
  have hsum' : ∑ v ∈ s, W v * (τ v - m) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hW.sum_eq, hsum, one_mul, sub_self]
  obtain ⟨v, hv, hva⟩ : ∃ v, 0 < W v ∧ τ v ≤ a := by
    by_contra! hc
    obtain ⟨v, hvs, hv⟩ : ∃ v ∈ s, 0 < W v := by
      by_contra! hc
      exact zero_ne_one ((sum_eq_zero fun v hv => le_antisymm (hc v hv) (hW.nonneg v)).symm.trans
        hW.sum_eq)
    refine hsum'.not_gt (sum_pos' (fun u hu => ?_) ⟨v, hvs, mul_pos hv ?_⟩)
    · rcases (hW.nonneg u).eq_or_lt with h0 | h0
      · simp [← h0]
      · have := (hnot u h0).resolve_left (hc u h0).not_ge
        exact mul_nonneg h0.le (by linarith)
    · have := (hnot v hv).resolve_left (hc v hv).not_ge
      linarith
  obtain ⟨w, hw, hwb⟩ : ∃ w, 0 < W w ∧ b ≤ τ w := by
    by_contra! hc
    refine hsum'.not_lt (sum_neg' (fun u hu => ?_) ⟨v, (hτ v hv).1, ?_⟩)
    · rcases (hW.nonneg u).eq_or_lt with h0 | h0
      · simp [← h0]
      · have := (hnot u h0).resolve_right (hc u h0).not_ge
        exact mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith)
    · exact mul_neg_of_pos_of_neg hv (by linarith)
  have hvw : v ≠ w := fun e => by rw [e] at hva; linarith
  have hf : ({v, w} : Finset E) ⊆ s := by simp [insert_subset_iff, (hτ v hv).1, (hτ w hw).1]
  have hfe : ({v, w} : Finset E) ∈ edges D := mem_edges.2 ⟨card_pair hvw, s, hs, hf⟩
  -- a vertex on this edge is one of its ends
  have hend : ∀ c, c ∈ times D p q → c ∈ Set.Icc (τ v) (τ w) → c = τ v ∨ c = τ w := by
    intro c hc hcI
    have hmem : lineMap p q c ∈ convexHull ℝ (({v, w} : Finset E) : Set E) := by
      rw [coe_pair, convexHull_pair, ← (hτ v hv).2.2, ← (hτ w hw).2.2,
        ← image_segment ℝ (lineMap p q) _ _,
        segment_eq_Icc (hva.trans (hlt.le.trans hwb))]
      exact Set.mem_image_of_mem _ hcI
    obtain ⟨u, hu, hcu⟩ := mem_vertices.1 (h.mem_times.1 hc).1
    have hint := hD.convexHull_inter u hu s hs
      ⟨subset_convexHull ℝ _ ⟨_, hcu, rfl⟩, by
        simpa using convexHull_mono (coe_subset.2 hf) hmem⟩
    have hcs := (mem_inter.1 (hD.mem_of_mem_convexHull hu inter_subset_left hcu hint)).2
    have := hD.mem_of_mem_convexHull hs hf hcs (by simpa using hmem)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact .inl (AffineMap.lineMap_injective ℝ h.ne (e.trans (hτ v hv).2.2.symm))
    · exact .inr (AffineMap.lineMap_injective ℝ h.ne (e.trans (hτ w hw).2.2.symm))
  have hav : a = τ v := (hend a ha ⟨hva, by linarith⟩).resolve_right (by intro e; linarith)
  have hbw : b = τ w := (hend b hb ⟨by linarith, hwb⟩).resolve_left (by intro e; linarith)
  rw [hav, hbw, (hτ v hv).2.2, (hτ w hw).2.2]
  refine PLDisc.mem_subedges.2 ⟨hfe, ?_⟩
  rw [coe_pair, Set.insert_subset_iff, Set.singleton_subset_iff]
  have := fun u hu => h.mem_segment_iff.2 (h.mem_times.1 (hτ u hu).2.1).2
  exact ⟨(hτ v hv).2.2 ▸ this v hv, (hτ w hw).2.2 ▸ this w hw⟩

include h hD in
/-- An edge inside the segment joins consecutive places. -/
private theorem exists_next {f : Finset E} (hf : f ∈ subedges D p q) :
    ∃ a b, Next D p q a b ∧ f = {lineMap p q a, lineMap p q b} := by
  obtain ⟨hfe, hfseg⟩ := PLDisc.mem_subedges.1 hf
  obtain ⟨hf2, s, hs, hfs⟩ := mem_edges.1 hfe
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hf2
  simp only [coe_pair, Set.insert_subset_iff, Set.singleton_subset_iff,
    segment_eq_image_lineMap] at hfseg
  obtain ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩ := hfseg
  wlog hlt : a < b generalizing a b
  · have hne : a ≠ b := fun e => huv (by rw [e])
    have hswap : ({lineMap p q b, lineMap p q a} : Finset E) =
        {lineMap p q a, lineMap p q b} := pair_comm _ _
    obtain ⟨x, y, hxy, e⟩ := this b hb a ha huv.symm (hswap ▸ hf) (hswap ▸ hfe) (hswap ▸ hf2)
      (hswap ▸ hfs) (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    exact ⟨x, y, hxy, hswap ▸ e⟩
  have hmem : ∀ c ∈ ({a, b} : Set ℝ), c ∈ times D p q := by
    rintro c (rfl | rfl) <;> refine h.mem_times.2 ⟨subset_vertices hs (hfs (by simp)), ?_⟩ <;>
      assumption
  refine ⟨a, b, ⟨hmem a (by simp), hmem b (by simp), hlt, fun c hc => ?_⟩, rfl⟩
  by_contra! hc'
  have hcI : lineMap p q c ∈
      convexHull ℝ (({lineMap p q a, lineMap p q b} : Finset E) : Set E) := by
    rw [coe_pair, convexHull_pair, ← image_segment ℝ (lineMap p q) _ _, segment_eq_Icc hlt.le]
    exact Set.mem_image_of_mem _ ⟨hc'.1.le, hc'.2.le⟩
  obtain ⟨t, ht, hct⟩ := mem_vertices.1 (h.mem_times.1 hc).1
  have hint := hD.convexHull_inter t ht s hs
    ⟨subset_convexHull ℝ _ ⟨_, hct, rfl⟩, by simpa using convexHull_mono (coe_subset.2 hfs) hcI⟩
  have hcs := (mem_inter.1 (hD.mem_of_mem_convexHull ht inter_subset_left hct hint)).2
  have := hD.mem_of_mem_convexHull hs hfs hcs (by simpa using hcI)
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with e | e <;> have := AffineMap.lineMap_injective ℝ h.ne e <;> linarith

include h in
/-- A place before the last has one after it. -/
private theorem exists_next_after {a : ℝ} (ha : a ∈ times D p q) (ha1 : a < 1) :
    ∃ b, Next D p q a b := by
  classical
  set R := (times D p q).filter (a < ·)
  have hR : R.Nonempty := ⟨1, mem_filter.2 ⟨h.one_mem_times, ha1⟩⟩
  obtain ⟨hb, hab⟩ := mem_filter.1 (R.min'_mem hR)
  refine ⟨R.min' hR, ha, hb, hab, fun c hc => ?_⟩
  by_cases hca : c ≤ a
  · exact .inl hca
  · exact .inr (R.min'_le c (mem_filter.2 ⟨hc, not_le.1 hca⟩))

include h in
/-- A place after the first has one before it. -/
private theorem exists_next_before {b : ℝ} (hb : b ∈ times D p q) (hb0 : 0 < b) :
    ∃ a, Next D p q a b := by
  classical
  set R := (times D p q).filter (· < b)
  have hR : R.Nonempty := ⟨0, mem_filter.2 ⟨h.zero_mem_times, hb0⟩⟩
  obtain ⟨ha, hab⟩ := mem_filter.1 (R.max'_mem hR)
  refine ⟨R.max' hR, ha, hb, hab, fun c hc => ?_⟩
  by_cases hcb : b ≤ c
  · exact .inr hcb
  · exact .inl (R.le_max' c (mem_filter.2 ⟨hc, not_le.1 hcb⟩))

include h hD in
/-- **At the near end there is one edge.** -/
theorem card_subedges_at_end : ((subedges D p q).filter (p ∈ ·)).card = 1 := by
  obtain ⟨b, hb⟩ := h.exists_next_after h.zero_mem_times zero_lt_one
  refine card_eq_one.2 ⟨{lineMap p q (0 : ℝ), lineMap p q b}, ?_⟩
  ext f
  simp only [mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hf, hpf⟩
    obtain ⟨a, c, ⟨ha, hc, hac, hbet⟩, rfl⟩ := h.exists_next hD hf
    have hp : p = lineMap p q (0 : ℝ) := (AffineMap.lineMap_apply_zero p q).symm
    have h0 : a = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpf
      rcases hpf with e | e <;>
        have := AffineMap.lineMap_injective ℝ h.ne (e.symm.trans hp) <;>
        linarith [(h.mem_times.1 ha).2.1]
    subst h0
    have : c = b := le_antisymm
      ((hbet b hb.2.1).resolve_left hb.2.2.1.not_ge)
      ((hb.2.2.2 c hc).resolve_left hac.not_ge)
    rw [this]
  · rintro rfl
    exact ⟨hb.mem_subedges h hD, by simp⟩

include h hD in
/-- **Inside there are two.** -/
theorem card_subedges_at_inner {f : Finset E} (hf : f ∈ subedges D p q) (hx : x ∈ f)
    (hxp : x ≠ p) (hxq : x ≠ q) : ((subedges D p q).filter (x ∈ ·)).card = 2 := by
  obtain ⟨a₀, b₀, hab, rfl⟩ := h.exists_next hD hf
  obtain ⟨m, hm, rfl⟩ : ∃ m ∈ times D p q, lineMap p q m = x := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [⟨a₀, hab.1, rfl⟩, ⟨b₀, hab.2.1, rfl⟩]
  have hm0 : 0 < m := (h.mem_times.1 hm).2.1.lt_of_ne fun e => hxp (by rw [← e]; simp)
  have hm1 : m < 1 := (h.mem_times.1 hm).2.2.lt_of_ne fun e => hxq (by rw [e]; simp)
  obtain ⟨a, ha⟩ := h.exists_next_before hm hm0
  obtain ⟨b, hb⟩ := h.exists_next_after hm hm1
  have inj := AffineMap.lineMap_injective ℝ h.ne
  refine card_eq_two.2 ⟨{lineMap p q a, lineMap p q m}, {lineMap p q m, lineMap p q b}, ?_, ?_⟩
  · intro e
    have : lineMap p q b ∈ ({lineMap p q a, lineMap p q m} : Finset E) := e ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, inj.eq_iff] at this
    rcases this with e | e <;> linarith [ha.2.2.1, hb.2.2.1]
  ext g
  simp only [mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hg, hxg⟩
    obtain ⟨c, d, ⟨hc, hd, hcd, hbet⟩, rfl⟩ := h.exists_next hD hg
    simp only [Finset.mem_insert, Finset.mem_singleton, inj.eq_iff] at hxg
    rcases hxg with rfl | rfl
    · refine .inr ?_
      rw [show d = b from le_antisymm ((hbet b hb.2.1).resolve_left hb.2.2.1.not_ge)
        ((hb.2.2.2 d hd).resolve_left hcd.not_ge)]
    · refine .inl ?_
      rw [show c = a from le_antisymm ((ha.2.2.2 c hc).resolve_right hcd.not_ge)
        ((hbet a ha.1).resolve_right ha.2.2.1.not_ge)]
  · rintro (rfl | rfl)
    exacts [⟨ha.mem_subedges h hD, by simp⟩, ⟨hb.mem_subedges h hD, by simp⟩]

include h hD in
/-- The edges join the first end to each place. -/
private theorem linked_time {t₀ : ℝ} (ht₀ : t₀ ∈ times D p q) :
    Relation.ReflTransGen (EdgeLinked (subedges D p q)) p (lineMap p q t₀) := by
  classical
  suffices key : ∀ n, ∀ t ∈ times D p q, ((times D p q).filter (· < t)).card = n →
      Relation.ReflTransGen (EdgeLinked (subedges D p q)) p (lineMap p q t) from
    key _ t₀ ht₀ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hn
    rcases (h.mem_times.1 ht).2.1.eq_or_lt with rfl | ht0
    · rw [AffineMap.lineMap_apply_zero]
    obtain ⟨a, ha⟩ := h.exists_next_before ht ht0
    have hlt : ((times D p q).filter (· < a)).card < n := by
      rw [← hn]
      refine card_lt_card ((Finset.ssubset_iff_of_subset fun c hc => ?_).2
        ⟨a, mem_filter.2 ⟨ha.1, ha.2.2.1⟩, fun hc => lt_irrefl a (mem_filter.1 hc).2⟩)
      exact mem_filter.2 ⟨(mem_filter.1 hc).1, (mem_filter.1 hc).2.trans ha.2.2.1⟩
    exact (ih _ hlt a ha.1 rfl).tail ⟨_, ha.mem_subedges h hD, by simp, by simp⟩

include h hD in
/-- **The edges join the ends.** -/
theorem linked : Relation.ReflTransGen (EdgeLinked (subedges D p q)) p q := by
  simpa using h.linked_time hD h.one_mem_times

include h hD in
/-- The edges join the first end to each of their vertices. -/
theorem linked_of_mem {f : Finset E} (hf : f ∈ subedges D p q) (hx : x ∈ f) :
    Relation.ReflTransGen (EdgeLinked (subedges D p q)) p x := by
  obtain ⟨a, b, hab, rfl⟩ := h.exists_next hD hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [h.linked_time hD hab.1, h.linked_time hD hab.2.1]

end IsCutSegment

end Canon.PLDisc
