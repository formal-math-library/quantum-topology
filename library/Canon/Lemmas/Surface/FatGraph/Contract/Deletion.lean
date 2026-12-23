/-
A fat map followed by the collapse of an edge of its target.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.KeptStrands

/-!
# Deleting the letters of a collapsed edge

If every image of a fat map has a letter off the edge `e`, then deleting the letters of `e` gives
a fat map to the graph in which `e` is collapsed.  The strands at the new vertex are joined by
runs of inner pieces and chords over `e`, which do not separate strands off `e`, so they neither
cross nor change their cyclic order.

## Main definitions

* `Surface.FatGraph.FatMap.collapseEdge`: the fat map to the collapsed graph.

## Main results

* `Surface.FatGraph.FatMap.map_val_collapseEdge_word`: its words are the given ones, filtered.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G K : FatGraph} {e : G.Dart}

/-- Strands in cyclic order lie over one vertex, for any order over the darts. -/
theorem sameVertex_over_of_cycBtw_rel {word : K.Dart → List G.Dart}
    {lt : Strand word → Strand word → Prop} {x y z : Strand word} (h : CycBtw lt x y z) :
    G.SameVertex x.over y.over ∧ G.SameVertex x.over z.over := by
  rcases h with h | ⟨o, -, h, -⟩ | ⟨o, -, h, -⟩ | ⟨o, -, h, -⟩ | ⟨o, o', -⟩
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨by rw [o], h⟩
  · exact ⟨h, by rw [← o]; exact h⟩
  · exact ⟨h, by rw [o]⟩
  · exact ⟨by rw [o], by rw [o, o']⟩

namespace FatMap

variable (g : FatMap K G) (he : G.IsCollapsibleEdge e)

/-- The first strand which stays is joined to the first strand of its dart. -/
theorem isJoined_leg (s : Strand (g.deleteWord he)) (h : (s.2 : ℕ) = 0) :
    (G.AtEnds e (g.first s.1).over ↔ G.AtEnds e (g.keepStrand he s).over) ∧
      g.IsJoined e (g.first s.1) (g.keepStrand he s) ∧
      (¬ G.AtEnds e (g.keepStrand he s).over → g.keepStrand he s = g.first s.1) := by
  obtain ⟨h₁, h₂⟩ := g.isJoined_run (e := e) (d := s.1) (Nat.zero_le _) (g.keepStrand he s).2.2
    fun k hk _ => g.onEdge_of_lt_keepStrand he (t := s)
      (s := g.strandAt s.1 k (hk.trans (g.keepStrand he s).2.2)) rfl hk fun u _ hu => by omega
  refine ⟨?_, h₂, fun hn => ?_⟩
  · rcases h₁ with k | ⟨k, k'⟩
    · rw [show g.first s.1 = g.keepStrand he s from FatMap.strand_ext rfl k]
    · exact iff_of_true k k'
  · rcases h₁ with k | ⟨-, k⟩
    · exact (FatMap.strand_ext rfl k : g.first s.1 = g.keepStrand he s).symm
    · exact absurd k hn

/-- Letters which follow each other after the deletion are joined. -/
theorem isJoined_segment {s t : Strand (g.deleteWord he)} (hs : (s.2 : ℕ) ≠ 0)
    (ht : t.1 = K.τ s.1) (hst : (s.2 : ℕ) + t.2 = (g.deleteWord he s.1).length) :
    ((g.keepStrand he s).2 : ℕ) ≠ 0 ∧
      (G.AtEnds e (g.keepStrand he s).over ↔ G.AtEnds e (g.keepStrand he t).over) ∧
      (G.AtEnds e (g.keepStrand he s).over →
        g.IsJoined e (g.keepStrand he s) (g.keepStrand he t)) ∧
      (¬ G.AtEnds e (g.keepStrand he s).over →
        (g.keepStrand he s).SameVertex (g.keepStrand he t)) := by
  obtain ⟨d, i, hi⟩ := s
  obtain ⟨d', j⟩ := t
  simp only at ht hst hs
  subst ht
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  let u : Strand (g.deleteWord he) := ⟨d, ⟨k, by omega⟩⟩
  have hrev : u.IsRev ⟨K.τ d, j⟩ := ⟨rfl, by simp only [u]; omega⟩
  obtain ⟨-, hr⟩ := g.keepStrand_isRev he hrev
  have hlt := g.keepStrand_lt_of_lt he (s := u) (t := ⟨d, ⟨k + 1, hi⟩⟩) rfl (Nat.lt_succ_self k)
  set s' := g.keepStrand he ⟨d, ⟨k + 1, hi⟩⟩ with hs'
  set t' := g.keepStrand he ⟨K.τ d, j⟩ with ht'
  have hd : s'.1 = d := rfl
  have hb : ((g.keepStrand he u).2 : ℕ) + 1 < (g.word d).length :=
    lt_of_le_of_lt hlt s'.2.2
  obtain ⟨h₁, h₂⟩ := g.isJoined_run (e := e) (d := d) hlt s'.2.2 fun m hm hlow =>
    g.onEdge_of_lt_keepStrand he (t := ⟨d, ⟨k + 1, hi⟩⟩)
      (s := g.strandAt d m (hm.trans s'.2.2)) rfl hm fun v hv hv' => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hv' | hv'
        · exact ((g.keepStrand_lt_of_lt he (s := v) (t := u) hv hv').trans hlow)
        · rw [FatMap.strand_ext (t := u) hv hv']
          exact hlow
  have hsv : (g.strandAt d (((g.keepStrand he u).2 : ℕ) + 1) hb).SameVertex t' := by
    refine Or.inr ⟨Nat.succ_ne_zero _, Or.inr ⟨rfl, ?_⟩⟩
    have hr' : ((g.keepStrand he u).2 : ℕ) + t'.2 + 1 = (g.word d).length := hr
    simp only [strandAt]
    omega
  refine ⟨Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt hlt), ?_⟩
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩
  · have heq : g.strandAt d (((g.keepStrand he u).2 : ℕ) + 1) hb = s' := FatMap.strand_ext rfl h₁
    rw [heq] at hsv
    exact ⟨atEnds_congr (g.sameVertex_over hsv),
      fun h => IsJoined.of_piece hsv (Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt hlt)) h,
      fun _ => hsv⟩
  · exact ⟨iff_of_true h₁' ((atEnds_congr (g.sameVertex_over hsv)).1 h₁),
      fun _ => h₂.symm.trans (IsJoined.of_piece hsv (Nat.succ_ne_zero _) h₁),
      fun h => absurd h₁' h⟩

/-- Strands at one vertex of the new subdivided source, away from the ends of the edge. -/
theorem sameVertex_keepStrand_of_not_atEnds {s t : Strand (g.deleteWord he)}
    (h : s.SameVertex t) (hn : ¬ G.AtEnds e (g.keepStrand he s).over) :
    (g.keepStrand he s).SameVertex (g.keepStrand he t) ∧
      (((g.keepStrand he s).2 : ℕ) = 0 ↔ (s.2 : ℕ) = 0) := by
  rcases h with ⟨hs, ht, hv⟩ | ⟨hs, h⟩
  · have e₁ := (g.isJoined_leg he s hs).2.2 hn
    have hn' : ¬ G.AtEnds e (g.keepStrand he t).over := fun k => hn
      ((g.isJoined_leg he s hs).1.1 ((atEnds_congr (g.sameVertex_over
        (Or.inl ⟨rfl, rfl, hv⟩ : (g.first s.1).SameVertex (g.first t.1)))).2
          ((g.isJoined_leg he t ht).1.2 k)))
    rw [e₁, (g.isJoined_leg he t ht).2.2 hn']
    exact ⟨Or.inl ⟨rfl, rfl, hv⟩, iff_of_true rfl hs⟩
  · rcases h with rfl | ⟨h₁, h₂⟩
    · refine ⟨g.strandSameVertex_refl _, iff_of_false (fun k => ?_) hs⟩
      have := g.keepStrand_lt_of_lt he
        (s := ⟨s.1, ⟨0, Nat.zero_lt_of_lt s.2.2⟩⟩) (t := s) rfl (Nat.pos_of_ne_zero hs)
      omega
    · obtain ⟨k₁, -, -, k₄⟩ := g.isJoined_segment he hs h₁ h₂
      exact ⟨k₄ hn, iff_of_false k₁ hs⟩

/-- Strands at one vertex of the new subdivided source, at the ends of the edge, are joined to
two strands at one vertex of the given one: to themselves, or to the first strands. -/
theorem exists_isJoined_of_sameVertex {s t : Strand (g.deleteWord he)}
    (h : s.SameVertex t) (hn : G.AtEnds e (g.keepStrand he s).over) :
    G.AtEnds e (g.keepStrand he t).over ∧ ∃ x y : g.Strands, x.SameVertex y ∧
      G.AtEnds e x.over ∧ g.IsJoined e x (g.keepStrand he s) ∧
      g.IsJoined e y (g.keepStrand he t) ∧
      (x = y ∨ ((s.2 : ℕ) = 0 ∧ (t.2 : ℕ) = 0 ∧ x = g.first s.1 ∧ y = g.first t.1)) := by
  rcases h with ⟨hs, ht, hv⟩ | ⟨hs, rfl | ⟨h₁, h₂⟩⟩
  · obtain ⟨k₁, k₂, -⟩ := g.isJoined_leg he s hs
    obtain ⟨l₁, l₂, -⟩ := g.isJoined_leg he t ht
    have hst : (g.first s.1).SameVertex (g.first t.1) := Or.inl ⟨rfl, rfl, hv⟩
    exact ⟨l₁.1 ((atEnds_congr (g.sameVertex_over hst)).1 (k₁.2 hn)), _, _, hst, k₁.2 hn, k₂, l₂,
      Or.inr ⟨hs, ht, rfl, rfl⟩⟩
  · exact ⟨hn, _, _, g.strandSameVertex_refl _, hn, IsJoined.refl _, IsJoined.refl _,
      Or.inl rfl⟩
  · obtain ⟨-, k₂, k₃, -⟩ := g.isJoined_segment he hs h₁ h₂
    exact ⟨k₂.1 hn, _, _, g.strandSameVertex_refl _, hn, IsJoined.refl _, k₃ hn,
      Or.inl rfl⟩

/-- Over the new vertex the cyclic order is that of the positions of the given strands. -/
theorem cycBtw_delete_iff_cyclic {x y z : Strand (g.deleteWord he)}
    (hx : G.AtEnds e (g.keepStrand he x).over) (hy : G.AtEnds e (g.keepStrand he y).over)
    (hz : G.AtEnds e (g.keepStrand he z).over) :
    CycBtw (fun s t => g.lt (g.keepStrand he s) (g.keepStrand he t)) x y z ↔
      Cyclic (g.endPos e) (g.keepStrand he x) (g.keepStrand he y) (g.keepStrand he z) := by
  rw [over_keepStrand] at hx hy hz
  refine cycBtw_iff_cyclic_of_key (H := G.collapseEdge he)
    (key := fun w => G.endKey e w.1) (P := {w | G.AtEnds e w.1})
    (fun v hv w hw h => Subtype.ext (he.endKey_injOn hv hw h))
    (fun s => g.endPos e (g.keepStrand he s)) (fun s t _ _ h => ?_) (fun s t _ h => ?_)
    hx hy hz (he.sameVertex_iff.2 (Or.inr ⟨hx, hy⟩)) (he.sameVertex_iff.2 (Or.inr ⟨hx, hz⟩)) ?_
  · refine g.endPos_lt_of_endKey_lt _ _ ?_
    rwa [over_keepStrand, over_keepStrand]
  · exact g.lt_iff_endPos _ _ (by rw [over_keepStrand, over_keepStrand, h])
  · rw [he.btw_iff, he.sameVertex_iff, he.sameVertex_iff]
    simp [hx, hy, hz, Cyclic]

/-- Away from the ends of the edge the cyclic order is the given one. -/
theorem cycBtw_delete_iff {x y z : Strand (g.deleteWord he)}
    (hx : ¬ G.AtEnds e (g.keepStrand he x).over) :
    CycBtw (fun s t => g.lt (g.keepStrand he s) (g.keepStrand he t)) x y z ↔
      CycBtw g.lt (g.keepStrand he x) (g.keepStrand he y) (g.keepStrand he z) := by
  rw [over_keepStrand] at hx
  simp [CycBtw, over_keepStrand, he.btw_iff, he.sameVertex_iff, hx, Subtype.ext_iff]

variable (hne : ∀ d, ∃ x ∈ g.word d, ¬ G.OnEdge e x)

/-- The first strand which stays. -/
def firstKept (d : K.Dart) : Strand (g.deleteWord he) :=
  ⟨d, ⟨0, List.length_pos_of_ne_nil (keptWord_ne_nil he (hne d))⟩⟩

theorem over_firstKept (d : K.Dart) :
    (g.keepStrand he (g.firstKept he hne d)).over =
      ((g.deleteWord he d).head (keptWord_ne_nil he (hne d))).1 := by
  rw [over_keepStrand, List.head_eq_getElem]
  rfl

/-- The new image of a vertex lies at the old one, or both lie at the ends of the edge. -/
theorem sameVertex_or_atEnds_base (d : K.Dart) :
    G.SameVertex (g.keepStrand he (g.firstKept he hne d)).over (g.base d) ∨
      (G.AtEnds e (g.keepStrand he (g.firstKept he hne d)).over ∧ G.AtEnds e (g.base d)) := by
  have h0 : ((g.firstKept he hne d).2 : ℕ) = 0 := rfl
  obtain ⟨h₁, -, h₃⟩ := g.isJoined_leg he (g.firstKept he hne d) h0
  have hb : (g.first d).over = g.base d := g.over_first d
  rw [← hb]
  by_cases h : G.AtEnds e (g.keepStrand he (g.firstKept he hne d)).over
  · exact Or.inr ⟨h, h₁.2 h⟩
  · refine Or.inl ?_
    rw [h₃ h]
    exact SameVertex.refl _ _

theorem sameVertex_head_iff {d d' : K.Dart} :
    (G.collapseEdge he).SameVertex ((g.deleteWord he d).head (keptWord_ne_nil he (hne d)))
        ((g.deleteWord he d').head (keptWord_ne_nil he (hne d'))) ↔
      G.SameVertex (g.base d) (g.base d') ∨ (G.AtEnds e (g.base d) ∧ G.AtEnds e (g.base d')) := by
  rw [he.sameVertex_iff, ← g.over_firstKept he hne, ← g.over_firstKept he hne]
  rcases g.sameVertex_or_atEnds_base he hne d with h | ⟨h, h'⟩ <;>
    rcases g.sameVertex_or_atEnds_base he hne d' with k | ⟨k, k'⟩
  · rw [atEnds_congr h, atEnds_congr k]
    exact or_congr_left ⟨fun l => h.symm.trans (l.trans k), fun l => h.trans (l.trans k.symm)⟩
  · rw [atEnds_congr h]
    simp only [k, k', and_true]
    exact ⟨fun l => Or.inr (l.elim (fun l => (atEnds_congr (h.symm.trans l)).2 k) id),
      fun l => Or.inr (l.elim (fun l => (atEnds_congr l).2 k') id)⟩
  · rw [atEnds_congr k]
    simp only [h, h', true_and]
    exact ⟨fun l => Or.inr (l.elim (fun l => (atEnds_congr (l.trans k)).1 h) id),
      fun l => Or.inr (l.elim (fun l => (atEnds_congr l).1 h') id)⟩
  · simp [h, h', k, k']

theorem isWalk_keptWord {u v : G.Dart} {l : List G.Dart} (h : G.IsWalk u l v)
    {a b : (G.collapseEdge he).Dart}
    (ha : G.SameVertex a.1 u ∨ (G.AtEnds e a.1 ∧ G.AtEnds e u))
    (hb : G.SameVertex b.1 v ∨ (G.AtEnds e b.1 ∧ G.AtEnds e v)) :
    (G.collapseEdge he).IsWalk a (keptWord he l) b := by
  induction l generalizing u a with
  | nil =>
    refine he.sameVertex_iff.2 ?_
    rcases ha with ha | ⟨ha, ha'⟩ <;> rcases hb with hb | ⟨hb, hb'⟩
    · exact Or.inl (ha.trans (SameVertex.trans h hb.symm))
    · exact Or.inr ⟨(atEnds_congr (ha.trans h)).2 hb', hb⟩
    · exact Or.inr ⟨ha, (atEnds_congr (SameVertex.trans h hb.symm)).1 ha'⟩
    · exact Or.inr ⟨ha, hb⟩
  | cons x l ih =>
    by_cases hx : G.OnEdge e x
    · rw [show keptWord he (x :: l) = keptWord he l by simp [keptWord, hx]]
      refine ih h.2 (Or.inr ⟨?_, atEnds_of_onEdge hx.τ⟩)
      exact ha.elim (fun ha => (atEnds_congr (ha.trans h.1)).2 (atEnds_of_onEdge hx)) And.left
    · rw [show keptWord he (x :: l) = ⟨x, hx⟩ :: keptWord he l by simp [keptWord, hx]]
      refine ⟨he.sameVertex_iff.2 ?_, ih h.2 (Or.inl (SameVertex.refl _ _))⟩
      exact ha.imp (fun ha => ha.trans h.1)
        fun ⟨ha, ha'⟩ => ⟨ha, (atEnds_congr h.1).1 ha'⟩

/-- The fat map followed by the collapse of the edge `e`: the letters of `e` are deleted. -/
@[reducible] def collapseEdge : FatMap K (G.collapseEdge he) where
  base d := (g.deleteWord he d).head (keptWord_ne_nil he (hne d))
  word := g.deleteWord he
  base_σ d := (g.sameVertex_head_iff he hne).2 (Or.inl (g.base_σ d))
  word_τ d := by
    show keptWord he (g.word (K.τ d)) = _
    rw [g.word_τ, keptWord_revWalk]
  isWalk d := by
    have h₁ := g.sameVertex_or_atEnds_base he hne d
    have h₂ := g.sameVertex_or_atEnds_base he hne (K.τ d)
    rw [g.over_firstKept he hne] at h₁ h₂
    exact isWalk_keptWord he (g.isWalk d) h₁ h₂
  word_ne_nil d := keptWord_ne_nil he (hne d)
  base_eq _ := rfl
  lt s t := g.lt (g.keepStrand he s) (g.keepStrand he t)
  lt_over s t h := Subtype.ext (by
    rw [← g.over_keepStrand he, ← g.over_keepStrand he]
    exact g.lt_over _ _ h)
  lt_irrefl s := g.lt_irrefl _
  lt_trans s t u := g.lt_trans _ _ _
  lt_total s t h hne' := g.lt_total _ _ (by rw [over_keepStrand, over_keepStrand, h])
    ((g.keepStrand_injective he).ne hne')
  lt_rev s t s' t' hs ht := g.lt_rev _ _ _ _ (g.keepStrand_isRev he hs) (g.keepStrand_isRev he ht)
  ordered a b c ha hb hc h := by
    obtain ⟨la, ja, ea⟩ := g.isJoined_leg he a ha
    obtain ⟨lb, jb, eb⟩ := g.isJoined_leg he b hb
    obtain ⟨lc, jc, ec⟩ := g.isJoined_leg he c hc
    have old := g.ordered (g.first a.1) (g.first b.1) (g.first c.1) rfl rfl rfl h
    have hab : (g.first a.1).SameVertex (g.first b.1) := Or.inl ⟨rfl, rfl, h.1⟩
    have hac : (g.first a.1).SameVertex (g.first c.1) := Or.inl ⟨rfl, rfl, h.2.1⟩
    by_cases hn : G.AtEnds e (g.keepStrand he a).over
    · have hA := la.2 hn
      have hB := (atEnds_congr (g.sameVertex_over hab)).1 hA
      have hC := (atEnds_congr (g.sameVertex_over hac)).1 hA
      rw [g.cycBtw_iff_endPos he hA (g.sameVertex_over hab) (g.sameVertex_over hac),
        cyclic_iff_orderPairing] at old
      rw [g.cycBtw_delete_iff_cyclic he hn (lb.1 hB) (lc.1 hC), cyclic_iff_orderPairing,
        IsJoined.orderPairing_eq g he hab hac hA hA hn (g.not_onEdge_keepStrand he a) (lb.1 hB)
          (g.not_onEdge_keepStrand he b) hn (g.not_onEdge_keepStrand he a) (lc.1 hC)
          (g.not_onEdge_keepStrand he c) ja jb ja jc]
      exact old
    · have hA : ¬ G.AtEnds e (g.first a.1).over := fun k => hn (la.1 k)
      rw [g.cycBtw_delete_iff he hn, ea hn,
        eb fun k => hA ((atEnds_congr (g.sameVertex_over hab)).2 (lb.2 k)),
        ec fun k => hA ((atEnds_congr (g.sameVertex_over hac)).2 (lc.2 k))]
      exact old
  noncrossing a b c d hac hbd hab h₁ h₂ := by
    have hov := sameVertex_over_of_cycBtw_rel h₁
    rw [he.sameVertex_iff, he.sameVertex_iff, ← g.over_keepStrand he, ← g.over_keepStrand he,
      ← g.over_keepStrand he] at hov
    by_cases hn : G.AtEnds e (g.keepStrand he a).over
    · have hB : G.AtEnds e (g.keepStrand he b).over :=
        hov.1.elim (fun k => (atEnds_congr k).1 hn) And.right
      obtain ⟨hC, x, y, hxy, hx, jx, jy, hxy'⟩ := g.exists_isJoined_of_sameVertex he hac hn
      obtain ⟨hD, x', y', hxy₂, hx', jx', jy', hxy₂'⟩ :=
        g.exists_isJoined_of_sameVertex he hbd hB
      rw [g.cycBtw_delete_iff_cyclic he hn hB hC] at h₁
      rw [g.cycBtw_delete_iff_cyclic he hC hD hn] at h₂
      refine not_cyclic_of_orderPairing _ ?_ h₁ h₂
      rw [IsJoined.orderPairing_eq g he hxy hxy₂ hx hx' hn (g.not_onEdge_keepStrand he a) hC
        (g.not_onEdge_keepStrand he c) hB (g.not_onEdge_keepStrand he b) hD
        (g.not_onEdge_keepStrand he d) jx jy jx' jy']
      rcases hxy' with rfl | ⟨ha, -, rfl, -⟩
      · simp [chord_self]
      rcases hxy₂' with rfl | ⟨hb, -, rfl, -⟩
      · simp [chord_self]
      refine g.orderPairing_piece he hxy hxy₂ hx hx' (Or.inl fun k => hab (Or.inl ⟨ha, hb, ?_⟩))
      rcases k with ⟨-, -, k⟩ | ⟨k, -⟩
      · exact k
      · exact absurd rfl k
    · obtain ⟨k₁, k₁'⟩ := g.sameVertex_keepStrand_of_not_atEnds he hac hn
      have hB : ¬ G.AtEnds e (g.keepStrand he b).over := fun k =>
        hn (hov.1.elim (fun l => (atEnds_congr l).2 k) And.left)
      have hC : ¬ G.AtEnds e (g.keepStrand he c).over := fun k =>
        hn ((atEnds_congr (g.sameVertex_over k₁)).2 k)
      obtain ⟨k₂, k₂'⟩ := g.sameVertex_keepStrand_of_not_atEnds he hbd hB
      rw [g.cycBtw_delete_iff he hn] at h₁
      rw [g.cycBtw_delete_iff he hC] at h₂
      refine g.noncrossing _ _ _ _ k₁ k₂ (fun hv => ?_) h₁ h₂
      obtain ⟨nab, nbc, nac⟩ := g.ne_of_cycBtw h₁
      rcases hv with ⟨z₁, z₂, hv⟩ | ⟨z, hv | ⟨b₁, b₂⟩⟩
      · exact hab (Or.inl ⟨k₁'.1 z₁, k₂'.1 z₂, hv⟩)
      · exact nab hv
      rcases k₁ with ⟨z', -⟩ | ⟨-, hv | ⟨c₁, c₂⟩⟩
      · exact z z'
      · exact nac hv
      · exact nbc (FatMap.strand_ext (b₁.trans c₁.symm) (by omega))
  base_mem_marked d hd := by
    have hm := g.base_mem_marked d hd
    show _ ∨ _
    rw [← g.over_firstKept he hne]
    rcases g.sameVertex_or_atEnds_base he hne d with h | ⟨h, h'⟩
    · exact Or.inl (h.mem_marked.2 hm)
    · exact (he.mem_marked_iff h).2 ((he.mem_marked_iff h').1 (Or.inl hm))
  exists_marked_over z hz := by
    by_cases hn : G.AtEnds e z.1
    · obtain ⟨d, hd, hv⟩ := g.exists_marked_over (G.τ e) ((he.mem_marked_iff hn).1 hz)
      refine ⟨d, hd, he.sameVertex_iff.2 (Or.inr ⟨?_, hn⟩)⟩
      rw [← g.over_firstKept he hne]
      rcases g.sameVertex_or_atEnds_base he hne d with h | ⟨h, -⟩
      · exact Or.inr (h.trans hv).symm
      · exact h
    · rcases hz with hz | ⟨hz, -⟩
      · obtain ⟨d, hd, hv⟩ := g.exists_marked_over z.1 hz
        refine ⟨d, hd, he.sameVertex_iff.2 (Or.inl ?_)⟩
        rw [← g.over_firstKept he hne]
        rcases g.sameVertex_or_atEnds_base he hne d with h | ⟨-, h⟩
        · exact h.trans hv
        · exact absurd ((atEnds_congr hv).1 h) hn
      · exact absurd (Or.inl hz) hn
  marked_injective d hd d' hd' h := by
    refine g.marked_injective d hd d' hd' (((g.sameVertex_head_iff he hne).1 h).elim id ?_)
    rintro ⟨k, k'⟩
    have hm := g.base_mem_marked d hd
    have hm' := g.base_mem_marked d' hd'
    rcases k with k | k
    · exact absurd (k.mem_marked.2 hm) he.notMem
    · rcases k' with k' | k'
      · exact absurd (k'.mem_marked.2 hm') he.notMem
      · exact k.symm.trans k'

/-- The words of the new map are the given words without the letters of the edge. -/
theorem map_val_collapseEdge_word (d : K.Dart) :
    ((g.collapseEdge he hne).word d).map (fun x => (x.1 : G.Dart)) =
      (g.word d).filter fun x => ¬ G.OnEdge e x :=
  map_val_keptWord he (g.word d)

end FatMap

end FatGraph

end Surface

end
