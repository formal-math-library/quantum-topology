import Canon.Lemmas.WFoam.Eval.UnzipSlide
import Canon.Lemmas.WFoam.Eval.MoveR4Frames
import Canon.Lemmas.WFoam.Symbol.LocalEdits
import Canon.Lemmas.WFoam.WenCancel

/-!
# The diagram without wens of a diagram with a potential

A potential of a foam diagram gives each end a parity, the same at the three legs of a vertex,
so that the number of wens on each edge is odd exactly when the parities at its two ends differ.
Given a potential, Lemma 4.19 of Bar-Natan and Dancso turns the diagram into one without wens:
the vertices of odd parity change their types, the wens are left out, and a crossing changes
its sign when the parity where its over strand passes is odd (`WFoamB.Diagram.unwen`). The
parity of a mark (`WFoamB.Diagram.markFlag`) is the parity at the start of its edge changed
once for each wen before it.

## Main definitions

* `WFoamB.Diagram.IsPotential`, `WFoamB.Diagram.markFlag`, `WFoamB.Diagram.unwen`.

## Main results

* `WFoamB.Diagram.markFlag_of_before`: consecutive passages have the same parity.
* `WFoamB.Diagram.markFlag_of_nextTo`: the passage next to an end has the parity of the end.
-/

namespace WFoamB

open Diagram

/-- A mark as a word, the wens left out. -/
def Mark.dropWen (z : Mark) : List Mark :=
  if z = Mark.wen then [] else [z]

namespace Diagram

variable {σ τ : Type}

/-- A potential: a parity at every end, the same on the legs of a vertex, that changes along
each edge exactly when the edge has an odd number of wens. -/
structure IsPotential (p : End → Bool) (d : Diagram σ) : Prop where
  /-- The three legs of a vertex have one parity. -/
  leg : ∀ v l, p (End.leg v l) = p (End.leg v 0)
  /-- An edge changes the parity as many times as it has wens. -/
  edge : ∀ s ∈ d.strands, decide (wenCount s.2.1 % 2 = 1) = (p s.1 != p s.2.2)

/-- The parity at the mark `z` of an edge: that at the start of the edge, changed once for each
wen before `z`. -/
def markFlag (p : End → Bool) (d : Diagram σ) (z : Mark) : Bool :=
  d.strands.any fun s => decide (z ∈ s.2.1) && (p s.1 != wenParityTo s.2.1 z)

/-- The diagram without wens that a potential gives. -/
def unwen (p : End → Bool) (d : Diagram Bool) : Diagram Bool :=
  ((d.bindMarks Mark.dropWen).setChords
    (d.chords.zipIdx.map fun a => a.1 != d.markFlag p (Mark.over a.2))).setVertices
    (twistTypes p d.vertices)

/-- The words of a diagram without wens. -/
theorem strands_unwen (p : End → Bool) (d : Diagram Bool) :
    (d.unwen p).strands = d.strands.map fun s => (s.1, s.2.1.flatMap Mark.dropWen, s.2.2) := rfl

/-- The vertices after the wens are left out. -/
theorem vertices_unwen (p : End → Bool) (d : Diagram Bool) :
    (d.unwen p).vertices = twistTypes p d.vertices := rfl

/-- The signs after the wens are left out. -/
theorem chords_unwen (p : End → Bool) (d : Diagram Bool) :
    (d.unwen p).chords = d.chords.zipIdx.map fun a => a.1 != d.markFlag p (Mark.over a.2) :=
  rfl

/-- Leaving out the wens keeps the crossings. -/
theorem crossings_unwen (p : End → Bool) (d : Diagram Bool) :
    crossings (d.unwen p) = crossings d := by
  simp [crossings, chords_unwen]

/-- The sign of a crossing after the wens are left out. -/
theorem sgn_unwen (p : End → Bool) (d : Diagram Bool) {c : ℕ} (hc : c < d.chords.length) :
    sgn (d.unwen p) c = (sgn d c != d.markFlag p (Mark.over c)) := by
  simp [sgn, chords_unwen, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_zipIdx, List.getElem?_eq_getElem hc]

/-- Leaving out the wens keeps validity. -/
theorem Valid.unwen {d : Diagram Bool} (hd : d.Valid) (p : End → Bool) : (d.unwen p).Valid := by
  refine (valid_setVertices _ _ (length_twistTypes _ _)).2 ⟨?_, ?_⟩
  · change (d.bindMarks Mark.dropWen).HasSkeleton
    unfold HasSkeleton
    rw [strandEnds_bindMarks]
    exact hd.1
  · refine List.Perm.trans (List.Perm.of_eq ?_) (hd.2.trans (List.Perm.of_eq ?_))
    · change (d.bindMarks Mark.dropWen).marks.filter (fun x => x ≠ Mark.wen) = _
      rw [marks_bindMarks]
      induction d.marks with
      | nil => rfl
      | cons a l ih =>
        simp only [ne_eq, decide_not] at ih
        by_cases ha : a = Mark.wen <;> simp [Mark.dropWen, ha, ih]
    · simp

/-- In a valid diagram only one edge carries a given passage. -/
theorem Valid.eq_strand_of_mem {d : Diagram σ} (hd : d.Valid) {s t : Strand}
    (hs : s ∈ d.strands) (ht : t ∈ d.strands) {z : Mark} (hz : z ≠ Mark.wen) (h : z ∈ s.2.1)
    (h' : z ∈ t.2.1) : s = t := by
  by_contra hne
  have hnd : (d.marks.filter fun x => x ≠ Mark.wen).Nodup :=
    hd.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  have hc : (d.marks.filter fun x => x ≠ Mark.wen).count z ≤ 1 :=
    List.nodup_iff_count_le_one.1 hnd z
  rw [List.count_filter (by simpa using hz)] at hc
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hs
  have ht' : t ∈ A ++ B := by
    rw [hAB] at ht
    simp only [List.mem_append, List.mem_cons] at ht ⊢
    rcases ht with h | h | h
    · exact Or.inl h
    · exact absurd h.symm hne
    · exact Or.inr h
  have hm : z ∈ ((A ++ B).map fun u => u.2.1).flatten :=
    List.mem_flatten.2 ⟨t.2.1, List.mem_map_of_mem ht', h'⟩
  have hk : d.marks.count z = (A.map fun u => u.2.1).flatten.count z +
      (s.2.1.count z + (B.map fun u => u.2.1).flatten.count z) + d.loops.flatten.count z := by
    simp [marks, words, hAB, List.count_append, Nat.add_assoc]
  have := List.count_pos_iff.2 h
  rw [List.map_append, List.flatten_append] at hm
  have := List.count_pos_iff.2 hm
  rw [List.count_append] at this
  omega

/-- The parity at a passage is read on the edge that carries it. -/
theorem Valid.markFlag_eq {d : Diagram σ} (hd : d.Valid) (p : End → Bool) {s : Strand}
    (hs : s ∈ d.strands) {z : Mark} (hz : z ≠ Mark.wen) (h : z ∈ s.2.1) :
    d.markFlag p z = (p s.1 != wenParityTo s.2.1 z) := by
  refine Bool.eq_iff_iff.2 ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨t, ht, e⟩ := List.any_eq_true.1 e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    rw [hd.eq_strand_of_mem hs ht hz h e.1]
    exact e.2
  · exact List.any_eq_true.2 ⟨s, hs, by simp [h, e]⟩

/-- The parity at a mark after the marks are replaced by words with as many wens. -/
theorem markFlag_map_flatMap {d : Diagram σ} {d' : Diagram τ} {g : Mark → List Mark}
    {p : End → Bool} {z z₀ : Mark}
    (hS : d'.strands = d.strands.map fun s => (s.1, s.2.1.flatMap g, s.2.2))
    (hz : z₀ ≠ Mark.wen) (hg : ∀ x ∈ d.marks, wenCount (g x) = wenCount [x])
    (hzg : ∀ x ∈ d.marks, (z ∈ g x ↔ x = z₀)) : d'.markFlag p z = d.markFlag p z₀ := by
  unfold markFlag
  rw [hS, List.any_map]
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.any_eq_true, Function.comp_apply]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  have hsub : ∀ x ∈ s.2.1, x ∈ d.marks := fun x hx => mem_marks_of_mem_strand hs hx
  have hm : z ∈ s.2.1.flatMap g ↔ z₀ ∈ s.2.1 := by
    rw [List.mem_flatMap]
    exact ⟨fun ⟨x, hx, hzx⟩ => (hzg x (hsub x hx)).1 hzx ▸ hx,
      fun h => ⟨z₀, h, (hzg z₀ (hsub _ h)).2 rfl⟩⟩
  rw [wenParityTo_flatMap hz _ (fun x hx => hg x (hsub x hx)) fun x hx => hzg x (hsub x hx)]
  simp only [hm]

/-- The wens before a mark of a word do not change when a word follows. -/
theorem wenParityTo_append {z : Mark} {w : List Mark} (hz : z ∈ w) (v : List Mark) :
    wenParityTo (w ++ v) z = wenParityTo w z := by
  induction w with
  | nil => simp at hz
  | cons a w ih =>
    by_cases ha : a = z
    · simp [wenParityTo, ha]
    · have := ih (by simpa [Ne.symm ha] using hz)
      simp [wenParityTo, ha, wenCount, List.count_cons] at this ⊢
      by_cases h : a = Mark.wen <;> simp [h] at this ⊢ <;> omega

/-- The parity at a mark does not see a passage put next to an end. -/
theorem markFlag_insertAt {p : End → Bool} {ε : End} {x z : Mark} (hx : x ≠ Mark.wen)
    (hxz : x ≠ z) (d : Diagram σ) : (insertAt ε x d).markFlag p z = d.markFlag p z := by
  have hstart : ∀ w, wenParityTo (x :: w) z = wenParityTo w z := fun w => by
    simp [wenParityTo, wenCount, hxz, List.count_cons_of_ne hx]
  unfold markFlag insertAt
  change ((d.strands.map _).any _) = _
  rw [List.any_map]
  congr 1
  funext s
  simp only [Function.comp_apply]
  split_ifs
  · simp [hxz.symm, hstart]
  · by_cases hm : z ∈ s.2.1
    · simp [hm, wenParityTo_append hm]
    · simp [hm, hxz.symm]
  · rfl

/-- Before two consecutive passages stand the same wens. -/
theorem wenParityTo_of_infix {x y : Mark} (hx : x ≠ Mark.wen) {w : List Mark}
    (hw : (w.filter fun z => z ≠ Mark.wen).Nodup) (hy : y ≠ Mark.wen) (h : [x, y] <:+: w) :
    wenParityTo w y = wenParityTo w x := by
  obtain ⟨u, v, rfl⟩ := h
  have h' : ((u.filter fun z => z ≠ Mark.wen) ++
      (x :: y :: v.filter fun z => z ≠ Mark.wen)).Nodup := by
    simpa [hx, hy] using hw
  rw [List.nodup_append] at h'
  have hxu : x ∉ u := fun e => h'.2.2 x (List.mem_filter.2 ⟨e, by simpa using hx⟩) x
    List.mem_cons_self rfl
  have hyu : y ∉ u := fun e => h'.2.2 y (List.mem_filter.2 ⟨e, by simpa using hy⟩) y
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  have hxy : x ≠ y := fun e => by simp [e] at h'
  have e1 : ∀ a ∈ u, decide (a ≠ x) = true := fun a ha => decide_eq_true fun e => hxu (e ▸ ha)
  have e2 : ∀ a ∈ u ++ [x], decide (a ≠ y) = true := fun a ha => decide_eq_true fun e => by
    subst e
    rcases List.mem_append.1 ha with ha | ha
    · exact hyu ha
    · exact hxy (List.mem_singleton.1 ha).symm
  have a1 : u ++ [x, y] ++ v = u ++ x :: y :: v := by simp
  have a2 : u ++ [x, y] ++ v = (u ++ [x]) ++ y :: v := by simp
  unfold wenParityTo
  conv_lhs => rw [a2, List.takeWhile_append_of_pos e2, List.takeWhile_cons_of_neg (by simp)]
  conv_rhs => rw [a1, List.takeWhile_append_of_pos e1, List.takeWhile_cons_of_neg (by simp)]
  simp [wenCount, List.count_append, hx]

/-- Consecutive passages have the same parity. -/
theorem markFlag_of_before {d : Diagram σ} (hd : d.Valid) (hl : d.loops = []) (p : End → Bool)
    {x y : Mark} (hx : x ≠ Mark.wen) (hy : y ≠ Mark.wen) (h : Before x y d) :
    d.markFlag p y = d.markFlag p x := by
  obtain ⟨w, hw, hi⟩ := h
  unfold words at hw
  rw [hl, List.append_nil] at hw
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
  rw [hd.markFlag_eq p hs hy (hi.subset (by simp)), hd.markFlag_eq p hs hx (hi.subset (by simp)),
    wenParityTo_of_infix hx (hd.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range) |>.sublist
      ((List.sublist_flatten_of_mem (List.mem_append_left _
        (List.mem_map_of_mem (f := fun s : Strand => s.2.1) hs))).filter _)) hy hi]

/-- Neighbouring passages have the same parity. -/
theorem markFlag_of_adjacent {d : Diagram σ} (hd : d.Valid) (hl : d.loops = []) (p : End → Bool)
    {x y : Mark} (hx : x ≠ Mark.wen) (hy : y ≠ Mark.wen) (h : Adjacent x y d) :
    d.markFlag p x = d.markFlag p y :=
  h.elim (fun h => (markFlag_of_before hd hl p hx hy h).symm)
    fun h => markFlag_of_before hd hl p hy hx h

/-- The passage next to an end has the parity of the end. -/
theorem markFlag_of_nextTo {d : Diagram σ} (hd : d.Valid) {p : End → Bool}
    (hp : IsPotential p d) {z : Mark} (hz : z ≠ Mark.wen) {ε : End} (h : NextTo z ε d) :
    d.markFlag p z = p ε := by
  obtain ⟨s, hs, ⟨rfl, hh⟩ | ⟨rfl, hh⟩⟩ := h
  · obtain ⟨a, w, b⟩ := s
    cases w with
    | nil => simp at hh
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      rw [hd.markFlag_eq p hs hz List.mem_cons_self, wenParityTo_cons_self, Bool.bne_false]
  · obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 hh
    have hnd : (s.2.1.filter fun x => x ≠ Mark.wen).Nodup :=
      (hd.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)).sublist
        ((List.sublist_flatten_of_mem (List.mem_append_left _
          (List.mem_map_of_mem (f := fun s : Strand => s.2.1) hs))).filter _)
    have hm : z ∉ t := fun e => by
      rw [ht] at hnd
      simp [List.nodup_append, hz] at hnd
      exact hnd.2 z e hz rfl
    have he := hp.edge s hs
    rw [hd.markFlag_eq p hs hz (by rw [ht]; simp), ht, wenParityTo,
      List.takeWhile_append_of_pos (p := fun y => decide (y ≠ z))
        (fun a ha => decide_eq_true fun e => hm (e ▸ ha)),
      List.takeWhile_cons_of_neg (by simp), List.append_nil]
    rw [ht] at he
    have hc : wenCount (t ++ [z]) = wenCount t := by simp [wenCount, hz]
    rw [hc] at he
    rw [he]
    cases p s.1 <;> cases p s.2.2 <;> rfl

end Diagram

end WFoamB
