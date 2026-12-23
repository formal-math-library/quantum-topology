import Canon.Lemmas.WFoam.Eval.UnzipRenaming
import Canon.Lemmas.WFoam.ToFoamMove
import Canon.Lemmas.WFoam.RelSpan.EdgeGlue

/-!
# A crossing slides off the stem of a vertex

When the edge at the stem of a vertex starts there with a passage of a crossing, the fourth
Reidemeister move, followed by OC for a piece that passes over, carries the crossing to the
inner and the outer edge of the vertex, in either order along the piece that crosses. The word
of the stem gets shorter, or has one crossing with itself fewer.

## Main definitions

* `WFoamB.Diagram.slideMark`, `WFoamB.Diagram.slideStem`, `WFoamB.Diagram.unzipOrder`.

## Main results

* `WFoamB.Diagram.StemStart.slideStem`: the properties of the slid diagram.
* `WFoamB.Diagram.stemMeasure_slide_lt`: the measure of the stem decreases.
-/

namespace WFoamB

open Diagram
open SKTG (legMark pieceMark pair)

namespace Diagram

/-- What becomes of a mark when the crossing `c` of the stem slides off and a crossing numbered
`n` is new: its passage on the stem disappears and the piece that crosses gets two passages,
that of `c` first when `i`. -/
def slideMark (up i : Bool) (c n : ℕ) (z : Mark) : List Mark :=
  if z = legMark up c then [] else if z = pieceMark up c then pair up i c n else [z]

/-- The diagram in which the crossing `c` at the start of the stem of `v` has slid to the inner
and, as a new crossing, to the outer edge, the passage of `c` first on the piece when `i`. -/
def slideStem (up i : Bool) (v c : ℕ) (d : Diagram Bool) : Diagram Bool :=
  (insertAt (End.leg v 2) (legMark up d.chords.length) (insertAt (End.leg v 1) (legMark up c)
    (d.bindMarks (slideMark up i c d.chords.length)))).setChords (d.chords ++ [sgn d c])

/-- The order in which the piece that crosses a doubled edge meets its two copies, read from the
sign `s` of the crossing and the type `t` of the vertex: the inner copy first when it is
`true`. -/
def unzipOrder (up s t : Bool) : Bool :=
  (s == t) != up

/-- The edge at the stem of `v` starts there with the passage of the crossing `c`, goes on with
the word `w` and stops at the end `b`, off the two other legs; it has no wens and the two other
edges stop at `v`. -/
structure StemStart (d : Diagram Bool) (up : Bool) (v c : ℕ) (w : List Mark) (b : End) :
    Prop where
  /-- The diagram is valid. -/
  valid : d.Valid
  /-- The vertex is one of the diagram. -/
  vertex_lt : v < d.vertices.length
  /-- The edge at the stem. -/
  strandFrom : d.strandFrom (End.leg v 0) = some (End.leg v 0, legMark up c :: w, b)
  /-- The inner edge stops at the vertex. -/
  inner : d.isOut (End.leg v 1) = true
  /-- The outer edge stops at the vertex. -/
  outer : d.isOut (End.leg v 2) = true
  /-- The edge does not come back to the inner or the outer leg. -/
  ne_leg : ∀ l : Leg, l ≠ 0 → b ≠ End.leg v l

variable {d : Diagram Bool} {up : Bool} {v c : ℕ} {w : List Mark} {b : End}

theorem StemStart.mem_strands (h : StemStart d up v c w b) :
    (End.leg v 0, legMark up c :: w, b) ∈ d.strands :=
  List.mem_of_find?_eq_some h.strandFrom

theorem StemStart.mem_marks (h : StemStart d up v c w b) {x : Mark}
    (hx : x = legMark up c ∨ x ∈ w) : x ∈ d.marks :=
  mem_marks_of_mem_strand h.mem_strands (List.mem_cons.2 hx)

theorem StemStart.chord_lt (h : StemStart d up v c w b) : c < d.chords.length := by
  refine h.valid.chord_lt (h.mem_marks (Or.inl rfl)) ?_
  cases up <;> rfl

theorem StemStart.legMark_notMem (h : StemStart d up v c w b) : legMark up c ∉ w := by
  have hn := HasChords.nodup_filter_word h.valid.2 h.mem_strands
  have hne : legMark up c ≠ Mark.wen := by cases up <;> exact fun e => by cases e
  rw [List.filter_cons_of_pos (by simpa using hne), List.nodup_cons] at hn
  exact fun hm => hn.1 (List.mem_filter.2 ⟨hm, by simpa using hne⟩)

theorem StemStart.not_starts (h : StemStart d up v c w b) {l : Leg} (hl : l = 1 ∨ l = 2) :
    End.leg v l ∉ d.starts := fun hs => HasSkeleton.not_mem_stops h.valid.1 hs <| by
  rcases hl with rfl | rfl
  · exact isOut_iff.1 h.inner
  · exact isOut_iff.1 h.outer

/-- Putting a mark next to an end at which an edge stops adds this mark. -/
theorem marks_insertAt_perm_of_stop {σ : Type} {D : Diagram σ} (hD : D.strandEnds.Nodup)
    {ε : End} (hε : ε ∈ D.stops) (m : Mark) : (insertAt ε m D).marks.Perm (m :: D.marks) := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hε
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hs
  have hoff : ∀ t ∈ A ++ B, t.1 ≠ s.2.2 ∧ t.2.2 ≠ s.2.2 ∧ s.1 ≠ s.2.2 := by
    intro t ht
    have hn : (endsOf (s :: (A ++ B))).Nodup :=
      (endsOf_perm (hAB ▸ List.perm_middle)).nodup_iff.1 hD
    rw [endsOf_cons, List.nodup_cons, List.nodup_cons] at hn
    have h1 : t.1 ∈ endsOf (A ++ B) := List.mem_flatMap.2 ⟨t, ht, by simp⟩
    have h2 : t.2.2 ∈ endsOf (A ++ B) := List.mem_flatMap.2 ⟨t, ht, by simp⟩
    exact ⟨fun e => hn.2.1 (e ▸ h1), fun e => hn.2.1 (e ▸ h2),
      fun e => hn.1 (e ▸ List.mem_cons_self)⟩
  have hs' : s.1 ≠ s.2.2 := by
    have hn : (endsOf (s :: (A ++ B))).Nodup :=
      (endsOf_perm (hAB ▸ List.perm_middle)).nodup_iff.1 hD
    rw [endsOf_cons, List.nodup_cons] at hn
    exact fun e => hn.1 (e ▸ List.mem_cons_self)
  have key : ∀ L : List Strand, (∀ t ∈ L, t ∈ A ++ B) → (L.map fun t =>
      if t.1 = s.2.2 then (t.1, m :: t.2.1, t.2.2)
      else if t.2.2 = s.2.2 then (t.1, t.2.1 ++ [m], t.2.2) else t) = L := fun L hL =>
    (List.map_congr_left (g := fun t => t) fun t ht => by
      rw [if_neg (hoff t (hL t ht)).1, if_neg (hoff t (hL t ht)).2.1]).trans (List.map_id' L)
  unfold marks words insertAt setStrands
  simp only [strands_mk, loops_mk, hAB, List.map_append, List.map_cons]
  rw [key A fun t ht => List.mem_append_left _ ht, key B fun t ht => List.mem_append_right _ ht,
    if_neg hs', if_true]
  simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  refine List.Perm.trans (List.Perm.append_left _ ?_) List.perm_middle
  rw [List.perm_iff_count]
  intro x
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

/-- The starts, the stops and the counts of a slid diagram are those of the diagram. -/
theorem strands_ends_slideStem (up i : Bool) (v c : ℕ) (d : Diagram Bool) :
    (slideStem up i v c d).strands.map (fun s => (s.1, s.2.2)) =
      d.strands.map fun s => (s.1, s.2.2) := by
  unfold slideStem setChords insertAt setStrands bindMarks setLoops setStrands
  simp only [strands_mk, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

theorem StemStart.strandFrom_slideStem (h : StemStart d up v c w b) (i : Bool) :
    (Diagram.slideStem up i v c d).strandFrom (End.leg v 0) =
      some (End.leg v 0, w.flatMap (slideMark up i c d.chords.length), b) := by
  have h0 : ∀ l : Leg, l ≠ 0 → End.leg v 0 ≠ End.leg v l := fun l hl e =>
    hl (leg_inj.1 e).2.symm
  have key : (insertAt (End.leg v 2) (legMark up d.chords.length) (insertAt (End.leg v 1)
      (legMark up c) (d.bindMarks (slideMark up i c d.chords.length)))).strandFrom (End.leg v 0) =
      some (End.leg v 0, w.flatMap (slideMark up i c d.chords.length), b) := by
    rw [insertAt_eq_edit, strandFrom_edit id (insertStrand_ends _ _), insertAt_eq_edit,
      strandFrom_edit id (insertStrand_ends _ _), strandFrom_bindMarks, h.strandFrom]
    simp only [Option.map_some, insertStrand, h0 1 (by decide), h0 2 (by decide),
      h.ne_leg 1 (by decide), h.ne_leg 2 (by decide), if_false, List.flatMap_cons, slideMark,
      if_true, List.nil_append]
  exact key

/-- The marks of a slid diagram, up to their order. -/
theorem StemStart.marks_slideStem (h : StemStart d up v c w b) (i : Bool) :
    (Diagram.slideStem up i v c d).marks.Perm (legMark up d.chords.length :: legMark up c ::
      d.marks.flatMap (slideMark up i c d.chords.length)) := by
  set D := d.bindMarks (slideMark up i c d.chords.length) with hD
  have he : D.strandEnds = d.strandEnds := strandEnds_bindMarks _ d
  have hnd : D.strandEnds.Nodup := he ▸ HasSkeleton.nodup_strandEnds h.valid.1
  have hstop : ∀ l, l = 1 ∨ l = 2 → End.leg v l ∈ D.stops := fun l hl => by
    have : D.isOut (End.leg v l) = true := by
      unfold isOut
      rw [hD, strandInto_bindMarks, Option.isSome_map]
      rcases hl with rfl | rfl
      · exact h.inner
      · exact h.outer
    exact isOut_iff.1 this
  have h1 := marks_insertAt_perm_of_stop hnd (hstop 1 (Or.inl rfl)) (legMark up c)
  have hnd1 : (insertAt (End.leg v 1) (legMark up c) D).strandEnds.Nodup := by
    have : (insertAt (End.leg v 1) (legMark up c) D).strandEnds = D.strandEnds := by
      unfold strandEnds insertAt setStrands
      simp only [strands_mk, List.flatMap_map]
      refine List.flatMap_congr fun s _ => ?_
      split_ifs <;> rfl
    rw [this]; exact hnd
  have hstop1 : End.leg v 2 ∈ (insertAt (End.leg v 1) (legMark up c) D).stops := by
    rw [insertAt_eq_edit, stops_edit id (insertStrand_ends _ _)]
    exact hstop 2 (Or.inr rfl)
  have h2 := marks_insertAt_perm_of_stop hnd1 hstop1 (legMark up d.chords.length)
  rw [hD, marks_bindMarks] at h1
  exact h2.trans (h1.cons _)

/-- A slid diagram is valid. -/
theorem StemStart.valid_slideStem (h : StemStart d up v c w b) (i : Bool) :
    (Diagram.slideStem up i v c d).Valid := by
  refine ⟨?_, ?_⟩
  · have e : ∀ L : List Strand, endsOf L =
        (L.map fun s => (s.1, s.2.2)).flatMap fun p => [p.1, p.2] := fun L => by
      rw [List.flatMap_map]; rfl
    refine (List.Perm.of_eq ?_).trans h.valid.1
    exact (e _).trans ((congrArg _ (strands_ends_slideStem up i v c d)).trans (e _).symm)
  · set n := d.chords.length with hn
    set g := slideMark up i c n with hg
    have hwen : ∀ k, legMark up k ≠ Mark.wen ∧ pieceMark up k ≠ Mark.wen := fun k => by
      cases up <;> exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
    have hgw : g Mark.wen = [Mark.wen] := by
      rw [hg, slideMark, if_neg (hwen c).1.symm, if_neg (hwen c).2.symm]
    have hgne : ∀ z, z ≠ Mark.wen → (g z).filter (fun x => decide (x ≠ Mark.wen)) = g z := by
      intro z hz
      refine List.filter_eq_self.2 fun x hx => decide_eq_true ?_
      rw [hg, slideMark] at hx
      split_ifs at hx with h1 h2
      · exact absurd hx List.not_mem_nil
      · cases i <;> simp [pair] at hx <;> rcases hx with rfl | rfl <;> exact (hwen _).2
      · rw [List.mem_singleton] at hx
        exact hx ▸ hz
    have hfil : ∀ L : List Mark, (L.flatMap g).filter (fun x => decide (x ≠ Mark.wen)) =
        (L.filter fun x => decide (x ≠ Mark.wen)).flatMap g := by
      intro L
      induction L with
      | nil => rfl
      | cons z L ih =>
        rw [List.flatMap_cons, List.filter_append, ih]
        by_cases hz : z = Mark.wen
        · subst hz
          rw [hgw, List.filter_cons_of_neg (a := Mark.wen) (l := L) (by simp)]
          simp
        · rw [hgne z hz, List.filter_cons_of_pos (by simpa using hz), List.flatMap_cons]
    refine ((h.marks_slideStem i).filter _).trans ?_
    rw [List.filter_cons_of_pos (by simpa using (hwen n).1),
      List.filter_cons_of_pos (by simpa using (hwen c).1), hfil]
    refine (((h.valid.2.flatMap_right g).cons _).cons _).trans ?_
    change (legMark up n :: legMark up c :: _).Perm
      ((List.range (d.chords ++ [sgn d c]).length).flatMap fun k => [Mark.over k, Mark.under k])
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
      List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_range.2 h.chord_lt)
    have hc' : c ∉ A ++ B := by
      have := (hAB ▸ List.nodup_range : (A ++ c :: B).Nodup)
      exact (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 this)).1
    have hoth : ∀ L : List ℕ, (∀ k ∈ L, k ≠ c) →
        (L.flatMap fun k => [Mark.over k, Mark.under k].flatMap g) =
          L.flatMap fun k => [Mark.over k, Mark.under k] := by
      intro L hL
      refine List.flatMap_congr fun k hk => ?_
      have hk' := hL k hk
      have hcl : ∀ z, z = Mark.over k ∨ z = Mark.under k →
          z ≠ legMark up c ∧ z ≠ pieceMark up c := by
        intro z hz
        cases up <;> rcases hz with rfl | rfl <;> refine ⟨fun e => ?_, fun e => ?_⟩ <;>
          cases e <;> exact hk' rfl
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, hg, slideMark,
        if_neg (hcl _ (Or.inl rfl)).1, if_neg (hcl _ (Or.inl rfl)).2, slideMark,
        if_neg (hcl _ (Or.inr rfl)).1, if_neg (hcl _ (Or.inr rfl)).2]
      rfl
    rw [← hn, hAB, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
      hoth A fun k hk e => hc' (List.mem_append_left _ (e ▸ hk)),
      hoth B fun k hk e => hc' (List.mem_append_right _ (e ▸ hk))]
    rw [List.perm_iff_count]
    intro x
    have hlp := SKTG.legMark_ne_pieceMark
    cases up <;> cases i <;>
      simp only [hg, slideMark, legMark, pieceMark, pair, List.flatMap_cons, List.flatMap_nil,
        Bool.false_eq_true, if_false, if_true, List.count_append, List.count_cons, List.count_nil,
        SKTG.over_ne, (SKTG.over_ne _ _).symm] <;>
      omega

/-- A slid diagram is the fourth move, followed by OC when the piece passes over and meets the
outer edge first. -/
theorem StemStart.slideStem_eq_moveR4 (h : StemStart d up v c w b) :
    moveR4 up v c d = Diagram.slideStem up (up || ((sgn d c == true) == d.vertices.getD v true))
      v c d := by
  have ha0 : (d.strandFrom (End.leg v 0)).isSome = true := by rw [h.strandFrom]; rfl
  have ha : ∀ l : Leg, l = 1 ∨ l = 2 → (d.strandFrom (End.leg v l)).isSome = false := fun l hl => by
    rw [Bool.eq_false_iff, ne_eq, strandFrom_isSome_iff]
    exact h.not_starts hl
  have hset : d.chords.set c (sgn d c) = d.chords := by
    rw [sgn, List.getD_eq_getElem _ _ h.chord_lt, List.set_getElem_self]
  unfold moveR4 Diagram.slideStem slideMark
  simp only [ha0, ha 1 (Or.inl rfl), ha 2 (Or.inr rfl), bne_iff_ne, ne_eq, reduceCtorEq,
    not_false_eq_true, if_true, hset, ← SKTG.legMark_def, ← SKTG.pieceMark_def, pair]

/-- For a piece that passes over, the two orders differ by OC. -/
theorem StemStart.moveOC_slideStem (h : StemStart d true v c w b) :
    MoveOC (Diagram.slideStem true true v c d) (Diagram.slideStem true false v c d) := by
  set n := d.chords.length with hn
  set D := Diagram.slideStem true true v c d with hD
  have hlen : D.chords.length = n + 1 := by
    change (d.chords ++ [_]).length = _
    rw [List.length_append, List.length_singleton]
  refine ⟨c, List.mem_range.2 (by rw [hlen]; exact Nat.lt_succ_of_lt h.chord_lt), n,
    List.mem_range.2 (by omega), Or.inl ?_, ?_⟩
  · -- the two passages stand next to each other
    have hp : Mark.over c ∈ d.marks := (h.valid.mem_marks h.chord_lt).1
    have key : ∀ u : List Mark, Mark.over c ∈ u →
        [Mark.over c, Mark.over n] <:+: u.flatMap (slideMark true true c n) := by
      intro u hu
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hu
      refine ⟨A.flatMap (slideMark true true c n), B.flatMap (slideMark true true c n), ?_⟩
      rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
      refine congrArg _ (congrArg (· ++ _) ?_)
      rw [slideMark, if_neg (by simpa [legMark] using SKTG.over_ne c c),
        if_pos (by simp [pieceMark])]
      simp [pair, pieceMark]
    rcases Diagram.mem_marks.1 hp with ⟨s, hs, hx⟩ | ⟨u, hu, hx⟩
    · have hmem : ∀ (ε : End) (m : Mark) (X : Diagram Bool) (u : List Mark),
          (∃ t ∈ X.strands, u <:+: t.2.1) → ∃ t ∈ (insertAt ε m X).strands, u <:+: t.2.1 := by
        rintro ε m X u ⟨t, ht, hu⟩
        refine ⟨_, List.mem_map_of_mem ht, ?_⟩
        split_ifs
        · exact hu.trans (List.suffix_cons m t.2.1).isInfix
        · exact hu.trans (List.prefix_append t.2.1 [m]).isInfix
        · exact hu
      obtain ⟨t, ht, htu⟩ := hmem (End.leg v 2) (legMark true n) _ _ (hmem (End.leg v 1)
        (legMark true c) (d.bindMarks (slideMark true true c n)) _
        ⟨(s.1, s.2.1.flatMap (slideMark true true c n), s.2.2), List.mem_map.2 ⟨s, hs, rfl⟩,
          key _ hx⟩)
      exact ⟨t.2.1, List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩), htu⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩), key u hx⟩
  · have hcn : c ≠ n := Nat.ne_of_lt h.chord_lt
    set τ : Mark → Mark := fun z =>
      if z = Mark.over c then Mark.over n else if z = Mark.over n then Mark.over c else z with hτ
    change Diagram.slideStem true false v c d = D.mapMarks τ
    have hins : ∀ (ε : End) (m : Mark) (X : Diagram Bool),
        (insertAt ε m X).mapMarks τ = insertAt ε (τ m) (X.mapMarks τ) := by
      intro ε m X
      unfold insertAt mapMarks setStrands setLoops
      simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply]
      split_ifs <;> simp
    have hsc : ∀ (X : Diagram Bool) (l : List Bool),
        (X.setChords l).mapMarks τ = (X.mapMarks τ).setChords l := fun _ _ => rfl
    rw [hD]
    unfold Diagram.slideStem
    rw [hsc, hins, hins]
    have hτu : ∀ k, τ (legMark true k) = legMark true k := fun k => by
      simp [hτ, legMark, (SKTG.over_ne _ _).symm]
    rw [hτu, hτu]
    refine congrArg (fun X => (insertAt _ _ (insertAt _ _ X)).setChords _) ?_
    have hbm : (d.bindMarks (slideMark true true c n)).mapMarks τ =
        d.bindMarks fun z => (slideMark true true c n z).map τ := by
      unfold bindMarks mapMarks setStrands setLoops
      simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_map]
      congr 1
      · exact List.map_congr_left fun s _ => by simp [List.map_flatMap]
      · exact List.map_congr_left fun s _ => by simp [List.map_flatMap]
    rw [← hn, hbm]
    refine Diagram.bindMarks_congr fun z hz => ?_
    unfold slideMark
    split_ifs with h1 h2
    · rfl
    · simp [pair, pieceMark, hτ]
      exact fun e => e.symm
    · have hne : z ≠ Mark.over n := fun e => by
        have := h.valid.chord_lt (e ▸ hz) (c := n) rfl
        omega
      simp only [pieceMark, if_true] at h2
      simp [hτ, h2, hne]

/-- The number of crossings of a word with itself, plus its length. -/
def stemMeasure (n : ℕ) (w : List Mark) : ℕ :=
  ((Finset.range n).filter fun k => Mark.over k ∈ w ∧ Mark.under k ∈ w).card + w.length

/-- Membership in a slid word, for the marks of the old crossings other than `c` and for those
of `c` and of the new crossing. -/
theorem StemStart.mem_slide (h : StemStart d up v c w b) (i : Bool) (z : Mark) :
    z ∈ w.flatMap (slideMark up i c d.chords.length) ↔
      (z ∈ w ∧ z ≠ pieceMark up c) ∨
        (pieceMark up c ∈ w ∧ (z = pieceMark up c ∨ z = pieceMark up d.chords.length)) := by
  have hl := h.legMark_notMem
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, hz⟩
    unfold slideMark at hz
    split_ifs at hz with h1 h2
    · exact absurd hz List.not_mem_nil
    · refine Or.inr ⟨h2 ▸ hy, ?_⟩
      cases i <;> simp [pair] at hz <;> tauto
    · rw [List.mem_singleton] at hz
      exact Or.inl ⟨hz ▸ hy, hz ▸ h2⟩
  · rintro (⟨hz, hne⟩ | ⟨hp, hz⟩)
    · refine ⟨z, hz, ?_⟩
      rw [slideMark, if_neg (fun e : z = legMark up c => hl (e ▸ hz)), if_neg hne]
      exact List.mem_singleton_self z
    · refine ⟨_, hp, ?_⟩
      rw [slideMark, if_neg (SKTG.legMark_ne_pieceMark up c c).symm, if_pos rfl]
      cases i <;> simp [pair] <;> tauto

/-- Sliding shortens the stem or removes one of its crossings with itself. -/
theorem stemMeasure_slide_lt (h : StemStart d up v c w b) (i : Bool) :
    stemMeasure (d.chords.length + 1) (w.flatMap (slideMark up i c d.chords.length)) <
      stemMeasure d.chords.length (legMark up c :: w) := by
  set n := d.chords.length with hn
  set g := slideMark up i c n with hg
  have hl := h.legMark_notMem
  have hcl := h.chord_lt
  have hold : ∀ k, Mark.over k ∈ w ∨ Mark.under k ∈ w → k < n := fun k hk =>
    hk.elim (fun e => h.valid.chord_lt (h.mem_marks (Or.inr e)) rfl)
      fun e => h.valid.chord_lt (h.mem_marks (Or.inr e)) rfl
  set S := (Finset.range n).filter fun k =>
    Mark.over k ∈ legMark up c :: w ∧ Mark.under k ∈ legMark up c :: w with hS
  have hsub : ((Finset.range (n + 1)).filter fun k =>
      Mark.over k ∈ w.flatMap g ∧ Mark.under k ∈ w.flatMap g) ⊆ S.erase c := by
    intro k hk
    obtain ⟨-, ho, hu⟩ := Finset.mem_filter.1 hk
    rw [h.mem_slide] at ho hu
    have hkc : k ≠ c := fun e => by
      subst e
      cases up
      · rcases ho with ⟨ho, -⟩ | ⟨-, ho⟩
        · exact hl ho
        · rcases ho with e | e <;> exact SKTG.over_ne _ _ e
      · rcases hu with ⟨hu, -⟩ | ⟨-, hu⟩
        · exact hl hu
        · rcases hu with e | e <;> exact SKTG.over_ne _ _ e.symm
    have hw : ∀ {z : Mark}, (z = Mark.over k ∨ z = Mark.under k) → ((z ∈ w ∧ z ≠ pieceMark up c) ∨
        (pieceMark up c ∈ w ∧ (z = pieceMark up c ∨ z = pieceMark up n))) → z ∈ w ∨ k = n := by
      rintro z hz (hz' | ⟨-, e | e⟩)
      · exact Or.inl hz'.1
      · exfalso
        cases up <;> rcases hz with rfl | rfl <;> cases e <;> exact hkc rfl
      · cases up <;> rcases hz with rfl | rfl <;> cases e <;> exact Or.inr rfl
    have hkn : k ≠ n := fun e => by
      subst e
      cases up
      · rcases ho with ⟨ho, -⟩ | ⟨-, ho⟩
        · exact absurd (hold n (Or.inl ho)) (lt_irrefl n)
        · rcases ho with e | e <;> exact SKTG.over_ne _ _ e
      · rcases hu with ⟨hu, -⟩ | ⟨-, hu⟩
        · exact absurd (hold n (Or.inr hu)) (lt_irrefl n)
        · rcases hu with e | e <;> exact SKTG.over_ne _ _ e.symm
    have ho' := (hw (Or.inl rfl) ho).resolve_right hkn
    have hu' := (hw (Or.inr rfl) hu).resolve_right hkn
    exact Finset.mem_erase.2 ⟨hkc, Finset.mem_filter.2 ⟨Finset.mem_range.2 (hold k (Or.inl ho')),
      List.mem_cons_of_mem _ ho', List.mem_cons_of_mem _ hu'⟩⟩
  unfold stemMeasure
  rw [← hS]
  refine lt_of_le_of_lt (Nat.add_le_add_right (Finset.card_le_card hsub) _) ?_
  have hglen : ∀ L : List Mark, legMark up c ∉ L →
      (L.flatMap g).length = L.length + L.count (pieceMark up c) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons z L ih =>
      rw [List.flatMap_cons, List.length_append, ih fun e => hL (List.mem_cons_of_mem _ e),
        List.length_cons, List.count_cons, hg, slideMark,
        if_neg fun e : z = legMark up c => hL (e ▸ List.mem_cons_self)]
      by_cases hz : z = pieceMark up c
      · subst hz
        cases i <;> simp [pair] <;> omega
      · simp [hz]; omega
  have hnd : w.count (pieceMark up c) ≤ 1 := by
    have hn' := HasChords.nodup_filter_word h.valid.2 h.mem_strands
    rw [List.filter_cons_of_pos (by cases up <;> simp [legMark] <;> exact fun e => by cases e),
      List.nodup_cons] at hn'
    rw [← List.count_filter (p := fun x => decide (x ≠ Mark.wen))
      (by cases up <;> simp [pieceMark] <;> exact fun e => by cases e)]
    exact List.nodup_iff_count_le_one.1 hn'.2 _
  rw [hglen w hl, List.length_cons]
  by_cases hp : pieceMark up c ∈ w
  · have hcS : c ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hcl, by
      cases up <;> simp [legMark, pieceMark] at hp ⊢ <;> tauto⟩
    have := Finset.card_erase_lt_of_mem hcS
    omega
  · rw [List.count_eq_zero.2 hp]
    have := Finset.card_erase_le (s := S) (a := c)
    omega

end Diagram

end WFoamB
