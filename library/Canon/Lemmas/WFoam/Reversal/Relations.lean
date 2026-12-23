import Canon.Lemmas.WFoam.Reversal.Moves
import Canon.Lemmas.WFoam.SKTG.Isotopy.Reverse

/-!
# The relations of w-tangled foams and the reversal of all edges

When two foam diagrams are related by a relation of w-tangled foams, the diagrams with every edge
and every closed component reversed are congruent (`WFoamB.WRel.cong_reverseAll`).
-/

namespace WFoamB

open WFoamB.Diagram

variable {d d' : Diagram Bool}

/-- A renumbering of the reversed diagram. -/
theorem Renumber.reverseAll (h : Renumber d d') : Renumber d.reverseAll d'.reverseAll := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, ha, b, hb, reverseAll_swapChords a b d⟩

/-- The spun first move of the reversed diagram. -/
theorem MoveR1s.reverseAll (h : MoveR1s d d') : MoveR1s d.reverseAll d'.reverseAll := by
  obtain ⟨c, hc, hadj, rfl⟩ := h
  exact ⟨c, hc, adjacent_reverseAll.2 hadj, reverseAll_swapMarks _ _ d⟩

/-- The second move of the reversed diagram. -/
theorem MoveR2.reverseAll (h : MoveR2 d d') : MoveR2 d.reverseAll d'.reverseAll := by
  obtain ⟨a, ha, b, hb, hs, ho, hu, rfl⟩ := h
  exact ⟨a, ha, b, hb, hs, adjacent_reverseAll.2 ho, adjacent_reverseAll.2 hu,
    reverseAll_removeChords _ d⟩

/-- The third move of the reversed diagram. -/
theorem MoveR3.reverseAll (hd : d.Valid) (h : MoveR3 d d') :
    MoveR3 d.reverseAll d'.reverseAll := by
  obtain ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, hs1, hs2, rfl⟩ := h
  have key : ∀ {x y : Mark}, x ≠ Mark.wen → y ≠ Mark.wen → Adjacent x y d →
      (Before x y d.reverseAll ↔ ¬ Before x y d) := fun hx hy hxy => by
    rw [before_reverseAll]
    exact ⟨fun h h' => SKTG.not_before_of_before hd hx hy h' h, hxy.resolve_left⟩
  have k1 := key (over_ne_wen a) (over_ne_wen b) h1
  have k2 := key (under_ne_wen a) (over_ne_wen c) h2
  have k3 := key (under_ne_wen b) (under_ne_wen c) h3
  refine ⟨a, ha, b, hb, c, hc, hac, adjacent_reverseAll.2 h1, adjacent_reverseAll.2 h2,
    adjacent_reverseAll.2 h3, ?_, ?_, ?_⟩
  · rw [k2, k3, not_iff_not]
    exact hs1
  · rw [k1, k2, not_iff_not]
    exact hs2
  · rw [reverseAll_swapMarks, reverseAll_swapMarks, reverseAll_swapMarks]

/-- Overcrossings commute in the reversed diagram. -/
theorem MoveOC.reverseAll (h : MoveOC d d') : MoveOC d.reverseAll d'.reverseAll := by
  obtain ⟨a, ha, b, hb, hadj, rfl⟩ := h
  exact ⟨a, ha, b, hb, adjacent_reverseAll.2 hadj, reverseAll_swapMarks _ _ d⟩

/-- Cap pull-out in the reversed diagram. -/
theorem MoveCP.reverseAll (h : MoveCP d d') : MoveCP d.reverseAll d'.reverseAll := by
  obtain ⟨c, hc, k, hk, hn, rfl⟩ := h
  exact ⟨c, hc, k, hk, nextTo_reverseAll.2 hn, reverseAll_removeChords _ d⟩

/-- The removal of a wen next to a cap of the reversed diagram. -/
theorem MoveCW.reverseAll (hd : d.Valid) (h : MoveCW d d') :
    MoveCW d.reverseAll d'.reverseAll := by
  obtain ⟨k, hk, hn, rfl⟩ := h
  exact ⟨k, hk, nextTo_reverseAll.2 hn, reverseAll_dropAt hd.ends_ne _⟩

/-- The removal of the mark next to an end keeps the ends of the edges apart. -/
theorem ends_ne_dropAt (h : ∀ s ∈ d.strands, s.1 ≠ s.2.2) (ε : End) :
    ∀ s ∈ (dropAt ε d).strands, s.1 ≠ s.2.2 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  split_ifs <;> exact h t ht

/-- The twisted vertex relation for the reversed diagram. -/
theorem MoveTV.reverseAll (hd : d.Valid) (h : MoveTV d d') :
    MoveTV d.reverseAll d'.reverseAll := by
  obtain ⟨v, hv, h0, h1, h2, rfl⟩ := h
  have e0 := reverseAll_dropAt hd.ends_ne (End.leg v 0)
  have e1 := reverseAll_dropAt (ends_ne_dropAt hd.ends_ne (End.leg v 0)) (End.leg v 1)
  have e2 := reverseAll_dropAt (ends_ne_dropAt (ends_ne_dropAt hd.ends_ne (End.leg v 0))
    (End.leg v 1)) (End.leg v 2)
  refine ⟨v, hv, nextTo_reverseAll.2 h0, ?_, ?_, ?_⟩
  · rw [← e0]
    exact nextTo_reverseAll.2 h1
  · rw [← e0, ← e1]
    exact nextTo_reverseAll.2 h2
  · rw [reverseAll_setVertices, e2, e1, e0]
    rfl

/-- A word in which a wen is moved past the mark `y` that follows it, read backwards: moving the
wen past `y` gives back the old word read backwards. -/
theorem swapAdj_reverse_swapAdj {y : Mark} (hy : y ≠ Mark.wen) {w : List Mark}
    (hc : w.count y ≤ 1) (h : y ∈ w → [Mark.wen, y] <:+: w) :
    swapAdj Mark.wen y (swapAdj Mark.wen y w).reverse = w.reverse := by
  rcases OneArrow.swapAdj_cases Mark.wen y w with ⟨hn, he⟩ | ⟨p, r, rfl, he⟩
  · rw [he]
    exact ArrowFlow.swapAdj_of_not_mem _ _ _ fun hm => hn (h (List.mem_reverse.1 hm))
  · rw [he]
    have hr : y ∉ r := fun hr => by
      have := List.count_pos_iff.2 hr
      simp only [List.count_append, List.count_cons_self, List.count_cons_of_ne hy.symm] at hc
      omega
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    exact Mark.swapAdj_append_of_not_mem _ (fun h => hr (List.mem_reverse.1 h)) _

/-- Moving a wen past the mark `y` that follows it and reversing everything: moving the wen past
`y` again gives the reversed diagram. -/
theorem mapWords_swapAdj_reverseAll {y : Mark} (hd : d.Valid) (hy : y ≠ Mark.wen)
    (h : Before Mark.wen y d) :
    (d.mapWords (swapAdj Mark.wen y)).reverseAll.mapWords (swapAdj Mark.wen y) = d.reverseAll := by
  obtain ⟨u, hu, hinf⟩ := h
  have hyu : y ∈ u := hinf.subset (by simp)
  have hcount : ∀ w ∈ d.words, w.count y ≤ 1 := fun w hw =>
    ((List.sublist_flatten_of_mem hw).count_le y).trans
      (ArrowFlow.count_marks_of_valid hd hy (List.mem_flatten.2 ⟨u, hu, hyu⟩)).le
  rw [reverseAll_mapWords (f := swapAdj Mark.wen y)
    (g := fun w => (swapAdj Mark.wen y w.reverse).reverse) (fun w _ => by rw [List.reverse_reverse]),
    mapWords_mapWords]
  refine mapWords_eq_self fun w hw => ?_
  rw [words_reverseAll] at hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
  rw [Function.comp_apply, List.reverse_reverse]
  exact swapAdj_reverse_swapAdj hy (hcount v hv) fun hyv =>
    hd.eq_of_mem_words hu hv hy hyu hyv ▸ hinf

/-- The flip relations of the reversed diagram: they go the other way. -/
theorem MoveFR.reverseAll (hd : d.Valid) (h : MoveFR d d') :
    d' = d ∨ MoveFR d'.reverseAll d.reverseAll := by
  obtain ⟨c, hc, rfl | ⟨hb, rfl⟩⟩ := h
  · by_cases hb : Before Mark.wen (Mark.under c) d
    · exact Or.inr ⟨c, hc, Or.inl (mapWords_swapAdj_reverseAll hd (under_ne_wen c) hb).symm⟩
    · exact Or.inl (mapWords_eq_self fun w hw => by
        rcases OneArrow.swapAdj_cases Mark.wen (Mark.under c) w with ⟨-, he⟩ | ⟨p, r, rfl, -⟩
        · exact he
        · exact (hb ⟨_, hw, p, r, by simp⟩).elim)
  · refine Or.inr ⟨c, ?_, Or.inr ⟨?_, ?_⟩⟩
    · have : (d.mapWords (swapAdj Mark.wen (Mark.over c))).chords = d.chords := rfl
      rw [reverseAll_modifyChord]
      exact List.mem_range.2 ((List.length_modify _ _ _).symm ▸ List.mem_range.1 hc)
    · rw [before_reverseAll]
      obtain ⟨w, hw, hinf⟩ := hb
      refine ⟨swapAdj Mark.wen (Mark.over c) w, ?_, ?_⟩
      · exact (words_mapWords (swapAdj Mark.wen (Mark.over c)) d).symm ▸ List.mem_map_of_mem hw
      · rcases OneArrow.swapAdj_cases Mark.wen (Mark.over c) w with ⟨hn, -⟩ | ⟨p, r, -, he⟩
        · exact (hn hinf).elim
        · exact ⟨p, r, by rw [he]; simp⟩
    · have e := mapWords_swapAdj_reverseAll hd (over_ne_wen c) hb
      have h2 : ∀ X : Diagram Bool, (X.modifyChord not c).modifyChord not c = X := fun X => by
        refine ext_of rfl rfl rfl rfl rfl ?_
        change (X.chords.modify c not).modify c not = X.chords
        rw [List.modify_modify_eq, Bool.involutive_not.comp_self, List.modify_id]
      calc d.reverseAll = (d.mapWords (swapAdj Mark.wen (Mark.over c))).reverseAll.mapWords
            (swapAdj Mark.wen (Mark.over c)) := e.symm
        _ = _ := (h2 _).symm

/-- A pair of neighbouring wens in a word does not change the word with all pairs cancelled. -/
theorem cancelWens_append_pair (p r : List Mark) :
    cancelWens (p ++ Mark.wen :: Mark.wen :: r) = cancelWens (p ++ r) := by
  induction p with
  | nil => exact cancelWens_pair r
  | cons a p ih => exact congrArg (consCancel a) ih

/-- Two neighbouring wens of the reversed diagram cancel. -/
theorem MoveW2.cong_reverseAll {κ : Type} {u : κ → Diagram Bool → Diagram Bool} (hd : d.Valid)
    (hd' : d'.Valid) (h : MoveW2 d d') : Cong WRel u d.reverseAll d'.reverseAll := by
  refine cong_of_cancelWens_eq ((valid_reverseAll d).2 hd) ((valid_reverseAll d').2 hd') ?_
  obtain rfl : d' = d.mapWords dropWens := h
  rw [reverseAll_mapWords (f := dropWens) (g := fun w => (dropWens w.reverse).reverse)
    (fun w _ => by rw [List.reverse_reverse]), mapWords_mapWords]
  refine mapWords_congr fun w _ => ?_
  obtain ⟨v, rfl⟩ : ∃ v : List Mark, w = v.reverse := ⟨w.reverse, (List.reverse_reverse w).symm⟩
  rw [Function.comp_apply, List.reverse_reverse]
  rcases OneArrow.dropWens_cases v with he | ⟨p, r, rfl, he⟩
  · rw [he]
  · rw [he]
    simpa using cancelWens_append_pair r.reverse p.reverse

/-- Marks that follow each other still do when a mark is put next to an end. -/
theorem before_insertAt {x y : Mark} (h : Before x y d) (ε : End) (z : Mark) :
    Before x y (insertAt ε z d) := by
  obtain ⟨w, hw, hxy⟩ := h
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
    refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hs)), ?_⟩
    split_ifs
    · exact List.infix_cons hxy
    · exact hxy.trans (List.prefix_append _ _).isInfix
    · exact hxy
  · exact ⟨w, List.mem_append_right _ hw, hxy⟩

/-- Putting a mark next to an end keeps the ends of the edges apart. -/
theorem ends_ne_insertAt (h : ∀ s ∈ d.strands, s.1 ≠ s.2.2) (ε : End) (x : Mark) :
    ∀ s ∈ (insertAt ε x d).strands, s.1 ≠ s.2.2 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  split_ifs <;> exact h t ht

/-- Replacing the marks by words keeps the ends of the edges apart. -/
theorem ends_ne_bindMarks (h : ∀ s ∈ d.strands, s.1 ≠ s.2.2) (f : Mark → List Mark) :
    ∀ s ∈ (d.bindMarks f).strands, s.1 ≠ s.2.2 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  exact h t ht

/-- The reversed diagram after the fourth move: the two passages of the moved piece stand in the
opposite order. -/
theorem reverseAll_moveR4 (hd : d.Valid) (up : Bool) {v : ℕ} (hv : v < d.vertices.length) (c : ℕ) :
    (moveR4 up v c d).reverseAll =
      (insertAt (End.leg v 2) (stemMark up d.chords.length)
        (insertAt (End.leg v 1) (stemMark up c)
          (d.reverseAll.bindMarks fun x => (r4Marks up v c d x).reverse))).setChords
        (d.chords.set c (r4Sign v c d.reverseAll 1) ++ [r4Sign v c d.reverseAll 2]) := by
  have h1 := ends_ne_bindMarks hd.ends_ne (r4Marks up v c d)
  rw [moveR4_eq, reverseAll_setChords, reverseAll_insertAt (ends_ne_insertAt h1 _ _),
    reverseAll_insertAt h1, reverseAll_bindMarks, r4Sign_reverseAll hd.1 hv,
    r4Sign_reverseAll hd.1 hv]

/-- The fourth move of the reversed diagram, for a piece that passes under the vertex. -/
theorem moveR4_false_reverseAll (hd : d.Valid) {v : ℕ} (hv : v < d.vertices.length) (c : ℕ) :
    moveR4 false v c d.reverseAll = (moveR4 false v c d).reverseAll := by
  have key : r4Marks false v c d.reverseAll = fun x => (r4Marks false v c d x).reverse := by
    have hi : innerFirst false v c d.reverseAll = !innerFirst false v c d := by
      unfold innerFirst
      rw [isSome_strandFrom_reverseAll hd.1 hv]
      change ((sgn d c == !_) == d.vertices.getD v true) = _
      cases sgn d c <;> cases (d.strandFrom (End.leg v 0)).isSome <;>
        cases d.vertices.getD v true <;> rfl
    funext x
    unfold r4Marks
    rw [hi]
    split_ifs with h1 h2 h3 h4 <;> simp_all <;> rfl
  rw [reverseAll_moveR4 hd false hv, ← key]
  rfl

/-- Replacing the marks by words and renaming the new marks. -/
theorem mapMarks_bindMarks (f : Mark → Mark) (g : Mark → List Mark) (d : Diagram Bool) :
    (d.bindMarks g).mapMarks f = d.bindMarks fun x => (g x).map f := by
  refine ext_of rfl rfl rfl ?_ ?_ rfl
  · change (d.strands.map _).map _ = d.strands.map _
    rw [List.map_map]
    exact List.map_congr_left fun s _ => by simp [List.map_flatMap]
  · change (d.loops.map _).map _ = d.loops.map _
    rw [List.map_map]
    exact List.map_congr_left fun w _ => by simp [List.map_flatMap]

/-- The words after every mark is replaced by a word. -/
theorem words_bindMarks (f : Mark → List Mark) (d : Diagram Bool) :
    (d.bindMarks f).words = d.words.map fun w => w.flatMap f := by
  change (d.strands.map _).map _ ++ d.loops.map _ = (d.strands.map _ ++ d.loops).map _
  rw [List.map_append, List.map_map, List.map_map]
  rfl

/-- The choice of the chords does not change which marks follow each other. -/
theorem before_setChords {x y : Mark} (cs : List Bool) :
    Before x y (d.setChords cs) ↔ Before x y d :=
  Iff.rfl

/-- Choosing the chords after a change of the marks. -/
theorem swapMarks_setChords (x y : Mark) (cs : List Bool) (d : Diagram Bool) :
    (d.setChords cs).swapMarks x y = (d.swapMarks x y).setChords cs :=
  rfl

/-- The fourth move of the reversed diagram, for a piece that passes over the vertex: its two
passages are exchanged after the move. -/
theorem moveR4_true_reverseAll (hd : d.Valid) {v : ℕ} (hv : v < d.vertices.length) {c : ℕ}
    (hc : c < d.chords.length) :
    MoveOC (moveR4 true v c d).reverseAll (moveR4 true v c d.reverseAll) := by
  have hn : c ≠ d.chords.length := hc.ne
  have hd' := (valid_reverseAll d).2 hd
  have e := reverseAll_moveR4 hd true hv c
  have hm : r4Marks true v c d (Mark.over c) = [Mark.over c, Mark.over d.chords.length] := by
    have h1 : Mark.over c ≠ stemMark true c := movedMark_ne_stemMark true c c
    have h2 : Mark.over c = movedMark true c := rfl
    rw [r4Marks, if_neg h1, if_pos h2]
    rfl
  have hb : Before (Mark.over d.chords.length) (Mark.over c)
      (d.reverseAll.bindMarks fun x => (r4Marks true v c d x).reverse) := by
    obtain ⟨w, hw, hcw⟩ := List.mem_flatten.1 (hd'.mem_marks hc).1
    obtain ⟨p, r, rfl⟩ := List.append_of_mem hcw
    refine ⟨(p ++ Mark.over c :: r).flatMap fun x => (r4Marks true v c d x).reverse, ?_, ?_⟩
    · rw [words_bindMarks]
      exact List.mem_map_of_mem hw
    · rw [List.flatMap_append, List.flatMap_cons, hm]
      exact ⟨_, _, List.append_assoc _ _ _⟩
  refine ⟨c, ?_, d.chords.length, ?_, ?_, ?_⟩
  · rw [e]
    exact List.mem_range.2 (by simp; omega)
  · rw [e]
    exact List.mem_range.2 (by simp)
  · rw [e]
    exact Or.inr ((before_setChords _).2 (before_insertAt (before_insertAt hb _ _) _ _))
  · obtain ⟨f, hf⟩ : ∃ f : Mark → Mark, f = fun z => if z = Mark.over c then
        Mark.over d.chords.length else if z = Mark.over d.chords.length then Mark.over c else z :=
      ⟨_, rfl⟩
    have hsw : ∀ X : Diagram Bool,
        X.swapMarks (Mark.over c) (Mark.over d.chords.length) = X.mapMarks f := fun X => by
      rw [hf]
      rfl
    have hs : ∀ k, f (stemMark true k) = stemMark true k := fun k => by
      have h1 : ∀ j, stemMark true k ≠ Mark.over j := fun j => (movedMark_ne_stemMark true j k).symm
      rw [hf]
      simp only [if_neg (h1 _)]
    rw [e, moveR4_eq, swapMarks_setChords, hsw, Orientation.mapMarks_insertAt,
      Orientation.mapMarks_insertAt, mapMarks_bindMarks, hs, hs]
    refine congrArg (fun X => (insertAt (End.leg v 2) (stemMark true d.chords.length)
      (insertAt (End.leg v 1) (stemMark true c) X)).setChords
      (d.chords.set c (r4Sign v c d.reverseAll 1) ++ [r4Sign v c d.reverseAll 2]))
      (bindMarks_congr fun x hx => ?_)
    by_cases h1 : x = stemMark true c
    · rw [h1, r4Marks_stem, r4Marks_stem]
      rfl
    by_cases h2 : x = Mark.over c
    · have hm' : r4Marks true v c d.reverseAll (Mark.over c) =
          [Mark.over c, Mark.over d.chords.length] := hm
      have h3 : Mark.over d.chords.length ≠ Mark.over c := fun h3 =>
        hn (SKTG.pieceMark_eq_iff (o := true) (o' := true) |>.1 h3).2.symm
      rw [h2, hm, hm', hf]
      simp [h3]
    · have h3 : x ≠ Mark.over d.chords.length :=
        SKTG.ne_pieceMark_of_mem_marks hd' hx true le_rfl
      have h4 : ∀ X : Diagram Bool, r4Marks true v c X x = [x] := fun X => by
        rw [r4Marks, if_neg h1]
        exact if_neg h2
      rw [h4, h4, hf]
      simp [h2, h3]

/-- The fourth move and the reversal of everything. -/
theorem MoveR4.cong_reverseAll {κ : Type} {u : κ → Diagram Bool → Diagram Bool} (hd : d.Valid)
    (h : MoveR4 d d') : Cong WRel u d.reverseAll d'.reverseAll := by
  obtain ⟨up, v, hv, c, hc, hn, rfl⟩ := h
  have hv' := List.mem_range.1 hv
  have hc' := List.mem_range.1 hc
  have hdr := (valid_reverseAll d).2 hd
  have h1 : Cong WRel u d.reverseAll (moveR4 up v c d.reverseAll) :=
    Cong.of _ _ (Or.inl ⟨hdr, valid_moveR4 hdr hv' hc', Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨up, v, hv, c, hc, nextTo_reverseAll.2 hn, rfl⟩)))))⟩)
  cases up
  · rwa [moveR4_false_reverseAll hd hv'] at h1
  · exact Cong.trans _ _ h1 (Cong.symm _ _ (Cong.of _ _ (Or.inl
      ⟨(valid_reverseAll _).2 (valid_moveR4 hd hv' hc'), valid_moveR4 hdr hv' hc',
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (moveR4_true_reverseAll hd hv' hc')))))))⟩)))

/-- **The relations of w-tangled foams and the reversal of everything**: two diagrams that are
related have congruent reverses. -/
theorem WRel.cong_reverseAll {κ : Type} {u : κ → Diagram Bool → Diagram Bool} (h : WRel d d') :
    Cong WRel u d.reverseAll d'.reverseAll := by
  have of : ∀ {a b : Diagram Bool}, a.Valid → b.Valid → (Same a.reverseAll b.reverseAll ∨
      Renumber a.reverseAll b.reverseAll ∨ MoveR1s a.reverseAll b.reverseAll ∨
      MoveR2 a.reverseAll b.reverseAll ∨ MoveR3 a.reverseAll b.reverseAll ∨
      MoveR4 a.reverseAll b.reverseAll ∨ MoveOC a.reverseAll b.reverseAll ∨
      MoveCP a.reverseAll b.reverseAll) → Cong WRel u a.reverseAll b.reverseAll :=
    fun ha hb h => Cong.of _ _ (Or.inl ⟨(valid_reverseAll _).2 ha, (valid_reverseAll _).2 hb, h⟩)
  rcases h with ⟨hd, hd', h⟩ | ⟨hd, hd', h⟩
  · rcases h with h | h | h | h | h | h | h | h
    · exact of hd hd' (Or.inl h.reverseAll)
    · exact of hd hd' (Or.inr (Or.inl h.reverseAll))
    · exact of hd hd' (Or.inr (Or.inr (Or.inl h.reverseAll)))
    · exact of hd hd' (Or.inr (Or.inr (Or.inr (Or.inl h.reverseAll))))
    · exact of hd hd' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.reverseAll hd))))))
    · exact h.cong_reverseAll hd
    · exact of hd hd' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.reverseAll)))))))
    · exact of hd hd' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.reverseAll)))))))
  · rcases h with h | h | h | h
    · rcases h.reverseAll hd with rfl | h
      · exact Cong.refl _ _ _
      · exact Cong.symm _ _ (Cong.of _ _ (Or.inr ⟨(valid_reverseAll _).2 hd',
          (valid_reverseAll _).2 hd, Or.inl h⟩))
    · exact h.cong_reverseAll hd hd'
    · exact Cong.of _ _ (Or.inr ⟨(valid_reverseAll _).2 hd, (valid_reverseAll _).2 hd',
        Or.inr (Or.inr (Or.inl (h.reverseAll hd)))⟩)
    · exact Cong.of _ _ (Or.inr ⟨(valid_reverseAll _).2 hd, (valid_reverseAll _).2 hd',
        Or.inr (Or.inr (Or.inr (h.reverseAll hd)))⟩)

end WFoamB
