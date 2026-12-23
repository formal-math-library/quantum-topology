import Canon.Lemmas.WFoam.UnwenMoves

/-!
# Every relation of w-tangled foams with the wens left out

Equality on a skeleton, renumbering of the crossings and the fourth Reidemeister move give the
same relation when the wens are left out, and the flip relations, W², CW and TV give equal
diagrams; with the cases of `Canon.Lemmas.WFoam.UnwenMoves` this is the step of the proof of
Proposition 4.22 of Bar-Natan and Dancso for each relation (`WFoamB.WRel.wenStep`).

## Main results

* `WFoamB.WRel.wenStep`, `WFoamB.WRel.length_loops`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {a b : Diagram Bool} {p : End → Bool}

/-- Equality on a skeleton without the wens. -/
theorem wenStep_same (ha : a.Valid) (hl : a.loops = []) (hb : b.Valid) (h : Same a b) :
    WenStep a b ∧ WenStep b a := by
  have hlb : b.loops = [] := by
    have := h.2.2.2.2.2.length_eq
    exact List.length_eq_zero_iff.1 (by simpa [hl] using this)
  refine wenStep_both id (fun _ => rfl) (fun _ _ => rfl) (fun p => ⟨fun hp => ⟨hp.leg,
    fun s hs => hp.edge s (h.2.2.2.2.1.subset hs)⟩, fun hp => ⟨hp.leg,
    fun s hs => hp.edge s (h.2.2.2.2.1.symm.subset hs)⟩⟩) fun p _ => ?_
  refine Cong.of _ _ ⟨ha.unwen p, hb.unwen p, Or.inl ⟨h.1, congrArg (twistTypes p) h.2.1,
    h.2.2.1, ?_, h.2.2.2.2.1.map _, ?_⟩⟩
  · have hflag : ∀ z, b.markFlag p z = a.markFlag p z := fun z =>
      Bool.eq_iff_iff.2 (by simp only [markFlag, List.any_eq_true, h.2.2.2.2.1.mem_iff])
    change (b.unwen p).chords = (a.unwen p).chords
    simp only [chords_unwen, h.2.2.2.1, hflag]
  · rw [loops_unwen hl, loops_unwen hlb]

/-- Renumbering of the crossings without the wens. -/
theorem wenStep_renumber (ha : a.Valid) (hl : a.loops = []) (hb : b.Valid) (h : Renumber a b) :
    WenStep a b ∧ WenStep b a := by
  obtain ⟨i, hi, j, hj, rfl⟩ := h
  refine wenStep_of_wenSame (wenSame_swapChords a i j) fun p _ => Cong.of _ _
    ⟨ha.unwen p, hb.unwen p, Or.inr (Or.inl ⟨i, by rwa [crossings_unwen], j,
      by rwa [crossings_unwen], ?_⟩)⟩
  set f : ℕ → ℕ := fun c => if c = i then j else if c = j then i else c with hf
  have hff : ∀ c, f (f c) = c := fun c => by simp only [hf]; split_ifs <;> simp_all
  have hlt : ∀ c < a.chords.length, f c < a.chords.length := fun c hc => by
    simp only [hf]
    split_ifs
    · exact List.mem_range.1 hj
    · exact List.mem_range.1 hi
    · exact hc
  have hsw : ∀ d : Diagram Bool, d.chords.length = a.chords.length →
      (d.swapChords i j).chords.length = a.chords.length ∧
        ∀ c < a.chords.length, sgn (d.swapChords i j) c = sgn d (f c) := by
    intro d hd
    have e : (d.swapChords i j).chords =
        (List.range a.chords.length).map fun c => d.chords.getD (f c) true := by
      change (List.range d.chords.length).filterMap (fun c => d.chords[f c]?) = _
      rw [hd]
      refine (List.filterMap_congr fun c hc => ?_).trans
        (congrFun List.filterMap_eq_map _)
      have hc' : f c < d.chords.length := hd ▸ hlt c (List.mem_range.1 hc)
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc']
    exact ⟨by rw [e]; simp, fun c hc => by simp [sgn, e, List.getD_eq_getElem?_getD, hc]⟩
  have hS : (a.swapChords i j).strands =
      a.strands.map fun s => (s.1, s.2.1.flatMap (fun z => [Mark.map f z]), s.2.2) := by
    change a.strands.map _ = _
    simp only [List.map_eq_flatMap, hf]
  obtain ⟨l1, s1⟩ := hsw a rfl
  obtain ⟨l2, s2⟩ := hsw (a.unwen p) (by simp [chords_unwen])
  refine ext_of_loops rfl rfl rfl ?_ (loops_unwen (by change a.loops.map _ = []; rw [hl]; rfl) p)
    (by change (a.unwen p).loops.map _ = []; rw [loops_unwen hl]; rfl) (chords_ext ?_ fun c hc => ?_)
  · refine (strands_unwen_flatMap (p := p) p hS fun z _ => dropWen_comm
      (g := fun z => [Mark.map f z]) (x := z) rfl fun hz u hu => ?_).trans ?_
    · rw [List.mem_singleton.1 hu]
      exact fun e => hz ((Mark.map_eq_wen _ z).1 e)
    · change _ = (a.unwen p).strands.map _
      simp only [List.map_eq_flatMap, hf]
  · rw [l2]
    simpa [chords_unwen] using l1
  · have hc' : c < a.chords.length := by simpa [chords_unwen, l1] using hc
    rw [sgn_unwen p (a.swapChords i j) (by rwa [l1]), s1 c hc', s2 c hc',
      sgn_unwen p a (hlt c hc'),
      markFlag_map_flatMap hS (z₀ := Mark.over (f c)) (over_ne_wen _)
        (fun x _ => by
          by_cases hx : x = Mark.wen
          · rw [hx]; rfl
          · simp [hx, wenCount, Mark.map_eq_wen])
        fun x _ => ?_]
    rcases x with (x | x) | u
    · change Mark.over c ∈ [Mark.over (f x)] ↔ Mark.over x = Mark.over (f c)
      simp only [List.mem_singleton, over_inj]
      exact ⟨fun e => by rw [e, hff], fun e => by rw [e, hff]⟩
    · change Mark.over c ∈ [Mark.under (f x)] ↔ Mark.under x = Mark.over (f c)
      simp [Ne.symm (under_ne_over _ _), under_ne_over]
    · change Mark.over c ∈ [Mark.wen] ↔ Mark.wen = Mark.over (f c)
      simp [over_ne_wen, Ne.symm (over_ne_wen (f c))]

/-- A mark next to an end stays next to it when a mark is put next to another end. -/
theorem NextTo.insertAt_of_ne {σ : Type} {d : Diagram σ} {x y : Mark} {ε ε' : End}
    (h : NextTo x ε d) (hne : ε ≠ ε') : NextTo x ε (insertAt ε' y d) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [if_neg (fun e => hne (h1.symm.trans e))]
    split_ifs
    · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 h2
      exact ⟨h1, by simp [ht]⟩
    · exact ⟨h1, h2⟩
  · right
    split_ifs with e1 e2
    · obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 h2
      exact ⟨h1, by simp [ht, List.getLast?_cons]⟩
    · exact absurd (h1.symm.trans e2) hne
    · exact ⟨h1, h2⟩

/-- Putting a passage next to an end commutes with leaving out the wens. -/
theorem bindMarks_dropWen_insertAt {σ : Type} (d : Diagram σ) (ε : End) {x : Mark}
    (hx : x ≠ Mark.wen) :
    (insertAt ε x d).bindMarks Mark.dropWen = insertAt ε x (d.bindMarks Mark.dropWen) := by
  refine ext_of rfl rfl rfl ?_ rfl rfl
  change (d.strands.map _).map _ = (d.strands.map _).map _
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp [Mark.dropWen, hx]

/-- The words without wens are the filtered words. -/
theorem flatMap_dropWen (w : List Mark) :
    w.flatMap Mark.dropWen = w.filter fun x => x ≠ Mark.wen := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases hx : x = Mark.wen <;> simp [Mark.dropWen, hx]

/-- The marks after a move R4 commute with leaving out the wens. -/
theorem r4Marks_dropWen (up : Bool) (v c : ℕ) (x : Mark) :
    (r4Marks up v c a x).flatMap Mark.dropWen =
      (Mark.dropWen x).flatMap (r4Marks up v c a) := by
  refine dropWen_comm (g := r4Marks up v c a) (x := x) ?_ fun hx y hy => ?_
  · simp [r4Marks, Ne.symm (stemMark_ne_wen up c), Ne.symm (movedMark_ne_wen up c)]
  · unfold r4Marks at hy
    split_ifs at hy <;> simp at hy
    all_goals first
      | (rcases hy with rfl | rfl <;> exact movedMark_ne_wen _ _)
      | (subst hy; exact hx)

/-- The parity at the tail of a crossing after a move R4: the two crossings of the move have
that of the crossing they replace. -/
theorem markFlag_moveR4 (ha : a.Valid) {up : Bool} {v c : ℕ} (hv : v < a.vertices.length)
    (hb : (moveR4 up v c a).Valid) (hp : IsPotential p a)
    (hn : NextTo (if up then Mark.under c else Mark.over c) (End.leg v 0) a) (k : ℕ) :
    (moveR4 up v c a).markFlag p (Mark.over k) =
      if k = c ∨ k = a.chords.length then a.markFlag p (Mark.over c)
      else a.markFlag p (Mark.over k) := by
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = a.bindMarks (r4Marks up v c a) := ⟨_, rfl⟩
  have hS : a₁.strands = a.strands.map fun s =>
      (s.1, s.2.1.flatMap (r4Marks up v c a), s.2.2) := by rw [ha₁]; rfl
  have hw : ∀ x ∈ a.marks, wenCount (r4Marks up v c a x) = wenCount [x] := fun x _ => by
    by_cases hxw : x = Mark.wen
    · rw [hxw]
      simp [r4Marks, Ne.symm (stemMark_ne_wen up c), Ne.symm (movedMark_ne_wen up c)]
    · have h := r4Marks_dropWen (a := a) up v c x
      rw [flatMap_dropWen, Mark.dropWen, if_neg hxw, List.flatMap_singleton] at h
      rw [show wenCount [x] = 0 by simp [wenCount, hxw]]
      refine List.count_eq_zero.2 fun e => ?_
      rw [← h] at e
      simpa using (List.mem_filter.1 e).2
  have hB : ∀ z, (moveR4 up v c a).markFlag p z = (insertAt (End.leg v 2)
      (stemMark up a.chords.length) (insertAt (End.leg v 1) (stemMark up c) a₁)).markFlag p z :=
    fun z => by rw [ha₁]; rfl
  have hout : ∀ (z : Mark) (z₀ : Mark), z₀ ≠ Mark.wen → stemMark up c ≠ z →
      stemMark up a.chords.length ≠ z →
      (∀ x ∈ a.marks, (z ∈ r4Marks up v c a x ↔ x = z₀)) →
      (moveR4 up v c a).markFlag p z = a.markFlag p z₀ := by
    intro z z₀ hz0 h1 h2 h3
    rw [hB, markFlag_insertAt (stemMark_ne_wen up _) h2,
      markFlag_insertAt (stemMark_ne_wen up _) h1]
    exact markFlag_map_flatMap hS hz0 hw h3
  by_cases hkn : k = c ∨ k = a.chords.length
  · rw [if_pos hkn]
    cases up with
    | false =>
      have hpB : IsPotential p (moveR4 false v c a) :=
        (isPotential_congr (wenSame_moveR4 false v c a).2 p).1 hp
      have hlegs : ∀ l : Leg, ∃ s ∈ a₁.strands, s.1 = End.leg v l ∨ s.2.2 = End.leg v l := by
        intro l
        obtain ⟨s, hs, hse⟩ := ha.exists_strand_leg hv l
        exact ⟨(s.1, s.2.1.flatMap (r4Marks false v c a), s.2.2),
          by rw [hS]; exact List.mem_map.2 ⟨s, hs, rfl⟩, hse⟩
      have hne : End.leg v 1 ≠ End.leg v 2 := by simp [leg_inj]
      have hstem : a.markFlag p (Mark.over c) = p (End.leg v 0) :=
        markFlag_of_nextTo ha hp (over_ne_wen c) hn
      have hmem : ∀ (ε : End) (m : ℕ), NextTo (Mark.over m) ε (insertAt (End.leg v 2)
          (stemMark false a.chords.length) (insertAt (End.leg v 1) (stemMark false c) a₁)) →
          NextTo (Mark.over m) ε (moveR4 false v c a) := fun ε m h => by
        obtain ⟨s, hs, h⟩ := h
        exact ⟨s, by rw [ha₁] at hs; exact hs, h⟩
      rw [hstem]
      rcases hkn with rfl | rfl
      · rw [markFlag_of_nextTo hb hpB (over_ne_wen k) (ε := End.leg v 1)
          (hmem _ _ ?_), hpB.leg]
        exact NextTo.insertAt_of_ne (nextTo_insertAt (hlegs 1)) hne
      · rw [markFlag_of_nextTo hb hpB (over_ne_wen _) (ε := End.leg v 2)
          (hmem _ _ ?_), hpB.leg]
        refine nextTo_insertAt ?_
        obtain ⟨s, hs, hse⟩ := hlegs 2
        refine ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩
        split_ifs <;> exact hse
    | true =>
      refine hout _ _ (over_ne_wen c) (under_ne_over _ _) (under_ne_over _ _) fun x hx => ?_
      have hxlt : ∀ m, x.chord = some m → m < a.chords.length := fun m => ha.chord_lt hx
      unfold r4Marks
      simp only [stemMark, movedMark, innerFirst, Bool.true_or, if_true]
      by_cases hxs : x = Mark.under c
      · simp [hxs, under_ne_over]
      by_cases hxm : x = Mark.over c
      · subst hxm
        rcases hkn with rfl | rfl <;> simp [Ne.symm (under_ne_over _ _)]
      · simp only [hxs, hxm, if_false, List.mem_singleton, iff_false]
        rcases hkn with rfl | rfl
        · exact fun e => hxm e.symm
        · exact fun e => absurd (hxlt a.chords.length (e ▸ rfl)) (Nat.lt_irrefl _)
  · rw [if_neg hkn]
    rw [not_or] at hkn
    refine hout _ _ (over_ne_wen k) ?_ ?_ fun x hx => ?_
    · cases up <;> simp [stemMark, over_inj, under_ne_over, Ne.symm hkn.1]
    · cases up <;> simp [stemMark, over_inj, under_ne_over, Ne.symm hkn.2]
    · unfold r4Marks
      by_cases hxs : x = stemMark up c
      · subst hxs
        cases up <;> simp [stemMark, over_inj, under_ne_over, Ne.symm hkn.1]
      by_cases hxm : x = movedMark up c
      · subst hxm
        rw [if_neg hxs, if_pos rfl]
        cases up <;> cases innerFirst _ v c a <;>
          simp [movedMark, over_inj, under_ne_over, Ne.symm (under_ne_over _ _), hkn.1, hkn.2,
            Ne.symm hkn.1]
      · simp [hxs, hxm, eq_comm]

/-- The fourth Reidemeister move with the wens left out. -/
theorem unwen_moveR4 (ha : a.Valid) (hl : a.loops = []) {up : Bool} {v c : ℕ}
    (hv : v < a.vertices.length) (hc : c < a.chords.length) (hb : (moveR4 up v c a).Valid)
    (hp : IsPotential p a)
    (hn : NextTo (if up then Mark.under c else Mark.over c) (End.leg v 0) a) :
    (moveR4 up v c a).unwen p = moveR4 up v c (a.unwen p) := by
  obtain ⟨A, hA⟩ : ∃ A, A = a.unwen p := ⟨_, rfl⟩
  rw [← hA]
  have hAn : A.chords.length = a.chords.length := by simp [hA, chords_unwen]
  have haway : ∀ ε, (A.strandFrom ε).isSome = (a.strandFrom ε).isSome := fun ε => by
    rw [hA]
    change ((a.bindMarks Mark.dropWen).strandFrom ε).isSome = _
    rw [strandFrom_bindMarks, Option.isSome_map]
  have hfirst : innerFirst up v c A = innerFirst up v c a := by
    cases up with
    | false =>
      unfold innerFirst
      have ht : A.vertices.getD v true = (a.vertices.getD v true != p (End.leg v 0)) := by
        rw [hA]
        change (twistTypes p a.vertices).getD v true = _
        rw [getD_eq_getElem_of_lt _ _ (by rwa [length_twistTypes]), getElem_twistTypes _ _ hv,
          getD_eq_getElem_of_lt _ _ hv]
      rw [haway, ht, hA, sgn_unwen p a hc, markFlag_of_nextTo ha hp (over_ne_wen c) hn]
      cases sgn a c <;> cases a.vertices.getD v true <;> cases p (End.leg v 0) <;>
        cases (a.strandFrom (End.leg v 0)).isSome <;> rfl
    | true => rfl
  have hr4 : r4Marks up v c A = r4Marks up v c a := by
    funext z
    unfold r4Marks
    rw [hfirst, hAn]
  have hlB : (moveR4 up v c a).loops = [] := by
    change a.loops.map _ = []
    rw [hl]
    rfl
  have hlA : (moveR4 up v c A).loops = [] := by
    change A.loops.map _ = []
    rw [hA, loops_unwen hl]
    rfl
  refine ext_of_loops ?_ ?_ ?_ ?_ (loops_unwen hlB p) hlA (chords_ext ?_ fun k hk => ?_)
  · rw [hA]; rfl
  · rw [hA]; rfl
  · rw [hA]; rfl
  · have hwords : ((a.bindMarks (r4Marks up v c a)).bindMarks Mark.dropWen).strands =
        (A.bindMarks (r4Marks up v c a)).strands := by
      rw [hA]
      change _ = ((a.bindMarks Mark.dropWen).bindMarks (r4Marks up v c a)).strands
      rw [Orientation.bindMarks_bindMarks, Orientation.bindMarks_bindMarks]
      change a.strands.map _ = a.strands.map _
      refine List.map_congr_left fun s _ => Prod.ext rfl (Prod.ext ?_ rfl)
      exact List.flatMap_congr fun x _ => r4Marks_dropWen up v c x
    have hins : ∀ (X : Diagram Bool) (ε : End) (m : Mark),
        (insertAt ε m X).strands = X.strands.map (fun s =>
          if s.1 = ε then (s.1, m :: s.2.1, s.2.2)
          else if s.2.2 = ε then (s.1, s.2.1 ++ [m], s.2.2) else s) := fun _ _ _ => rfl
    have e1 : ∀ (X : Diagram Bool) (cs : List Bool), (X.setChords cs).strands = X.strands :=
      fun _ _ => rfl
    have e2 : ∀ X : Diagram Bool, X.strands.map (fun s =>
        (s.1, s.2.1.flatMap Mark.dropWen, s.2.2)) = (X.bindMarks Mark.dropWen).strands :=
      fun _ => rfl
    rw [strands_unwen, moveR4_eq, moveR4_eq, hr4, hAn, e1, e1, e2,
      bindMarks_dropWen_insertAt _ _ (stemMark_ne_wen up _),
      bindMarks_dropWen_insertAt _ _ (stemMark_ne_wen up _), hins, hins, hins, hins, hwords]
  · rw [chords_unwen, List.length_map, List.length_zipIdx, R4Frame.chords_length_moveR4,
      R4Frame.chords_length_moveR4, hAn]
  · rw [chords_unwen, List.length_map, List.length_zipIdx, R4Frame.chords_length_moveR4] at hk
    have hsgn : ∀ d : Diagram Bool, d.chords.length = a.chords.length →
        sgn (moveR4 up v c d) k = if k = c then r4Sign v c d 1
          else if k = a.chords.length then r4Sign v c d 2 else sgn d k := by
      intro d hd
      change (d.chords.set c (r4Sign v c d 1) ++ [r4Sign v c d 2]).getD k true = _
      rw [List.getD_eq_getElem?_getD]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · rw [List.getElem?_append_left (by simpa [hd] using h), List.getElem?_set]
        by_cases hkc : k = c
        · simp [hkc, hd, hc]
        · simp [Ne.symm hkc, hkc, h.ne, sgn, List.getD_eq_getElem?_getD]
      · rw [List.getElem?_append_right (by simp [hd, h])]
        simp [h, hd, (Nat.ne_of_gt hc)]
    have hrs : ∀ l, r4Sign v c A l = (r4Sign v c a l != a.markFlag p (Mark.over c)) := fun l => by
      unfold r4Sign
      rw [haway, haway, hA, sgn_unwen p a hc]
      cases (a.strandFrom (End.leg v 0)).isSome <;> cases (a.strandFrom (End.leg v l)).isSome <;>
        cases sgn a c <;> cases a.markFlag p (Mark.over c) <;> rfl
    rw [sgn_unwen p _ (by rwa [R4Frame.chords_length_moveR4]), markFlag_moveR4 ha hv hb hp hn k,
      hsgn a rfl, hsgn A hAn]
    by_cases hkc : k = c
    · simp [hkc, hrs]
    by_cases hkn : k = a.chords.length
    · simp [hkn, hrs, Nat.ne_of_gt hc]
    · have hk' : k < a.chords.length := by omega
      simp [hkc, hkn, hA, sgn_unwen p a hk']

/-- The fourth Reidemeister move without the wens. -/
theorem wenStep_moveR4 (ha : a.Valid) (hl : a.loops = []) (hb : b.Valid) (h : MoveR4 a b) :
    WenStep a b ∧ WenStep b a := by
  obtain ⟨up, v, hv, c, hc, hn, rfl⟩ := h
  exact wenStep_of_wenSame (wenSame_moveR4 up v c a) fun p hp => Cong.of _ _
    ⟨ha.unwen p, hb.unwen p, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨up, v,
      by simpa [Diagram.unwen, setVertices, length_twistTypes] using hv, c,
      by rwa [crossings_unwen], hn.unwen (by cases up <;> simp [over_ne_wen, under_ne_wen]) p,
      unwen_moveR4 ha hl (List.mem_range.1 hv) (List.mem_range.1 hc) hb hp hn⟩)))))⟩

/-- A change of words that keeps the passages in order and, modulo two, the wens before the tail
of each crossing, except for those crossings whose sign it changes, gives the same diagram
without wens. -/
theorem unwen_of_words (hl : a.loops = []) {g : List Mark → List Mark} {cs : List Bool}
    (hlen : cs.length = a.chords.length)
    (hfilter : ∀ w, (g w).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen)
    (hsign : ∀ c < a.chords.length,
      (cs.getD c true != ((a.mapWords g).setChords cs).markFlag p (Mark.over c)) =
        (sgn a c != a.markFlag p (Mark.over c))) :
    a.unwen p = ((a.mapWords g).setChords cs).unwen p := by
  have hlb : ((a.mapWords g).setChords cs).loops = [] := by
    change a.loops.map g = []
    rw [hl]
    rfl
  have hv : ((a.mapWords g).setChords cs).vertices = a.vertices := rfl
  refine ext_of_loops (d := a.unwen p) (d' := ((a.mapWords g).setChords cs).unwen p) ?_
    (by rw [vertices_unwen, vertices_unwen, hv]) ?_ ?_ (loops_unwen hl p) (loops_unwen hlb p)
    (chords_ext ?_ fun c hc => ?_)
  · exact (rfl : a.ends = _)
  · exact (rfl : a.caps = _)
  · change a.strands.map _ = (a.strands.map _).map _
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, flatMap_dropWen, hfilter]
  · simp only [chords_unwen, List.length_map, List.length_zipIdx]
    exact hlen.symm
  · have hc' : c < a.chords.length := by simpa [chords_unwen] using hc
    rw [sgn_unwen p a hc', sgn_unwen p _ (by change c < cs.length; omega)]
    exact (hsign c hc').symm

/-- The parity at the tail of a crossing when the words are changed. -/
theorem markFlag_mapWords {g : List Mark → List Mark} {c : ℕ} (cs : List Bool)
    (hmem : ∀ w, Mark.over c ∈ g w ↔ Mark.over c ∈ w) (f : Bool)
    (hbefore : ∀ s ∈ a.strands, Mark.over c ∈ s.2.1 →
      wenParityTo (g s.2.1) (Mark.over c) = (wenParityTo s.2.1 (Mark.over c) != f))
    (ha : a.Valid) (hl : a.loops = []) (hc : c < a.chords.length) :
    ((a.mapWords g).setChords cs).markFlag p (Mark.over c) =
      (a.markFlag p (Mark.over c) != f) := by
  have hm := (ha.mem_marks hc).1
  rw [marks_eq_append, hl] at hm
  simp only [List.flatten_nil, List.append_nil, strandMarks, List.mem_flatten,
    List.mem_map] at hm
  obtain ⟨_, ⟨s, hs, rfl⟩, hm⟩ := hm
  rw [ha.markFlag_eq p hs (over_ne_wen c) hm]
  have h1 : ((a.mapWords g).setChords cs).markFlag p (Mark.over c) =
      a.strands.any fun s => decide (Mark.over c ∈ g s.2.1) &&
        (p s.1 != wenParityTo (g s.2.1) (Mark.over c)) := by
    change (List.map _ a.strands).any _ = _
    rw [List.any_map]
    rfl
  rw [h1]
  refine Bool.eq_iff_iff.2 ⟨fun e => ?_, fun e => List.any_eq_true.2 ⟨s, hs, ?_⟩⟩
  · obtain ⟨t, ht, e⟩ := List.any_eq_true.1 e
    simp only [Bool.and_eq_true, decide_eq_true_eq, hmem] at e
    have := ha.eq_strand_of_mem hs ht (over_ne_wen c) hm e.1
    subst this
    rw [hbefore s hs hm] at e
    revert e
    cases p s.1 <;> cases wenParityTo s.2.1 (Mark.over c) <;> cases f <;> simp
  · rw [Bool.and_eq_true, hbefore s hs hm]
    refine ⟨by simpa [hmem] using hm, ?_⟩
    revert e
    cases p s.1 <;> cases wenParityTo s.2.1 (Mark.over c) <;> cases f <;> simp

/-- The flip relations without the wens. -/
theorem wenStep_moveFR (ha : a.Valid) (hl : a.loops = []) (h : MoveFR a b) :
    WenStep a b ∧ WenStep b a := by
  have hmem : ∀ (x : Mark) (k : ℕ) (w : List Mark),
      Mark.over k ∈ swapAdj Mark.wen x w ↔ Mark.over k ∈ w :=
    fun x k w => (swapAdj_perm _ _ w).mem_iff
  have hpar : ∀ {k : ℕ} {w w' : List Mark}, wensBefore k w' % 2 = wensBefore k w % 2 →
      wenParityTo w' (Mark.over k) = (wenParityTo w (Mark.over k) != false) := by
    intro k w w' e
    rw [Bool.bne_false]
    unfold wenParityTo
    exact decide_eq_decide.2 (by unfold wensBefore at e; rw [e])
  obtain ⟨c, hc, rfl | ⟨hb, rfl⟩⟩ := h
  · refine wenStep_of_wenSame (wenSame_mapWords a _ fun w => by rw [wenCount_swapAdj])
      fun p _ => ?_
    rw [unwen_of_words (g := swapAdj Mark.wen (Mark.under c)) (p := p) hl rfl
      (filter_swapAdj_wen _) fun k hk => ?_]
    · exact Cong.refl _ _ _
    · rw [markFlag_mapWords a.chords (hmem _ k) false (fun s _ _ => hpar
        (by rw [wensBefore_swapAdj (under_ne_wen c) (under_ne_over c k)])) ha hl hk,
        Bool.bne_false]
      rfl
  · refine wenStep_of_wenSame ((wenSame_mapWords a _ fun w => by rw [wenCount_swapAdj]).trans
      (wenSame_setChords _ _)) fun p _ => ?_
    have e : (a.mapWords (swapAdj Mark.wen (Mark.over c))).modifyChord not c =
        (a.mapWords (swapAdj Mark.wen (Mark.over c))).setChords (a.chords.modify c not) := rfl
    rw [e, unwen_of_words (g := swapAdj Mark.wen (Mark.over c)) (p := p)
      (cs := a.chords.modify c not) hl (List.length_modify ..)
      (filter_swapAdj_wen _) fun k hk => ?_]
    · exact Cong.refl _ _ _
    have hget : (a.chords.modify c not).getD k true = (sgn a k != decide (c = k)) := by
      rw [getD_eq_getElem_of_lt _ _ (by rwa [List.length_modify]), List.getElem_modify]
      simp only [sgn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      by_cases e : c = k <;> simp [e]
    rw [hget, markFlag_mapWords (a.chords.modify c not) (hmem _ k) (decide (c = k))
      (fun s hs hks => ?_) ha hl hk]
    · cases sgn a k <;> cases decide (c = k) <;> cases a.markFlag p (Mark.over k) <;> rfl
    by_cases hck : c = k
    · subst hck
      obtain ⟨w, hw, hi⟩ := hb
      have hsw : s.2.1 ∈ a.words := List.mem_append_left _ (List.mem_map_of_mem hs)
      have : s.2.1 = w := ha.eq_of_mem_words hsw hw (over_ne_wen c) hks (hi.subset (by simp))
      subst this
      have h1 : s.2.1.count (Mark.over c) ≤ 1 :=
        ((List.sublist_flatten_of_mem hsw).count_le _).trans (ha.count_over hk).le
      have := wensBefore_swapAdj_over s.2.1 h1 hi
      rw [decide_eq_true rfl]
      change decide (wensBefore c _ % 2 = 1) = (decide (wensBefore c _ % 2 = 1) != true)
      rcases Nat.mod_two_eq_zero_or_one (wensBefore c (swapAdj Mark.wen (Mark.over c) s.2.1))
        with h0 | h0 <;> simp [h0] <;> omega
    · rw [decide_eq_false hck]
      exact hpar (by rw [wensBefore_swapAdj (over_ne_wen c) (fun e => hck (over_inj.1 e))])

/-- The relation W² without the wens. -/
theorem wenStep_moveW2 (ha : a.Valid) (hl : a.loops = []) (h : MoveW2 a b) :
    WenStep a b ∧ WenStep b a := by
  rw [show b = a.mapWords dropWens from h]
  refine wenStep_of_wenSame (wenSame_mapWords a _ wenCount_dropWens) fun p _ => ?_
  rw [unwen_of_words (g := dropWens) (p := p) hl rfl filter_dropWens fun k hk => ?_]
  · exact Cong.refl _ _ _
  · have hmem : ∀ w, Mark.over k ∈ dropWens w ↔ Mark.over k ∈ w := fun w => by
      have e := filter_dropWens w
      have h1 : ∀ u : List Mark, Mark.over k ∈ u.filter (fun x => x ≠ Mark.wen) ↔
          Mark.over k ∈ u := fun u => by simp [over_ne_wen]
      rw [← h1 (dropWens w), e, h1]
    rw [markFlag_mapWords a.chords hmem false (fun s _ _ => ?_) ha hl hk, Bool.bne_false]
    · rfl
    · rw [Bool.bne_false]
      change decide (wensBefore k _ % 2 = 1) = decide (wensBefore k _ % 2 = 1)
      rw [wensBefore_dropWens]

/-- The potential changed at an end. -/
theorem dropAt_strand (ha : a.Valid) {ε : End} (hn : NextTo Mark.wen ε a) {s : Strand}
    (hs : s ∈ a.strands) (p : End → Bool) :
    let s' : Strand := if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s
    s'.2.1.flatMap Mark.dropWen = s.2.1.flatMap Mark.dropWen ∧
      (decide (wenCount s'.2.1 % 2 = 1) != (flipAt p ε s.1 != flipAt p ε s.2.2)) =
        (decide (wenCount s.2.1 % 2 = 1) != (p s.1 != p s.2.2)) ∧
      ∀ z, z ≠ Mark.wen → (z ∈ s'.2.1 ↔ z ∈ s.2.1) ∧
        (z ∈ s.2.1 → (flipAt p ε s.1 != wenParityTo s'.2.1 z) = (p s.1 != wenParityTo s.2.1 z)) := by
  have hnd := HasSkeleton.nodup_strandEnds ha.1
  have hne := ends_ne_of_nodup hnd hs
  obtain ⟨s₀, hs₀, h₀⟩ := hn
  by_cases h1 : s.1 = ε
  · have hss : s₀ = s := eq_of_common_end hnd hs₀ hs (h₀.imp And.left And.left) (Or.inl h1)
    subst hss
    obtain ⟨x, w, y⟩ := s₀
    have hw : w.head? = some Mark.wen :=
      h₀.elim And.right fun e => absurd (h1.trans e.1.symm) hne
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hw
    simp only at h1 hne
    subst h1
    have hy : y ≠ x := Ne.symm hne
    refine ⟨by simp [Mark.dropWen], ?_, fun z hz => ⟨by simp [hz], fun _ => ?_⟩⟩
    · simp [flipAt, hy, wenCount]
      rcases Nat.mod_two_eq_zero_or_one (List.count Mark.wen t) with h | h <;>
        cases p x <;> cases p y <;> simp [h, Nat.add_mod]
    · simp only [List.tail_cons, if_true, flipAt, wenParityTo]
      rw [List.takeWhile_cons_of_pos (a := Mark.wen) (by simpa using Ne.symm hz)]
      simp [wenCount]
      rcases Nat.mod_two_eq_zero_or_one
        (List.count Mark.wen (t.takeWhile fun y => decide (y ≠ z))) with h | h <;>
        simp at h <;> cases p x <;> simp [h, Nat.add_mod]
  · by_cases h2 : s.2.2 = ε
    · have hss : s₀ = s := eq_of_common_end hnd hs₀ hs (h₀.imp And.left And.left) (Or.inr h2)
      subst hss
      obtain ⟨x, w, y⟩ := s₀
      have hw : w.getLast? = some Mark.wen :=
        h₀.elim (fun e => absurd e.1 h1) And.right
      obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 hw
      simp only at h1 h2
      subst h2
      refine ⟨by simp [h1, Mark.dropWen], ?_, fun z hz => ⟨by simp [h1, hz], fun hzm => ?_⟩⟩
      · simp [h1, flipAt, wenCount]
        rcases Nat.mod_two_eq_zero_or_one (List.count Mark.wen t) with h | h <;>
          cases p x <;> cases p y <;> simp [h, Nat.add_mod]
      · have hzt : z ∈ t := by simpa [hz] using hzm
        have e : wenParityTo (t ++ [Mark.wen]) z = wenParityTo t z := wenParityTo_append hzt _
        simp [h1, flipAt, e]
    · simp [h1, h2, flipAt]

/-- A wen next to an end is removed and the potential changed at the end: the edge condition
stays, and so do the parities at the passages and the words without wens. -/
theorem dropAt_wen_steps (ha : a.Valid) {ε : End} (hn : NextTo Mark.wen ε a) (p : End → Bool) :
    ((∀ s ∈ (dropAt ε a).strands, decide (wenCount s.2.1 % 2 = 1) =
        (flipAt p ε s.1 != flipAt p ε s.2.2)) ↔
      ∀ s ∈ a.strands, decide (wenCount s.2.1 % 2 = 1) = (p s.1 != p s.2.2)) ∧
    (∀ z, z ≠ Mark.wen → (dropAt ε a).markFlag (flipAt p ε) z = a.markFlag p z) ∧
    (dropAt ε a).strands.map (fun s => (s.1, s.2.1.flatMap Mark.dropWen, s.2.2)) =
      a.strands.map fun s => (s.1, s.2.1.flatMap Mark.dropWen, s.2.2) := by
  have key : ∀ x y : Bool, x = y ↔ (x != y) = false := by decide
  have hS : (dropAt ε a).strands = a.strands.map fun s =>
      if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s := rfl
  have hends : ∀ s : Strand, (if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s).1 = s.1 ∧
      (if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s).2.2 = s.2.2 := fun s => by
    split_ifs <;> simp
  refine ⟨?_, fun z hz => ?_, ?_⟩
  · rw [hS, List.forall_mem_map]
    refine forall₂_congr fun s hs => ?_
    rw [key, key (decide (wenCount s.2.1 % 2 = 1)), (hends s).1, (hends s).2,
      (dropAt_strand ha hn hs p).2.1]
  · unfold markFlag
    rw [hS, List.any_map]
    refine Bool.eq_iff_iff.2 ?_
    simp only [List.any_eq_true, Function.comp_apply]
    refine exists_congr fun s => and_congr_right fun hs => ?_
    obtain ⟨hm, hflag⟩ := (dropAt_strand ha hn hs p).2.2 z hz
    rw [(hends s).1]
    by_cases h : z ∈ s.2.1
    · simp [h, hm.2 h, hflag h]
    · simp [h, mt hm.1 h]
  · rw [hS, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp_apply, (hends s).1, (hends s).2, (dropAt_strand ha hn hs p).1]

/-- The relation CW without the wens. -/
theorem wenStep_moveCW (ha : a.Valid) (hl : a.loops = []) (h : MoveCW a b) :
    WenStep a b ∧ WenStep b a := by
  obtain ⟨k, -, hn, rfl⟩ := h
  refine wenStep_both (fun p => flipAt p (End.cap k)) (fun p => ?_) (fun p i => ?_) (fun p => ?_)
    fun p _ => ?_
  · funext x
    unfold flipAt
    split_ifs <;> simp
  · exact if_neg (tangle_ne_cap i k)
  · obtain ⟨h1, -, -⟩ := dropAt_wen_steps ha hn p
    have hleg : ∀ v l, flipAt p (End.cap k) (End.leg v l) = p (End.leg v l) :=
      fun v l => if_neg (leg_ne_cap v l k)
    exact ⟨fun hp => ⟨fun v l => by rw [hleg, hleg]; exact hp.leg v l, h1.2 hp.edge⟩,
      fun hp => ⟨fun v l => by rw [← hleg, ← hleg v 0]; exact hp.leg v l, h1.1 hp.edge⟩⟩
  · obtain ⟨-, h2, h3⟩ := dropAt_wen_steps ha hn p
    have hlb : (dropAt (End.cap k) a).loops = [] := hl
    suffices e : a.unwen p = (dropAt (End.cap k) a).unwen (flipAt p (End.cap k)) by
      rw [← e]; exact Cong.refl _ _ _
    refine ext_of_loops rfl ?_ rfl h3.symm (loops_unwen hl p) (loops_unwen hlb _) ?_
    · change twistTypes p a.vertices = twistTypes _ a.vertices
      unfold twistTypes
      refine List.map_congr_left fun x _ => ?_
      rw [show flipAt p (End.cap k) (End.leg x.2 0) = p (End.leg x.2 0) from
        if_neg (leg_ne_cap _ _ _)]
    · rw [chords_unwen, chords_unwen]
      exact List.map_congr_left fun x _ => by rw [h2 _ (over_ne_wen _)]

/-- The twisted vertex relation without the wens. -/
theorem wenStep_moveTV (ha : a.Valid) (hl : a.loops = []) (h : MoveTV a b) :
    WenStep a b ∧ WenStep b a := by
  obtain ⟨v, hv, hn0, hn1, hn2, rfl⟩ := h
  have hv' := List.mem_range.1 hv
  have v1 := ha.dropAt_wen hn0
  have v2 := v1.dropAt_wen hn1
  set f := fun p => flipAt (flipAt (flipAt p (End.leg v 0)) (End.leg v 1)) (End.leg v 2) with hf
  have hval : ∀ p x, f p x = (p x != decide (∃ l, x = End.leg v l)) := by
    intro p x
    have h01 : End.leg v 0 ≠ End.leg v 1 := by simp [leg_inj]
    have h02 : End.leg v 0 ≠ End.leg v 2 := by simp [leg_inj]
    have h12 : End.leg v 1 ≠ End.leg v 2 := by simp [leg_inj]
    by_cases hx : ∃ l, x = End.leg v l
    · obtain ⟨l, rfl⟩ := hx
      rw [decide_eq_true (⟨l, rfl⟩ : ∃ l', End.leg v l = End.leg v l')]
      fin_cases l <;> simp [hf, flipAt, h01, h02, h12, h01.symm, h02.symm, h12.symm]
    · rw [decide_eq_false hx, not_exists] at *
      simp [hf, flipAt, hx]
  refine wenStep_both f (fun p => funext fun x => ?_) (fun p i => ?_) (fun p => ?_) fun p _ => ?_
  · rw [hval, hval]
    cases p x <;> cases decide (∃ l, x = End.leg v l) <;> rfl
  · rw [hval, decide_eq_false (fun ⟨l, e⟩ => tangle_ne_leg i v l e), Bool.bne_false]
  · obtain ⟨h1, -, -⟩ := dropAt_wen_steps ha hn0 p
    obtain ⟨h2, -, -⟩ := dropAt_wen_steps v1 hn1 (flipAt p (End.leg v 0))
    obtain ⟨h3, -, -⟩ := dropAt_wen_steps v2 hn2 (flipAt (flipAt p (End.leg v 0)) (End.leg v 1))
    have hleg : ∀ v' l, (f p (End.leg v' l) = f p (End.leg v' 0)) ↔
        p (End.leg v' l) = p (End.leg v' 0) := by
      intro v' l
      have : decide (∃ l', End.leg v' l = End.leg v l') =
          decide (∃ l', End.leg v' 0 = End.leg v l') := decide_eq_decide.2
        ⟨fun ⟨_, e⟩ => ⟨0, by rw [(leg_inj.1 e).1]⟩, fun ⟨_, e⟩ => ⟨l, by rw [(leg_inj.1 e).1]⟩⟩
      rw [hval, hval, this]
      cases p (End.leg v' l) <;> cases p (End.leg v' 0) <;>
        cases decide (∃ l', End.leg v' 0 = End.leg v l') <;> decide
    exact ⟨fun hp => ⟨fun v' l => (hleg v' l).2 (hp.leg v' l), h3.2 (h2.2 (h1.2 hp.edge))⟩,
      fun hp => ⟨fun v' l => (hleg v' l).1 (hp.leg v' l), h1.1 (h2.1 (h3.1 hp.edge))⟩⟩
  · obtain ⟨-, f1, w1⟩ := dropAt_wen_steps ha hn0 p
    obtain ⟨-, f2, w2⟩ := dropAt_wen_steps v1 hn1 (flipAt p (End.leg v 0))
    obtain ⟨-, f3, w3⟩ := dropAt_wen_steps v2 hn2 (flipAt (flipAt p (End.leg v 0)) (End.leg v 1))
    obtain ⟨b, hb⟩ : ∃ b, b = (dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) a))).setVertices (a.vertices.modify v not) := ⟨_, rfl⟩
    rw [← hb]
    suffices e : a.unwen p = b.unwen (f p) by
      rw [← e]; exact Cong.refl _ _ _
    have hlb : b.loops = [] := by rw [hb]; exact hl
    refine ext_of_loops (by rw [hb]; rfl) ?_ (by rw [hb]; rfl)
      (by rw [hb]; exact ((w3.trans w2).trans w1).symm) (loops_unwen hl p) (loops_unwen hlb _) ?_
    all_goals subst hb
    · change twistTypes p a.vertices = twistTypes (f p) (a.vertices.modify v not)
      refine List.ext_getElem (by simp [length_twistTypes]) fun i h1 h2 => ?_
      rw [length_twistTypes] at h1
      rw [getElem_twistTypes _ _ h1, getElem_twistTypes _ _ (by rwa [List.length_modify]),
        List.getElem_modify, hval]
      by_cases hi : v = i
      · subst hi
        rw [if_pos rfl, decide_eq_true (⟨0, rfl⟩ : ∃ l, End.leg v 0 = End.leg v l)]
        cases a.vertices[v] <;> cases p (End.leg v 0) <;> rfl
      · rw [if_neg hi, decide_eq_false (fun ⟨l, e⟩ => hi (leg_inj.1 e).1.symm), Bool.bne_false]
    · rw [chords_unwen, chords_unwen]
      refine List.map_congr_left fun x _ => ?_
      change _ = (x.1 != (dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) a))).markFlag (f p) (Mark.over x.2))
      rw [f3 _ (over_ne_wen _), f2 _ (over_ne_wen _), f1 _ (over_ne_wen _)]

end Diagram

/-- A relation of w-tangled foams keeps the number of closed components. -/
theorem WRel.length_loops {a b : Diagram Bool} (h : WRel a b) :
    b.loops.length = a.loops.length := by
  rcases h with ⟨-, -, h | h | h | h | h | h | h | h⟩ | ⟨-, -, h | h | h | h⟩
  · simpa using h.2.2.2.2.2.length_eq
  · obtain ⟨i, -, j, -, rfl⟩ := h
    exact List.length_map ..
  · obtain ⟨c, -, -, rfl⟩ := h
    exact List.length_map ..
  · obtain ⟨i, -, j, -, -, -, -, rfl⟩ := h
    exact (List.length_map ..).trans (List.length_map ..)
  · obtain ⟨i, -, j, -, k, -, -, -, -, -, -, -, rfl⟩ := h
    exact ((List.length_map ..).trans (List.length_map ..)).trans (List.length_map ..)
  · obtain ⟨up, v, -, c, -, -, rfl⟩ := h
    exact List.length_map ..
  · obtain ⟨i, -, j, -, -, rfl⟩ := h
    exact List.length_map ..
  · obtain ⟨c, -, k, -, -, rfl⟩ := h
    exact (List.length_map ..).trans (List.length_map ..)
  · obtain ⟨c, -, rfl | ⟨-, rfl⟩⟩ := h <;> exact List.length_map ..
  · rw [show b = a.mapWords dropWens from h]
    exact List.length_map ..
  · obtain ⟨k, -, -, rfl⟩ := h
    rfl
  · obtain ⟨v, -, -, -, -, rfl⟩ := h
    rfl

/-- **One step of Proposition 4.22** (Bar-Natan and Dancso): of two diagrams without closed
components that differ by a relation of w-tangled foams, each potential of one gives one of the
other, and the diagrams without wens are congruent as orientable w-tangled foams. -/
theorem WRel.wenStep {a b : Diagram Bool} (h : WRel a b) (hl : a.loops = []) :
    WenStep a b ∧ WenStep b a := by
  rcases h with ⟨ha, hb, h | h | h | h | h | h | h | h⟩ | ⟨ha, hb, h | h | h | h⟩
  · exact wenStep_same ha hl hb h
  · exact wenStep_renumber ha hl hb h
  · exact wenStep_moveR1s ha hl hb h
  · exact wenStep_moveR2 ha hl hb h
  · exact wenStep_moveR3 ha hl hb h
  · exact wenStep_moveR4 ha hl hb h
  · exact wenStep_moveOC ha hl hb h
  · exact wenStep_moveCP ha hl hb h
  · exact wenStep_moveFR ha hl h
  · exact wenStep_moveW2 ha hl h
  · exact wenStep_moveCW ha hl h
  · exact wenStep_moveTV ha hl h

end WFoamB
