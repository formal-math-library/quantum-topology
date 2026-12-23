/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Isotopy.Neighbours
import Canon.Lemmas.WFoam.SKTG.Sliced.ChangesMoves
import Canon.Lemmas.WFoam.SKTG.Sliced.Erases

/-!
# The moves of sliced diagrams are moves of Gauss diagrams

The effect of a move of sliced diagrams on the Gauss diagram, once the marks at the minima are
erased, is a sequence of Reidemeister moves.

## Main results

* `WFoamB.SKTG.Sliced.Marked.leads_cup`, `WFoamB.SKTG.Sliced.Marked.leads_curl`,
  `WFoamB.SKTG.Sliced.Marked.leads_pair`, `WFoamB.SKTG.Sliced.Marked.leads_triangle`,
  `WFoamB.SKTG.Sliced.Marked.leads_slide`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot top : ℕ → List (TangleEnd I)} {n : ℕ} {vs : List Bool} {c : List I}
  {s t : List (TangleEnd I)} {σ : ℕ → Bool} {W B C M M' : List (SimpleTangle I ℕ × ℕ)}
  {D D' : Diagram Bool} {p q u : List (TangleEnd I)}

/-- Marks that a piece joins are neighbours. -/
theorem joins_of_piece {x y : Mark} {a : Bool}
    (h : piece (.inl (x, a), a) (.inl (y, !a)) ∈ SKTG.links D) : Joins a x y D := by
  cases a
  exacts [meets_of_mem_links h, meets_of_mem_links h]

/-- A mark that a piece joins to an end is next to it. -/
theorem nextTo_of_piece {x : Mark} {a : Bool} {ε : End}
    (h : piece (.inl (x, a), a) (.inr ε) ∈ SKTG.links D) : NextTo x ε D := by
  cases a
  exacts [nextTo_of_mem_links h, nextTo_of_mem_links' h]

/-- The pieces at some simple tangles. -/
theorem Marked.pieces_subset (h : Marked n vs c s σ (B ++ (whisk p q M ++ C)) D)
    (hL : (row (start s) B).map Prod.snd = (p ++ (u ++ q)).map Prod.snd) :
    ∃ X Q : List Foot, X.map Prod.snd = u.map Prod.snd ∧ pieces (X ++ Q) M ⊆ SKTG.links D := by
  obtain ⟨P, R, hR, hP, hXQ⟩ := List.map_eq_append_iff.1 (hL.trans List.map_append)
  obtain ⟨X, Q, rfl, hX, hQ⟩ := List.map_eq_append_iff.1 (hXQ.trans List.map_append)
  have hP' := length_eq_of_map hP
  refine ⟨X, Q, hX, fun l hl => h.links.symm.subset (List.mem_append_left _ ?_)⟩
  rw [pieces_append, pieces_append, hR, (row_whisk hP' _ q M).2]
  exact List.mem_append_right _ (List.mem_append_left _ hl)

/-- The signs of the crossings among some simple tangles. -/
theorem Marked.sign_of_mem (h : Marked n vs c s σ (B ++ (whisk p q M ++ C)) D) :
    ∀ a ∈ signs M, σ a.1 = a.2 := fun a ha => h.sign a (by
  rw [signs_append, signs_append, signs_whisk]
  exact List.mem_append_right _ (List.mem_append_left _ ha))

/-- The two marks at a crossing. -/
theorem eq_pieceMark (o : Bool) {x : Mark} {i : ℕ} (h : x.chord = some i) :
    x = pieceMark o i ∨ x = pieceMark (!o) i := by
  rcases x with (j | j) | ⟨⟩ <;> cases h <;> cases o
  exacts [.inr rfl, .inl rfl, .inl rfl, .inr rfl]

/-- Erasing minima before or after the marks at some crossings are exchanged. -/
theorem without_mapMarks {ρ : Mark → Mark} {cs J : List ℕ}
    (h₁ : ∀ x : Mark, (∀ j ∈ J, x.chord ≠ some j) → ρ x = x)
    (h₂ : ∀ x : Mark, ∀ j ∈ J, x.chord = some j → ∃ j ∈ J, (ρ x).chord = some j)
    (hJ : ∀ j ∈ J, j ∉ cs) : without cs (D.mapMarks ρ) = (without cs D).mapMarks ρ := by
  rw [mapMarks_eq_reword, mapMarks_eq_reword, without, without, reword_reword, reword_reword]
  refine reword_congr (fun w _ => ?_) D.chords
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => decide_eq_decide.2 ?_
  by_cases hx : ∃ j ∈ J, x.chord = some j
  · obtain ⟨j, hj, e⟩ := hx
    obtain ⟨k, hk, e'⟩ := h₂ x j hj e
    rw [e, e']
    exact iff_of_true (fun c hc e => hJ k hk (Option.some.inj e ▸ hc))
      fun c hc e => hJ j hj (Option.some.inj e ▸ hc)
  · rw [h₁ x fun j hj e => hx ⟨j, hj, e⟩]

/-- An erased mark may be exchanged with its neighbour. -/
theorem leads_without_swap {a b : Mark} {r : Bool} {cs : List ℕ} {j : ℕ} (hn : D.marks.Nodup)
    (h : Joins r a b D) (hab : a ≠ b) (hj : j ∈ cs) (ha : a.chord = some j) :
    Leads σ (without cs D) (without cs (D.mapMarks (swapFun a b))) := by
  obtain ⟨D₁, h1, h2⟩ := exists_before (L := [(r, a, b)]) (by simpa using h) (by simpa using hab)
  have h2 : Adjacent a b D₁ := by
    have := h2 _ List.mem_cons_self
    cases r
    exacts [.inr this, .inl this]
  have hn₁ : D₁.marks.Nodup := (marks_perm_of_relisted h1).nodup_iff.2 hn
  have h3 : without cs (D₁.mapMarks (swapFun a b)) = without cs D₁ := by
    rw [mapMarks_eq_reword, without, without, reword_reword]
    refine reword_congr (fun w hw => ?_) D₁.chords
    obtain ⟨w₀, hw₀, u, v, hu⟩ :
        ∃ w ∈ D₁.words, ∃ u v, w = u ++ [a, b] ++ v ∨ w = u ++ [b, a] ++ v := by
      rcases h2 with ⟨w, hw, u, v, e⟩ | ⟨w, hw, u, v, e⟩
      exacts [⟨w, hw, u, v, .inl e.symm⟩, ⟨w, hw, u, v, .inr e.symm⟩]
    have h4 : ∀ {w : List Mark}, a ∉ w → b ∉ w → w.map (swapFun a b) = w := fun ha hb =>
      map_eq_self fun x hx => (if_neg fun e => ha (by rwa [← e])).trans
        (if_neg fun e => hb (by rwa [← e]))
    have hn₂ := List.nodup_flatten.1 hn₁
    by_cases hww : w = w₀
    · subst hww
      have ha' : ¬ ∀ c ∈ cs, a.chord ≠ some c := fun h => h j hj ha
      have e₁ : swapFun a b a = b := if_pos rfl
      have e₂ : swapFun a b b = a := (if_neg hab.symm).trans (if_pos rfl)
      have hnw := hn₂.1 w hw
      rcases hu with rfl | rfl <;> simp [List.nodup_append] at hnw <;>
        rw [List.map_append, List.map_append, h4 (w := u) (fun h => by simpa using hnw.2.2 _ h)
            fun h => by simpa using hnw.2.2 _ h,
          h4 (w := v) (by simp_all) (by simp_all)] <;>
        simp [e₁, e₂, List.filter_cons, ha']
    · have : Std.Symm (List.Disjoint (α := Mark)) := ⟨fun _ _ h => h.symm⟩
      have hd := hn₂.2.forall hw hw₀ hww
      rw [h4 (fun h => hd h (by rcases hu with rfl | rfl <;> simp))
        fun h => hd h (by rcases hu with rfl | rfl <;> simp)]
  refine (leads_of_relisted (relisted_without h1 cs)).trans (h3 ▸ ?_)
  exact leads_of_relisted (ChordRel.relisted_symm (relisted_without (relisted_mapMarks h1 _) cs))

/-- The third Reidemeister move. -/
theorem Marked.leads_triangle {x y z : TangleEnd I} {o : Bool} {i j k : ℕ}
    (h : Marked n vs c s σ (B ++ (whisk p q [(([], .inr (.inr (.inr (x, y, o))), [z]), i),
      (([y], .inr (.inr (.inr (x, z, o))), []), j),
      (([], .inr (.inr (.inr (y, z, o))), [x]), k)] ++ C)) D)
    (hL : (row (start s) B).map Prod.snd = (p ++ ([x, y, z] ++ q)).map Prod.snd) {cs : List ℕ}
    (hcs : i ∉ cs ∧ j ∉ cs ∧ k ∉ cs) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Leads σ (without cs D) (without cs (D.mapMarks (triangleMap o (!o) i j k))) := by
  obtain ⟨X, Q, hX, hl⟩ := h.pieces_subset hL
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 (length_eq_of_map hX)
  simp at hX
  simp [pieces, next, feet, ending, hX] at hl
  obtain ⟨-, -, h1, -, h2, h3⟩ := hl
  have h4 : ∀ {o i}, i ∉ cs → ∀ k ∈ cs, (pieceMark o i).chord ≠ some k := fun hi k hk e =>
    hi (Option.some.inj ((chord_pieceMark _ _).symm.trans e) ▸ hk)
  have h1 := (joins_of_piece h1).without (h4 hcs.1) (h4 hcs.2.1)
  have h2 := (joins_of_piece h2).without (h4 hcs.1) (h4 hcs.2.2)
  have h3 := (joins_of_piece h3).without (h4 hcs.2.1) (h4 hcs.2.2)
  have h5 := h.sign_of_mem
  have s1 : σ i = (o == (x.2 == y.2)) := h5 (i, _) (by simp [signs])
  have s2 : σ j = (o == (x.2 == z.2)) := h5 (j, _) (by simp [signs])
  have s3 : σ k = (o == (y.2 == z.2)) := h5 (k, _) (by simp [signs])
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := triangleMap_apply o (!o) hij hik hjk
  simp only [legMark_eq, Bool.not_not] at t1 t2 t3 t4
  rw [without_mapMarks (J := [i, j, k]) (fun x hx => t7 x (hx i (by simp)) (hx j (by simp))
    (hx k (by simp))) ?_ (by simpa using hcs)]
  · refine SKTG.leads_triangle (j := !y.2) hij hik hjk ((legMark_eq o j).symm ▸ h3.symm) ?_ h1 ?_ ?_
    · rw [Bool.not_not, legMark_eq]
      exact h2.symm
    · rw [s1, s2]
      cases o <;> cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl
    · rw [s2, s3]
      cases o <;> cases x.2 <;> cases y.2 <;> cases z.2 <;> rfl
  · intro x r hr hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rcases eq_pieceMark o hx with rfl | rfl <;>
      simp [t1, t2, t3, t4, t5, t6, chord_pieceMark]

/-- A crossing is pushed past a minimum. -/
theorem Marked.leads_cup {z x : TangleEnd I} {o : Bool} {i j : ℕ}
    (h : Marked n vs c s σ (B ++ (whisk p q [(([z], .inr (.inr (.inl x)), []), j),
      (([], .inr (.inr (.inr (z, x, o))), [x.flip]), i)] ++ C)) D)
    (hL : (row (start s) B).map Prod.snd = (p ++ ([z] ++ q)).map Prod.snd) (hn : D.marks.Nodup)
    {cs : List ℕ} (hj : j ∈ cs) (hij : i ≠ j) :
    Leads σ (without cs D) (without cs (D.mapMarks (swapFun (.over j) (pieceMark (!o) i)))) := by
  obtain ⟨X, Q, hX, hl⟩ := h.pieces_subset hL
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (length_eq_of_map hX)
  simp [pieces, next, feet, ending] at hl
  exact leads_without_swap hn (joins_of_piece hl.2)
    (fun e => hij (pieceMark_eq_iff (o := true).1 e).2.symm) hj rfl

/-- A curl is moved to the other side of its strand. -/
theorem Marked.leads_curl {a : TangleEnd I} {o : Bool} {i j k : ℕ}
    (h : Marked n vs c s σ (B ++ (whisk p q [(([a], .inr (.inr (.inl a)), []), j),
      (([], .inr (.inr (.inr (a, a, o))), [a.flip]), i),
      (([a], .inr (.inl a.flip), []), k)] ++ C)) D)
    (hL : (row (start s) B).map Prod.snd = (p ++ ([a] ++ q)).map Prod.snd)
    (hn : (places (SKTG.links D)).Nodup) {cs : List ℕ} (hj : j ∈ cs) (hi : i ∉ cs) :
    Leads σ (without cs D) (without cs (D.mapMarks (swapFun (.over i) (.under i)))) := by
  obtain ⟨X, Q, hX, hl⟩ := h.pieces_subset hL
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (length_eq_of_map hX)
  simp at hX
  simp [pieces, next, feet, ending, hX] at hl
  have h1 : Joins a.2 (pieceMark o i) (.over j) D := by
    have := (joins_of_piece (a := !a.2) (by rw [Bool.not_not]; exact hl.2.2)).symm
    rwa [Bool.not_not] at this
  have h4 : ∀ o, ∀ k ∈ cs, (pieceMark o i).chord ≠ some k := fun o k hk e =>
    hi (Option.some.inj ((chord_pieceMark _ _).symm.trans e) ▸ hk)
  have h2 := h1.trans (joins_of_piece hl.2.1) hn hj rfl (h4 _) (h4 _)
  obtain ⟨t, h3⟩ : ∃ t, Joins t (.over i) (.under i) (without cs D) := by
    cases o
    exacts [⟨_, h2.symm⟩, ⟨_, h2⟩]
  rw [without_mapMarks (J := [i])]
  · exact leads_moveR1s h3
  · exact fun x hx => swapFun_of_chord (o := true) (o' := false) (hx i (by simp)) (hx i (by simp))
  · intro x r hr hx
    obtain rfl := List.mem_singleton.1 hr
    refine ⟨r, hr, ?_⟩
    unfold swapFun
    split_ifs
    exacts [rfl, rfl, hx]
  · simpa using hi

/-- The marks at some crossings are erased. -/
theorem erase_eq_without {xs : List Mark} {cs : List ℕ}
    (h : ∀ x ∈ D.marks, x ∈ xs ↔ ∃ i ∈ cs, x.chord = some i) : erase xs D = without cs D := by
  refine (mapWords_eq_reword _ D).trans (reword_congr (fun w hw => ?_) D.chords)
  refine List.filter_congr fun x hx => decide_eq_decide.2 ?_
  rw [h x (mem_marks_of_mem_words hw hx)]
  push Not
  rfl

theorem without_congr {cs cs' : List ℕ} (h : ∀ k, k ∈ cs ↔ k ∈ cs') (D : Diagram Bool) :
    without cs D = without cs' D := by
  refine reword_congr (fun w _ => ?_) D.chords
  simp only [h]

/-- The second Reidemeister move. -/
theorem Marked.leads_pair {x y : TangleEnd I} {o : Bool} {i j : ℕ}
    (h : Marked n vs c s σ (B ++ (whisk p q [(([], .inr (.inr (.inr (x, y, o))), []), i),
      (([], .inr (.inr (.inr (y, x, !o))), []), j)] ++ C)) D)
    (hL : (row (start s) B).map Prod.snd = (p ++ ([x, y] ++ q)).map Prod.snd)
    {cs : List ℕ} (hi : i ∉ cs) (hj : j ∉ cs) :
    Leads σ (without cs D) (without cs (Sliced.erase
      [pieceMark o i, pieceMark (!o) i, pieceMark (!o) j, pieceMark (!(!o)) j] D)) := by
  obtain ⟨X, Q, hX, hl⟩ := h.pieces_subset hL
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (length_eq_of_map hX)
  simp at hX
  simp [pieces, next, feet, ending, hX] at hl
  have h5 := h.sign_of_mem
  have s1 : σ i = (o == (x.2 == y.2)) := h5 (i, _) (by simp [signs])
  have s2 : σ j = ((!o) == (y.2 == x.2)) := h5 (j, _) (by simp [signs])
  have h4 : ∀ {i}, i ∉ cs → ∀ o, ∀ k ∈ cs, (pieceMark o i).chord ≠ some k := fun hi o k hk e =>
    hi (Option.some.inj ((chord_pieceMark _ _).symm.trans e) ▸ hk)
  have h1 := (joins_of_piece hl.2.2.2).without (h4 hi _) (h4 hj _)
  have h2 := (joins_of_piece hl.2.2.1).without (h4 hi _) (h4 hj _)
  rw [← legMark_eq, ← legMark_eq] at h2
  refine Eq.mp (congrArg _ ?_) (SKTG.leads_without h1 h2 ?_)
  · rw [erase_eq_without (cs := [i, j]), without_without, without_without]
    · exact without_congr (fun k => List.perm_append_comm.mem_iff) D
    · refine fun x _ => ⟨fun hx => ?_, fun ⟨r, hr, hx⟩ => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [chord_pieceMark]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rcases eq_pieceMark o hx with rfl | rfl <;> simp
  · rw [s1, s2]
    cases o <;> cases x.2 <;> cases y.2 <;> decide

/-- Which way a strand runs at an end. -/
theorem isSome_strandFrom_of_piece {x : Mark} {a : Bool} {ε : End} (hn : IsOpen D)
    (h : piece (.inl (x, a), a) (.inr ε) ∈ SKTG.links D) : (D.strandFrom ε).isSome = !a := by
  cases a
  exacts [(hn.leaves_link h).1, (hn.leaves_link h).2]

/-- A diagram whose pieces join every place once is open. -/
theorem isOpen_of_places (h : (places (SKTG.links D)).Nodup) : IsOpen D :=
  ⟨nodup_marks_of_places h, (List.nodup_append.1 ((links_places_perm D).nodup_iff.1 h)).1.of_map _⟩

theorem isOpen_without (h : IsOpen D) (cs : List ℕ) : IsOpen (without cs D) :=
  ⟨marks_without cs D ▸ h.marks.filter _, (strandEnds_reword ..).symm ▸ h.ends⟩

/-- A strand is moved across a vertex. -/
theorem Marked.leads_slide {z x₀ x₁ x₂ : TangleEnd I} {o : Bool} {v i j k l : ℕ}
    (h : Marked n vs c s σ (B ++ (whisk p q [(([], .inr (.inr (.inr (z, x₀, o))), [x₁, x₂]), i),
      (([x₀], .inr (.inr (.inr (z, x₁, o))), [x₂]), j),
      (([x₀, x₁], .inr (.inr (.inr (z, x₂, o))), []), k), (([], .inl v, [z]), l)] ++ C)) D)
    (hL : (row (start s) B).map Prod.snd = (p ++ ([z, x₀, x₁, x₂] ++ q)).map Prod.snd)
    (hn : (places (SKTG.links D)).Nodup) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {cs : List ℕ} (hi : i ∉ cs) (hj : j ∉ cs) (hk : k ∉ cs) (hv : v < vs.length) :
    Leads σ (without cs D) (without cs (Sliced.erase [pieceMark o i, pieceMark (!o) i,
      pieceMark o j, pieceMark (!o) j, pieceMark o k, pieceMark (!o) k] D)) := by
  obtain ⟨X, Q, hX, hl⟩ := h.pieces_subset hL
  obtain ⟨a, X, rfl, -, hX'⟩ := List.map_eq_cons_iff.1 hX
  obtain ⟨b₀, b₁, b₂, rfl⟩ := List.length_eq_three.1 (length_eq_of_map (s := [x₀, x₁, x₂]) hX')
  simp at hX
  simp [pieces, next, feet, ending, hX] at hl
  have h5 := h.sign_of_mem
  have s1 : σ i = (o == (z.2 == x₀.2)) := h5 (i, _) (by simp [signs])
  have s2 : σ j = (o == (z.2 == x₁.2)) := h5 (j, _) (by simp [signs])
  have s3 : σ k = (o == (z.2 == x₂.2)) := h5 (k, _) (by simp [signs])
  have h4 : ∀ {i}, i ∉ cs → ∀ o, ∀ k ∈ cs, (pieceMark o i).chord ≠ some k := fun hi o k hk e =>
    hi (Option.some.inj ((chord_pieceMark _ _).symm.trans e) ▸ hk)
  have hO := isOpen_of_places hn
  have hst : ∀ ε, ((without cs D).strandFrom ε).isSome = (D.strandFrom ε).isSome := fun ε => by
    show ((D.strands.map _).find? _).isSome = _
    rw [List.find?_map, Option.isSome_map]
    rfl
  obtain ⟨-, -, g1, -, g2, -, g3, g4, g5⟩ := hl
  have key := leads_vertex (s := σ) (up := o) (v := v) (i := i) (j := j) (k := k) (t := z.2)
    (isOpen_without hO cs) (by rwa [← h.vertices] at hv) hij hik hjk
    (legMark_eq o i ▸ NextTo.without (nextTo_of_piece g3) (h4 hi _))
    (legMark_eq o j ▸ NextTo.without (nextTo_of_piece g4) (h4 hj _))
    (legMark_eq o k ▸ NextTo.without (nextTo_of_piece g5) (h4 hk _))
    ((joins_of_piece g1).without (h4 hi _) (h4 hj _))
    ((joins_of_piece g2).without (h4 hj _) (h4 hk _)) (fun _ => rfl) ?_ ?_ ?_
  · refine Eq.mp (congrArg _ ?_) key
    rw [erase_eq_without (cs := [i, j, k]), without_without, without_without]
    · exact without_congr (fun k => List.perm_append_comm.mem_iff) D
    · refine fun x _ => ⟨fun hx => ?_, fun ⟨r, hr, hx⟩ => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [chord_pieceMark]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> rcases eq_pieceMark o hx with rfl | rfl <;> simp
  · rw [hst, isSome_strandFrom_of_piece hO g3, s1]
    cases o <;> cases z.2 <;> cases x₀.2 <;> rfl
  · rw [hst, isSome_strandFrom_of_piece hO g4, s2]
    cases o <;> cases z.2 <;> cases x₁.2 <;> rfl
  · rw [hst, isSome_strandFrom_of_piece hO g5, s3]
    cases o <;> cases z.2 <;> cases x₂.2 <;> rfl

end WFoamB.SKTG.Sliced
