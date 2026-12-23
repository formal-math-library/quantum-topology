/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Isotopy.Lay
import Canon.Lemmas.WFoam.SKTG.Isotopy.Local
import Canon.Lemmas.WFoam.SKTG.Sliced.EraseMark

/-!
# Neighbouring marks

The pieces of a diagram tell which marks are neighbours and which mark is next to an end. Marks stay
neighbours when others are erased, replaced by words, or put next to the ends. A piece that crosses
the three legs of a vertex next to it, all over or all under, is moved off them.

## Main results

* `WFoamB.SKTG.meets_of_mem_links`, `WFoamB.SKTG.Meets.mem_links`: neighbours are joined by a piece.
* `WFoamB.SKTG.Joins.trans`: the neighbours of an erased mark become neighbours.
* `WFoamB.SKTG.leads_vertex`: a piece is moved off the legs of a vertex.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {d : Diagram Bool} {x y : Mark} {t : Bool}

/-- A piece between two marks, in a word from `a` to `b`. -/
theorem infix_of_mem_wordLinks {a b : Port} {w : List Mark}
    (h : (.inl (x, true), .inl (y, false)) ∈ wordLinks a w b) :
    [x, y] <:+: w ∨ (a = .inl (x, true) ∧ w.head? = some y) ∨
      (b = .inl (y, false) ∧ w.getLast? = some x) ∨
        a = .inl (x, true) ∧ b = .inl (y, false) ∧ w = [] := by
  induction w generalizing a with
  | nil =>
    cases List.mem_singleton.1 h
    exact .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))
  | cons z w ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h
      exact .inr (.inl ⟨rfl, rfl⟩)
    · rcases ih h with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨e, e', rfl⟩
      · exact .inl (h.trans (List.suffix_cons z w).isInfix)
      · cases h
        obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.1 h'
        exact .inl ⟨[], w, rfl⟩
      · refine .inr (.inr (.inl ⟨h, ?_⟩))
        obtain ⟨w, rfl⟩ := List.getLast?_eq_some_iff.1 h'
        exact List.getLast?_concat (l := z :: w)
      · cases e
        exact .inr (.inr (.inl ⟨e', rfl⟩))

/-- Marks that a piece joins are neighbours. -/
theorem meets_of_mem_links (h : (.inl (x, true), .inl (y, false)) ∈ links d) : Meets x y d := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
    refine .inl ⟨s.2.1, List.mem_append_left _ (List.mem_map_of_mem hs), ?_⟩
    rcases infix_of_mem_wordLinks h with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [h, absurd h Sum.inr_ne_inl, absurd h Sum.inr_ne_inl, absurd h Sum.inr_ne_inl]
  · obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
    rcases w with - | ⟨z, w⟩
    · cases h
    rcases infix_of_mem_wordLinks h with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨e, e', rfl⟩
    · exact .inl ⟨_, List.mem_append_right _ hw, h.trans (List.suffix_cons z w).isInfix⟩
    · cases h
      obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.1 h'
      exact .inl ⟨_, List.mem_append_right _ hw, [], w, rfl⟩
    · cases h
      obtain ⟨w, rfl⟩ := List.getLast?_eq_some_iff.1 h'
      exact .inr ⟨_, hw, List.getLast?_concat (l := y :: w), rfl⟩
    · cases e
      cases e'
      exact .inr ⟨_, hw, rfl, rfl⟩

/-- The mark that a piece joins to an end where it starts. -/
theorem head?_of_mem_wordLinks {ε : End} {a b : Port} {w : List Mark}
    (h : (.inr ε, .inl (x, false)) ∈ wordLinks a w b) (hb : b ≠ .inl (x, false)) :
    a = .inr ε ∧ w.head? = some x := by
  induction w generalizing a with
  | nil =>
    cases List.mem_singleton.1 h
    exact absurd rfl hb
  | cons z w ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h
      exact ⟨rfl, rfl⟩
    · exact absurd (ih h).1 Sum.inl_ne_inr

/-- The mark that a piece joins to an end where it stops. -/
theorem getLast?_of_mem_wordLinks {ε : End} {a b : Port} {w : List Mark}
    (h : (.inl (x, true), .inr ε) ∈ wordLinks a w b) :
    b = .inr ε ∧ (w.getLast? = some x ∨ a = .inl (x, true) ∧ w = []) := by
  induction w generalizing a with
  | nil =>
    cases List.mem_singleton.1 h
    exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | cons z w ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h
    · obtain ⟨h1, h2 | ⟨h2, rfl⟩⟩ := ih h
      · obtain ⟨w, rfl⟩ := List.getLast?_eq_some_iff.1 h2
        exact ⟨h1, .inl (List.getLast?_concat (l := z :: w))⟩
      · cases h2
        exact ⟨h1, .inl rfl⟩

/-- A piece that starts at an end. -/
theorem nextTo_of_mem_links {ε : End} (h : (.inr ε, .inl (x, false)) ∈ links d) : NextTo x ε d := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
    obtain ⟨h1, h2⟩ := head?_of_mem_wordLinks h Sum.inr_ne_inl
    exact ⟨s, hs, .inl ⟨Sum.inr.inj h1, h2⟩⟩
  · obtain ⟨w, -, h⟩ := List.mem_flatMap.1 h
    rcases w with - | ⟨z, w⟩
    · cases h
    · rcases fst_of_mem_wordLinks h with h | ⟨_, _, _, -, h⟩ <;> cases h

/-- A piece that stops at an end. -/
theorem nextTo_of_mem_links' {ε : End} (h : (.inl (x, true), .inr ε) ∈ links d) : NextTo x ε d := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
    obtain ⟨h1, h2 | ⟨h2, -⟩⟩ := getLast?_of_mem_wordLinks h
    · exact ⟨s, hs, .inr ⟨Sum.inr.inj h1, h2⟩⟩
    · cases h2
  · obtain ⟨w, -, h⟩ := List.mem_flatMap.1 h
    rcases w with - | ⟨z, w⟩
    · cases h
    · exact absurd (getLast?_of_mem_wordLinks h).1 Sum.inl_ne_inr

variable {x' y' : Mark} {φ : Mark → List Mark} {ε ε' : End} {cs : List ℕ}

/-- Neighbours after every mark is replaced by a word. -/
theorem Meets.bindMarks (h : Meets x y d) (hx : (φ x).getLast? = some x')
    (hy : (φ y).head? = some y') : Meets x' y' (d.bindMarks φ) := by
  obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.1 hx
  obtain ⟨b, hb⟩ := List.head?_eq_some_iff.1 hy
  rcases h with ⟨w, hw, u, v, rfl⟩ | ⟨w, hw, h1, h2⟩
  · refine .inl ⟨(u ++ [x, y] ++ v).flatMap φ, ?_, u.flatMap φ ++ a, b ++ v.flatMap φ, ?_⟩
    · rw [bindMarks_eq_reword, words_reword]
      exact List.mem_map_of_mem hw
    · simp [ha, hb]
  · obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 h1
    refine .inr ⟨_, List.mem_map_of_mem hw, by simp [ha], ?_⟩
    rcases u with - | ⟨z, u⟩
    · cases h2
      simp [hb]
    · cases h2
      simp [hb]

/-- Neighbours after a mark is put next to an end. -/
theorem Meets.insertAt {z : Mark} (h : Meets x y d) : Meets x y (insertAt ε z d) := by
  refine h.imp_left fun ⟨w, hw, h⟩ => ?_
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
    refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hs)), ?_⟩
    split_ifs
    exacts [h.trans (List.suffix_cons _ _).isInfix, h.trans (List.prefix_append _ _).isInfix, h]
  · exact ⟨w, List.mem_append_right _ hw, h⟩

/-- The mark next to an end after every mark is replaced by a word. -/
theorem NextTo.bindMarks (h : NextTo x ε d) (hx : φ x = [x']) : NextTo x' ε (d.bindMarks φ) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨_, List.mem_map_of_mem hs, h.imp (fun ⟨h1, h2⟩ => ⟨h1, ?_⟩) fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
  · obtain ⟨w, h2⟩ := List.head?_eq_some_iff.1 h2
    simp [h2, hx]
  · obtain ⟨w, h2⟩ := List.getLast?_eq_some_iff.1 h2
    simp [h2, hx]

/-- A mark put next to an end is a neighbour of the mark that was next to it. -/
theorem NextTo.exists_joins (h : NextTo x ε d) (hd : d.strandEnds.Nodup) (y : Mark) :
    ∃ t, Joins t y x (Diagram.insertAt ε y d) := by
  obtain ⟨s, hs, h⟩ := h
  have hne : s.1 ≠ s.2.2 := by simpa using (List.nodup_flatMap.1 hd).1 s hs
  have hm := List.mem_append_left (d.insertAt ε y).loops (List.mem_map_of_mem (f := fun s => s.2.1)
    (List.mem_map_of_mem (f := fun s => if s.1 = ε then (s.1, y :: s.2.1, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1 ++ [y], s.2.2) else s) hs))
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨w, h2⟩ := List.head?_eq_some_iff.1 h2
    rw [if_pos h1, h2] at hm
    exact ⟨true, .inl ⟨_, hm, [], w, rfl⟩⟩
  · obtain ⟨w, h2⟩ := List.getLast?_eq_some_iff.1 h2
    rw [if_neg fun e => hne (e.trans h1.symm), if_pos h1, h2] at hm
    exact ⟨false, .inl ⟨_, hm, w, [], by simp⟩⟩

/-- Marks stay neighbours when others are erased. -/
theorem Joins.without (h : Joins t x y d) (hx : ∀ c ∈ cs, x.chord ≠ some c)
    (hy : ∀ c ∈ cs, y.chord ≠ some c) : Joins t x y (without cs d) := by
  rw [without_eq_bindMarks]
  cases t
  exacts [Meets.bindMarks h (by simp [if_pos hy]) (by simp [if_pos hx]),
    Meets.bindMarks h (by simp [if_pos hx]) (by simp [if_pos hy])]

/-- A mark stays next to an end when others are erased. -/
theorem NextTo.without (h : NextTo x ε d) (hx : ∀ c ∈ cs, x.chord ≠ some c) :
    NextTo x ε (without cs d) := by
  rw [without_eq_bindMarks]
  exact NextTo.bindMarks h (if_pos hx)

/-- Erasing crossings before or after every mark is replaced by a word. -/
theorem without_bindMarks {cs' : List ℕ} (h : ∀ z ∈ d.marks,
    (φ z).filter (fun x => decide (∀ c ∈ cs, x.chord ≠ some c)) =
      if ∀ c ∈ cs', z.chord ≠ some c then [z] else []) :
    SKTG.without cs (d.bindMarks φ) = SKTG.without cs' d := by
  rw [without_eq_bindMarks cs', bindMarks_eq_reword, bindMarks_eq_reword, SKTG.without,
    reword_reword]
  refine reword_congr (fun w hw => ?_) d.chords
  rw [List.filter_flatMap]
  exact List.flatMap_congr fun z hz => h z (mem_marks_of_mem_words hw hz)

/-- A mark put next to an end and erased again. -/
theorem without_insertAt {z : Mark} {c : ℕ} (hc : c ∈ cs) (hz : z.chord = some c) :
    SKTG.without cs (insertAt ε z d) = SKTG.without cs d := by
  have h1 : ¬ ∀ c ∈ cs, z.chord ≠ some c := fun h => h c hc hz
  unfold SKTG.without insertAt reword
  simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
    List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp [h1]

/-- Neighbours are joined by a piece. -/
theorem Meets.mem_links (h : Meets x y d) : (.inl (x, true), .inl (y, false)) ∈ links d := by
  refine h.elim mem_links_of_before fun ⟨w, hw, h1, h2⟩ =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, ?_⟩)
  obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.1 h2
  rcases List.eq_nil_or_concat w with rfl | ⟨w, z, rfl⟩
  · cases h1
    exact List.mem_cons_self
  · rw [List.concat_eq_append] at h1 ⊢
    have h1 : some z = some x := (List.getLast?_concat (l := y :: w)).symm.trans h1
    cases h1
    show _ ∈ wordLinks _ (w ++ [x]) _
    rw [wordLinks_append]
    exact List.mem_append_right _ List.mem_cons_self

/-- The neighbours of an erased mark become neighbours. -/
theorem Meets.trans {z : Mark} (h : Meets x z d) (h' : Meets z y d)
    (hn : (places (links d)).Nodup) (hx : x ≠ z) :
    Meets x y (d.mapWords (List.filter (· ≠ z))) := by
  have key : ∀ {p q p' q' : Port}, (p, q) ∈ links d → (p', q') ∈ links d → p = p' ∨ q = q' →
      p = p' ∧ q = q' := fun {p q p' q'} h h' e => by
    have : (p, q) = (p', q') := e.elim (fun e => eq_of_places_nodup hn h h' (.inl rfl) (.inl e))
      fun e => eq_of_places_nodup hn h h' (.inr rfl) (.inr e)
    exact Prod.ext_iff.1 this
  have h1 := h.mem_links
  have hz : z ∈ d.marks := by
    have : (.inl (z, false) : Port) ∈ places (links d) := mem_places.2 ⟨_, h1, .inr rfl⟩
    simpa using (links_places_perm d).subset this
  obtain ⟨p, q, R, h2, h3⟩ := exists_links_erase (nodup_marks_of_places hn) hz fun h0 => hx (by
    have h4 : ((.inl (z, true), .inl (z, false)) : Port × Port) ∈ links d :=
      List.mem_append_right _ (List.mem_flatMap.2 ⟨_, h0, List.mem_cons_self⟩)
    simpa using (key h1 h4 (.inr rfl)).1)
  obtain ⟨rfl, -⟩ := key h1 (h2.symm.subset List.mem_cons_self) (.inr rfl)
  obtain ⟨-, rfl⟩ := key h'.mem_links
    (h2.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)) (.inl rfl)
  exact meets_of_mem_links (h3.symm.subset (by simp))

/-- Crossings are erased one after the other. -/
theorem without_without (cs cs' : List ℕ) (d : Diagram Bool) :
    without cs (without cs' d) = without (cs' ++ cs) d := by
  rw [without_eq_bindMarks cs', without_bindMarks]
  intro z _
  simp only [List.forall_mem_append]
  split_ifs <;> simp_all

/-- Crossings are erased before or after another mark is put next to an end. -/
theorem without_insertAt_of_forall {z : Mark} (hz : ∀ c ∈ cs, z.chord ≠ some c) :
    SKTG.without cs (insertAt ε z d) = insertAt ε z (SKTG.without cs d) := by
  unfold SKTG.without insertAt reword
  simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
    List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  have h1 := fun w => List.filter_cons_of_pos (l := w)
    (p := fun x : Mark => decide (∀ c ∈ cs, x.chord ≠ some c)) (decide_eq_true hz)
  simp only [Function.comp_apply]
  split_ifs <;> simp only [List.filter_append, h1, List.filter_nil]

/-- The neighbours of an erased mark become neighbours. -/
theorem Joins.trans {z : Mark} {c : ℕ} (h : Joins t x z d) (h' : Joins t z y d)
    (hn : (places (links d)).Nodup) (hc : c ∈ cs) (hz : z.chord = some c)
    (hx : ∀ c ∈ cs, x.chord ≠ some c) (hy : ∀ c ∈ cs, y.chord ≠ some c) :
    Joins t x y (SKTG.without cs d) := by
  have h1 : SKTG.without cs (d.mapWords (List.filter (· ≠ z))) = SKTG.without cs d := by
    refine (reword_reword _ _ _ _ d).trans (reword_congr (fun w _ => ?_) d.chords)
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases hxz : x = z
    · subst hxz
      have : ¬ ∀ c ∈ cs, x.chord ≠ some c := fun h => h c hc hz
      simp [this]
    · simp [hxz]
  rw [← h1]
  refine Joins.without ?_ hx hy
  cases t
  exacts [Meets.trans h' h hn fun e => hy c hc (e ▸ hz),
    Meets.trans h h' hn fun e => hx c hc (e ▸ hz)]

/-- Crossings are erased after every mark is replaced by a word. -/
theorem filter_bindMarks (cs : List ℕ) (φ : Mark → List Mark) (d : Diagram Bool) :
    SKTG.without cs (d.bindMarks φ) = d.bindMarks fun z =>
      (φ z).filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c) :=
  (reword_reword _ _ _ _ d).trans (reword_congr (fun _ _ => List.filter_flatMap ..) d.chords)

/-- Crossings whose marks are replaced by nothing may be erased before. -/
theorem bindMarks_without (h : ∀ z ∈ d.marks, (¬ ∀ c ∈ cs, z.chord ≠ some c) → φ z = []) :
    (SKTG.without cs d).bindMarks φ = d.bindMarks φ := by
  rw [without_eq_bindMarks, bindMarks_eq_reword, bindMarks_eq_reword, bindMarks_eq_reword,
    reword_reword]
  refine reword_congr (fun w hw => ?_) d.chords
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun z hz => ?_
  split_ifs with h1
  · simp
  · simp [h z (mem_marks_of_mem_words hw hz) h1]

/-- Moves do not depend on the signs under names that no crossing has. -/
theorem Leads.congr_sign {s s' : ℕ → Bool} {d' : Diagram Bool} (h : Leads s d d')
    (hd : ∀ c ∈ names d, s c = s' c) (hd' : ∀ c ∈ names d', s c = s' c) : Leads s' d d' := by
  intro f e hf he
  obtain ⟨f', e', hf', he', h1⟩ := h f e ⟨hf.valid, hf.relabel_eq, hf.injOn, fun c hc =>
    (hf.sgn_eq c hc).trans (hd c hc).symm⟩ he
  exact ⟨f', e', ⟨hf'.valid, hf'.relabel_eq, hf'.injOn, fun c hc =>
    (hf'.sgn_eq c hc).trans (hd' c hc)⟩, he', h1⟩

/-- **A piece that crosses the three legs of a vertex** next to it, all over or all under, is moved
off them. -/
theorem leads_vertex {up : Bool} {v i j k : ℕ} {s : ℕ → Bool} {away : Leg → Bool} (hd : IsOpen d)
    (hv : v < d.vertices.length) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h₀ : NextTo (legMark up i) (End.leg v 0) d) (h₁ : NextTo (legMark up j) (End.leg v 1) d)
    (h₂ : NextTo (legMark up k) (End.leg v 2) d)
    (h₃ : Joins t (pieceMark up i) (pieceMark up j) d)
    (h₄ : Joins t (pieceMark up j) (pieceMark up k) d)
    (haway : ∀ l, away l = (d.strandFrom (End.leg v l)).isSome) (s₀ : s i = (up == (t != away 0)))
    (s₁ : s j = (up == (t != away 1))) (s₂ : s k = (up == (t != away 2))) :
    Leads s d (without [i, j, k] d) := by
  obtain ⟨c₁, h5⟩ := Infinite.exists_notMem_finset (d.marks.filterMap Mark.chord).toFinset
  obtain ⟨c₂, h6⟩ := Infinite.exists_notMem_finset
    (Insert.insert c₁ (d.marks.filterMap Mark.chord).toFinset)
  have h7 : ∀ z ∈ d.marks, z.chord ≠ some c₁ ∧ z.chord ≠ some c₂ := fun z hz => by
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_filterMap, not_or, not_exists,
      not_and] at h5 h6
    exact ⟨h5 z hz, h6.2 z hz⟩
  have hn : ∀ c ∈ names d, c ≠ c₁ ∧ c ≠ c₂ := fun c hc => by
    rcases hc with hc | hc <;> exact ⟨fun e => (h7 _ hc).1 (congrArg some e),
      fun e => (h7 _ hc).2 (congrArg some e)⟩
  have h₁₂ : c₁ ≠ c₂ := fun e => h6 (e ▸ Finset.mem_insert_self _ _)
  have hm : ∀ {l c}, NextTo (legMark up c) (End.leg v l) d → legMark up c ∈ d.marks := fun h => by
    obtain ⟨s, hs, h⟩ := h
    exact mem_marks_of_mem_words (List.mem_append_left _ (List.mem_map_of_mem hs))
      (h.elim (fun h => List.mem_of_mem_head? h.2) fun h => List.mem_of_getLast? h.2)
  obtain ⟨i1, i2⟩ := hn i (mem_names (hm h₀) (chord_legMark _ _))
  obtain ⟨j1, j2⟩ := hn j (mem_names (hm h₁) (chord_legMark _ _))
  obtain ⟨k1, k2⟩ := hn k (mem_names (hm h₂) (chord_legMark _ _))
  set s' : ℕ → Bool := fun c => if c = c₁ then !s j else if c = c₂ then !s k else s c with hs'
  have e₁ : s' c₁ = !s j := if_pos rfl
  have e₂ : s' c₂ = !s k := (if_neg h₁₂.symm).trans (if_pos rfl)
  have e₃ : ∀ {c}, c ≠ c₁ → c ≠ c₂ → s' c = s c := fun h h' => (if_neg h).trans (if_neg h')
  have key := leads_slide (s := s') (l := 0) (q := !t) (c₁ := c₁) (c₂ := c₂) (away := away) hv h₀
    (fun h => (hn _ h).1 rfl) (fun h => (hn _ h).2 rfl) h₁₂ haway ?_ ?_ ?_
  · have f₁ := slidMark_legMark (up := up) (c₁ := c₁) (c₂ := c₂) (q := !t) hij.symm
    have f₂ := slidMark_legMark (up := up) (c₁ := c₁) (c₂ := c₂) (q := !t) hik.symm
    have f₃ := slidMark_pieceMark (up := up) (c₁ := c₁) (c₂ := c₂) (q := !t) hij.symm
    have f₄ := slidMark_pieceMark (up := up) (c₁ := c₁) (c₂ := c₂) (q := !t) hik.symm
    have f₅ : slidMark up i c₁ c₂ (!t) (pieceMark up i) = pair up (!t) c₁ c₂ :=
      (if_neg (legMark_ne_pieceMark _ _ _).symm).trans (if_pos rfl)
    have hE : ∀ φ, (d.bindMarks φ).strandEnds.Nodup := fun φ => by
      rw [bindMarks_eq_reword, strandEnds_reword]
      exact hd.ends
    have g₁ : Joins t (pieceMark up c₁) (pieceMark up j) (slid up v 0 i c₁ c₂ (!t) d) := by
      cases t
      exacts [((Meets.bindMarks h₃ (congrArg List.getLast? f₃)
          (congrArg List.head? f₅)).insertAt).insertAt,
        ((Meets.bindMarks h₃ (congrArg List.getLast? f₅)
          (congrArg List.head? f₃)).insertAt).insertAt]
    obtain ⟨r, g₂⟩ := NextTo.exists_joins (NextTo.bindMarks h₁ f₁) (hE _) (legMark up c₁)
    have g₂ : Joins r (legMark up c₁) (legMark up j) (slid up v 0 i c₁ c₂ (!t) d) := by
      cases r
      exacts [Meets.insertAt g₂, Meets.insertAt g₂]
    have key₁ := leads_without (s := s') g₁ g₂ (by rw [e₁, e₃ j1 j2]; cases s j <;> decide)
    rw [slid, without_insertAt_of_forall (by simp [chord_legMark, h₁₂.symm, j2.symm]),
      without_insertAt (c := c₁) (by simp) (chord_legMark _ _), filter_bindMarks] at key₁
    set φ : Mark → List Mark := fun z => (slidMark up i c₁ c₂ (!t) z).filter
      fun x => decide (∀ c ∈ [c₁, j], x.chord ≠ some c) with hφ
    have f₆ : φ (pieceMark up i) = [pieceMark up c₂] := by
      rw [hφ]
      dsimp only
      rw [f₅]
      cases t <;> simp [pair, chord_pieceMark, h₁₂.symm, j2.symm]
    have f₇ : φ (pieceMark up k) = [pieceMark up k] := by
      rw [hφ]
      dsimp only
      rw [f₄]
      simp [chord_pieceMark, k1, hjk.symm]
    have f₈ : φ (legMark up k) = [legMark up k] := by
      rw [hφ]
      dsimp only
      rw [f₂]
      simp [chord_legMark, k1, hjk.symm]
    have hp : (places (links d)).Nodup := hd.nodup
    have g₃ := Joins.trans (cs := [j]) h₃ h₄ hp List.mem_cons_self (chord_pieceMark _ _)
      (by simp [chord_pieceMark, hij]) (by simp [chord_pieceMark, hjk.symm])
    have g₃ : Joins t (pieceMark up c₂) (pieceMark up k)
        (insertAt (End.leg v (0 + 2)) (legMark up c₂) (d.bindMarks φ)) := by
      rw [← bindMarks_without (cs := [j]) (φ := φ) (d := d)]
      · cases t
        exacts [(Meets.bindMarks g₃ (congrArg List.getLast? f₇) (congrArg List.head? f₆)).insertAt,
          (Meets.bindMarks g₃ (congrArg List.getLast? f₆) (congrArg List.head? f₇)).insertAt]
      · intro z _ hz
        have hz : z.chord = some j := by simpa using hz
        refine List.filter_eq_nil_iff.2 fun x hx h => ?_
        unfold slidMark at hx
        split_ifs at hx with e e'
        · exact List.not_mem_nil hx
        · rw [e', chord_pieceMark] at hz
          exact hij (Option.some.inj hz)
        · rw [List.mem_singleton.1 hx] at h
          exact of_decide_eq_true h j (by simp) hz
    obtain ⟨r', g₄⟩ := NextTo.exists_joins (NextTo.bindMarks h₂ f₈) (hE _) (legMark up c₂)
    have key₂ := leads_without (s := s') g₃ g₄ (by rw [e₂, e₃ k1 k2]; cases s k <;> decide)
    rw [without_insertAt (c := c₂) (by simp) (chord_legMark _ _),
      without_bindMarks (cs' := [i, j, k])] at key₂
    · refine ((key.trans key₁).trans key₂).congr_sign
        (fun c hc => e₃ (hn c hc).1 (hn c hc).2) fun c hc => ?_
      have hc := (mem_names_without.1 hc).1
      exact e₃ (hn c hc).1 (hn c hc).2
    · intro z hz
      obtain ⟨z₁, z₂⟩ := h7 z hz
      have hzi : z.chord = some i → z = legMark up i ∨ z = pieceMark up i := fun h => by
        rcases z with (c | c) | ⟨⟩ <;> cases h <;> cases up
        exacts [.inl rfl, .inr rfl, .inr rfl, .inl rfl]
      by_cases h : z.chord = some i
      · rw [if_neg fun h' => h' i (by simp) h]
        rcases hzi h with rfl | rfl
        · have : slidMark up i c₁ c₂ (!t) (legMark up i) = [] := if_pos rfl
          rw [hφ]
          dsimp only
          rw [this]
          rfl
        · rw [f₆]
          simp [chord_pieceMark]
      · have : slidMark up i c₁ c₂ (!t) z = [z] := by
          rw [slidMark, if_neg, if_neg]
          exacts [fun e => h (by rw [e, chord_pieceMark]), fun e => h (by rw [e, chord_legMark])]
        rw [hφ]
        dsimp only
        rw [this, List.filter_filter, List.filter_cons, List.filter_nil]
        exact if_congr (by simp [h, z₁, z₂, and_comm]) rfl rfl
  · show s' c₁ = if away 0 != away 1 then s' i else !s' i
    rw [e₁, e₃ i1 i2, s₀, s₁]
    cases up <;> cases t <;> cases away 0 <;> cases away 1 <;> rfl
  · show s' c₂ = if away 0 != away 2 then s' i else !s' i
    rw [e₂, e₃ i1 i2, s₀, s₂]
    cases up <;> cases t <;> cases away 0 <;> cases away 2 <;> rfl
  · rw [e₃ i1 i2, s₀]
    cases up <;> cases t <;> cases away 0 <;> rfl

end WFoamB.SKTG
