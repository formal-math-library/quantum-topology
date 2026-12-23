/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Fits

/-!
# Every sliced diagram has a Gauss diagram

The pieces of a sliced diagram join every place once. So there is a Gauss diagram with these pieces,
and its marks are those at the crossings and minima.

## Main results

* `WFoamB.SKTG.Sliced.places_perm`: every place is an end of one piece.
* `WFoamB.SKTG.Sliced.exists_marked`: the Gauss diagram exists.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {L : List Foot} {W : List (SimpleTangle I ℕ × ℕ)}

/-- A piece leaves a mark, or arrives at one. -/
theorem ne_of_piece {a : Foot} {q : Port} (ha : ∀ x, a.1 ≠ .inl (x, !a.2))
    (hq : ∀ x, q ≠ .inl (x, a.2)) (x : Mark) :
    (piece a q).1 ≠ .inl (x, false) ∧ (piece a q).2 ≠ .inl (x, true) := by
  obtain ⟨a, - | -⟩ := a
  exacts [⟨hq x, ha x⟩, ⟨ha x, hq x⟩]

/-- The pieces of a sliced diagram leave marks, or arrive at them. -/
theorem ne_of_mem_pieces (h : Fits L W) (hL : ∀ a ∈ L, ∀ x, a.1 ≠ .inl (x, !a.2)) :
    (∀ l ∈ pieces L W, ∀ x, l.1 ≠ .inl (x, false) ∧ l.2 ≠ .inl (x, true)) ∧
      ∀ a ∈ row L W, ∀ x, a.1 ≠ .inl (x, !a.2) := by
  have hne : ∀ (y : Mark) (b : Bool) (x : Mark), (Sum.inl (y, b) : Port) ≠ .inl (x, !b) :=
    fun y b x e => by cases b <;> cases e
  induction h with
  | nil L => exact ⟨fun _ h => absurd h List.not_mem_nil, hL⟩
  | node h _ ih =>
    rw [row_of_length h, pieces_of_length h]
    simp only [ending, feet, List.cons_append, List.nil_append, List.forall_mem_append,
      List.forall_mem_cons] at ih hL ⊢
    have := ih ⟨hL.1, hL.2.2.2.2⟩
    exact ⟨⟨ne_of_piece hL.2.1 fun _ => Sum.inr_ne_inl,
      ne_of_piece hL.2.2.1 fun _ => Sum.inr_ne_inl, ne_of_piece hL.2.2.2.1 fun _ => Sum.inr_ne_inl,
      this.1⟩, this.2⟩
  | cap h hab _ ih =>
    rw [row_of_length h, pieces_of_length h]
    simp only [ending, feet, List.cons_append, List.nil_append, List.forall_mem_append,
      List.forall_mem_cons] at ih hL ⊢
    have := ih ⟨hL.1, hL.2.2.2⟩
    exact ⟨⟨ne_of_piece hL.2.2.1 fun x => hab ▸ hL.2.1 x, this.1⟩, this.2⟩
  | cup h _ ih =>
    rw [row_of_length h, pieces_of_length h]
    simp only [ending, feet, List.nil_append, List.forall_mem_append,
      List.forall_mem_cons] at ih hL ⊢
    exact ih ⟨hL.1, hne _ _, hne _ _, hL.2⟩
  | cross h _ _ _ ih =>
    rw [row_of_length h, pieces_of_length h]
    simp only [ending, feet, List.cons_append, List.nil_append, List.forall_mem_append,
      List.forall_mem_cons] at ih hL ⊢
    have := ih ⟨hL.1, hne _ _, hne _ _, hL.2.2.2⟩
    exact ⟨⟨ne_of_piece hL.2.1 fun x e => hne _ _ _ e.symm, ne_of_piece hL.2.2.1
      fun x e => hne _ _ _ e.symm, this.1⟩, this.2⟩

/-- The places that the pieces at the upper row of ends join. -/
theorem count_places_finish (n : ℕ) (L : List Foot) (p : Port) :
    (places (finish n L)).count p = (L.map Prod.fst).count p +
      ((List.range' n L.length).map fun i => .inr (.tangle i)).count p := by
  induction L generalizing n with
  | nil => rfl
  | cons a L ih =>
    rw [finish, List.zipIdx_cons, List.map_cons, count_places_piece, ← finish, ih, List.map_cons,
      List.length_cons, List.range'_succ, List.map_cons]
    simp only [List.count_cons, List.count_nil]
    omega

theorem map_fst_start (s : List (TangleEnd I)) :
    (start s).map Prod.fst = (List.range s.length).map fun i => .inr (.tangle i) := by
  rw [List.range_eq_range', ← List.zipIdx_map_snd, start, List.map_map, List.map_map]
  rfl

/-- Every place is an end of one piece of a sliced diagram. -/
theorem places_perm {s : List (TangleEnd I)} (h : Fits (start s) W) :
    (places (pieces (start s) W ++ finish s.length (row (start s) W))).Perm
      (((List.range (s.length + (row (start s) W).length)).map fun i => .inr (.tangle i)) ++
        ((W.flatMap coloured).flatMap fun a => [.inl (a.1, false), .inl (a.1, true)]) ++
          (nodes W).flatMap fun v => [.inr (.leg v 0), .inr (.leg v 1), .inr (.leg v 2)]) := by
  refine List.perm_iff_count.2 fun p => ?_
  have h1 := count_places_pieces h p
  have h2 := count_places_finish s.length (row (start s) W) p
  rw [map_fst_start] at h1
  rw [places, List.flatMap_append, ← places, ← places, List.count_append, List.count_append,
    List.count_append, List.range_eq_range', ← List.range'_append_1, List.map_append,
    List.count_append, ← List.range_eq_range', Nat.zero_add]
  omega

/-- The marks at a simple tangle have its number. -/
theorem chord_of_mem_coloured {l : SimpleTangle I ℕ × ℕ} {a : Mark × I} (h : a ∈ coloured l) :
    a.1.chord = some l.2 := by
  obtain ⟨⟨p, v | x | x | ⟨x, y, o⟩, q⟩, j⟩ := l
  · cases h
  · cases h
  · cases List.mem_singleton.1 h
    rfl
  · rcases List.mem_pair.1 h with rfl | rfl <;> exact chord_pieceMark _ _

/-- The marks of a sliced diagram are pairwise different. -/
theorem nodup_coloured (h : (W.map Prod.snd).Nodup) :
    ((W.flatMap coloured).map Prod.fst).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun l _ => ?_, (List.pairwise_map.1 h).imp fun {l l'} hl => ?_⟩
  · obtain ⟨⟨p, v | x | x | ⟨x, y, o⟩, q⟩, j⟩ := l
    · exact List.nodup_nil
    · exact List.nodup_nil
    · exact List.nodup_singleton _
    · cases o <;> simp [coloured, pieceMark, over_ne, (over_ne _ _).symm]
  · refine List.disjoint_left.2 fun x hx hx' => hl ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hx'
    have := chord_of_mem_coloured hb
    rw [e, chord_of_mem_coloured ha] at this
    exact Option.some.inj this

section Marked

variable {n : ℕ} {vs : List Bool} {c : List I} {s : List (TangleEnd I)} {σ : ℕ → Bool}
  {D : Diagram Bool}

/-- The ends and marks of a diagram with the pieces of a sliced diagram. -/
theorem places_perm_of_links
    (h : (links D).Perm (pieces (start s) W ++ finish s.length (row (start s) W)))
    (hW : Fits (start s) W) :
    (D.strandEnds.map .inr ++ D.marks.flatMap fun x => [.inl (x, false), .inl (x, true)] :
      List Port).Perm
      (((List.range (s.length + (row (start s) W).length)).map fun i => .inr (.tangle i)) ++
        ((W.flatMap coloured).flatMap fun a => [.inl (a.1, false), .inl (a.1, true)]) ++
          (nodes W).flatMap fun v => [.inr (.leg v 0), .inr (.leg v 1), .inr (.leg v 2)]) :=
  (links_places_perm D).symm.trans ((perm_places h).trans (places_perm hW))

theorem flatMap_eq_nil {α β : Type*} (l : List α) : (l.flatMap fun _ => ([] : List β)) = [] :=
  List.flatMap_eq_nil_iff.2 fun _ _ => rfl

/-- The marks of a diagram with the pieces of a sliced diagram. -/
theorem marks_perm_of_links
    (h : (links D).Perm (pieces (start s) W ++ finish s.length (row (start s) W)))
    (hW : Fits (start s) W) : D.marks.Perm ((W.flatMap coloured).map Prod.fst) := by
  have := (places_perm_of_links h hW).filterMap
    (Sum.elim (fun p : Mark × Bool => if p.2 then some p.1 else none) fun _ => none)
  simpa [List.filterMap_flatMap, List.filterMap_map, Function.comp_def, List.filterMap_cons,
    List.map_eq_flatMap, flatMap_eq_nil] using this

/-- The ends of the edges of the Gauss diagram of a sliced diagram. -/
theorem Marked.strandEnds_perm (h : Marked n vs c s σ W D) (hW : Fits (start s) W) :
    D.strandEnds.Perm (((List.range (s.length + (row (start s) W).length)).map End.tangle) ++
      (nodes W).flatMap fun v => [End.leg v 0, End.leg v 1, End.leg v 2]) := by
  have := (places_perm_of_links h.links hW).filterMap Sum.getRight?
  simpa [List.filterMap_flatMap, List.filterMap_map, Function.comp_def, List.filterMap_cons,
    flatMap_eq_nil] using this

/-- A sliced diagram has one coupon for every vertex. -/
theorem Marked.nodes_perm (h : Marked n vs c s σ W D) (hW : Fits (start s) W)
    (hD : D.HasSkeleton) : (nodes W).Perm (List.range vs.length) := by
  obtain ⟨g, h₀, h₁, h₂, h₃⟩ : ∃ g : End → Option ℕ, (∀ i, g (.tangle i) = none) ∧
      (∀ v, g (.leg v 0) = some v) ∧ (∀ v, g (.leg v 1) = none) ∧ ∀ v, g (.leg v 2) = none :=
    ⟨Sum.elim (fun _ => none)
      (Sum.elim (fun p => if p.2 = 0 then some p.1 else none) fun _ => none),
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have h₄ := ((h.strandEnds_perm hW).symm.trans hD).filterMap g
  rw [skeletonEnds, h.vertices, h.caps] at h₄
  simpa [h₀, h₁, h₂, h₃, List.filterMap_flatMap, List.filterMap_map, Function.comp_def,
    List.filterMap_cons, flatMap_eq_nil] using h₄

theorem exists_forall₂ {α β : Type*} {R : α → β → Prop} {l : List α} (h : ∀ a ∈ l, ∃ b, R a b) :
    ∃ l', List.Forall₂ R l l' := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: l', .cons hb hl⟩

/-- The pieces of a sliced diagram join different places. -/
theorem nodup_places (hW : Fits (start s) W) (hn : (W.map Prod.snd).Nodup) {k : ℕ}
    (hv : (nodes W).Perm (List.range k)) :
    (places (pieces (start s) W ++ finish s.length (row (start s) W))).Nodup := by
  refine (places_perm hW).nodup_iff.2 (List.perm_append_comm.append_right _ |>.nodup_iff.2 ?_)
  have h1 : ((W.flatMap coloured).flatMap fun a => [(.inl (a.1, false) : Port),
      .inl (a.1, true)]).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun a _ => by simp, (List.pairwise_map.1 (nodup_coloured hn)).imp
      fun {a b} hab => List.disjoint_left.2 fun p hp hp' => hab ?_⟩
    rcases List.mem_pair.1 hp with rfl | rfl <;> rcases List.mem_pair.1 hp' with e | e <;>
      exact (Prod.mk.inj (Sum.inl.inj e)).1
  have h2 := (nodup_skeletonEnds (mk (σ := Bool) (s.length + (row (start s) W).length)
    (List.replicate k true) 0 [] [] [])).map (f := Sum.inr (α := Mark × Bool)) Sum.inr_injective
  have h3 := (hv.flatMap_right fun v => [(.inr (.leg v 0) : Port), .inr (.leg v 1),
    .inr (.leg v 2)]).append_left ((List.range (s.length + (row (start s) W).length)).map fun i =>
      .inr (.tangle i))
  rw [List.append_assoc]
  refine List.nodup_append.2 ⟨h1, h3.nodup_iff.2 ?_, fun p hp q hq e => ?_⟩
  · simpa [skeletonEnds, List.map_flatMap, Function.comp_def] using h2
  · obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hp
    subst e
    rcases List.mem_append.1 hq with h | h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
      simp at ha
    · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
      rcases List.mem_pair.1 ha with rfl | rfl <;> simp at h

/-- **Every sliced diagram has a Gauss diagram with marks at the minima.** -/
theorem exists_marked (hW : Fits (start s) W) (hn : (W.map Prod.snd).Nodup) {k : ℕ}
    (hv : (nodes W).Perm (List.range k))
    (hσ : ∀ a ∈ signs W, σ a.1 = a.2) (n : ℕ) (vs cs : List Bool) :
    ∃ c D, Marked n vs c s σ W D ∧ D.chords = cs := by
  have hL : ∀ a ∈ start s, ∀ x, a.1 ≠ .inl (x, !a.2) := fun a ha x => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact Sum.inr_ne_inl
  have h1 := ne_of_mem_pieces hW hL
  have h2 := places_perm hW
  have h3 : ∀ l ∈ finish s.length (row (start s) W), ∀ x,
      l.1 ≠ .inl (x, false) ∧ l.2 ≠ .inl (x, true) := fun l hl => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
    exact ne_of_piece (h1.2 _ (List.fst_mem_of_mem_zipIdx hb)) fun _ => Sum.inr_ne_inl
  obtain ⟨D, h4, h5, h6, h7, h8, h9⟩ := exists_links n vs cs (nodup_places hW hn hv)
    (List.forall_mem_append.2 ⟨h1.1, h3⟩) fun x => by
      simp [h2.mem_iff]
  have h10 : ∀ w ∈ D.loops, ∃ i, ∃ x ∈ w, (x, i) ∈ W.flatMap coloured := fun w hw => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil w fun e => h9 (e ▸ hw)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ((marks_perm_of_links h8 hW).subset
      (mem_marks_of_mem_words (List.mem_append_right _ hw) hx))
    exact ⟨a.2, a.1, hx, ha⟩
  obtain ⟨c, hc⟩ := exists_forall₂ h10
  exact ⟨c, D, ⟨h4, h5, h6, h8, hc, hn, hσ⟩, h7⟩

end Marked

end WFoamB.SKTG.Sliced
