import Canon.Lemmas.RibbonDiagram.Sweep.Pairing
import Canon.Lemmas.RibbonDiagram.Sweep.Code

/-!
# Every arc is the arc of an open strand

Every dart of a finished picture lies on the arc of a strand of some row of the sweep, except
the two darts of the loop of a curl.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

variable {R : Type*} [CommRing R] {es : List (SweepEvent C)} {s : LinkState C}

/-- A cap draws no crossing. -/
theorem SweepEvent.crossings_draw_cap (p : ℕ) (x : List (LinkStrand C) × LinkState C) :
    ((SweepEvent.cap p).draw x).2.crossings = x.2.crossings := by
  simp only [SweepEvent.draw]
  split
  · split <;> rfl
  · rfl

/-- One event: a crossing of the new picture is a crossing of the old one, or each of its four
ends lies on the arc of a strand of the old row or of the new row, with the colour of that
strand, or is one of the two ends of the loop of a curl. -/
theorem SweepEvent.mem_crossings_draw (e : SweepEvent C)
    (x : List (LinkStrand C) × LinkState C) (K : LinkCrossing C)
    (hK : K ∈ (e.draw x).2.crossings) :
    K ∈ x.2.crossings ∨ ∀ i : ZMod 4,
      (∃ a ∈ x.1, quad (K.1.1, K.2.1.1, K.2.2.1, K.2.2.2.1) i = a.1 ∧
          quad (K.1.2.1, K.2.1.2.1, K.1.2.1, K.2.1.2.1) i = a.2.1) ∨
        (∃ a ∈ (e.draw x).1, quad (K.1.1, K.2.1.1, K.2.2.1, K.2.2.2.1) i = a.1 ∧
          quad (K.1.2.1, K.2.1.2.1, K.1.2.1, K.2.1.2.1) i = a.2.1) ∨
        ((i = 1 ∨ i = 2) ∧ K.2.1.1 = K.2.2.1) := by
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  cases e with
  | cross p o =>
    simp only [SweepEvent.draw] at hK ⊢
    split at hK
    · rename_i a b rest heq
      have ha : a ∈ x.1 := List.mem_of_mem_drop (heq ▸ List.mem_cons_self)
      have hb : b ∈ x.1 :=
        List.mem_of_mem_drop (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      rcases List.mem_append.mp hK with h | h
      · exact Or.inl h
      · obtain rfl := List.mem_singleton.mp h
        refine Or.inr fun i => ?_
        rcases key i with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨a, ha, rfl, rfl⟩
        · exact Or.inl ⟨b, hb, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨(x.2.fresh, a.2), by simp [LinkState.cross], rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨(x.2.fresh + 1, b.2), by simp [LinkState.cross], rfl, rfl⟩)
    · exact Or.inl hK
  | curl p o =>
    simp only [SweepEvent.draw] at hK ⊢
    split at hK
    · rename_i a rest heq
      have ha : a ∈ x.1 := List.mem_of_mem_drop (heq ▸ List.mem_cons_self)
      rcases List.mem_append.mp hK with h | h
      · exact Or.inl h
      · obtain rfl := List.mem_singleton.mp h
        refine Or.inr fun i => ?_
        rcases key i with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨a, ha, rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨(x.2.fresh + 1, a.2), by simp [LinkState.curl], rfl, rfl⟩)
    · exact Or.inl hK
  | cup p V => exact Or.inl hK
  | cap p => exact Or.inl (SweepEvent.crossings_draw_cap p x ▸ hK)

/-- Invariant of a sweep: every end of a crossing drawn by the first `n` events lies on the arc
of a strand of the row at some time `t ≤ n`, with the colour of that strand, or is one of the
two ends of the loop of a curl. -/
theorem exists_mem_row_or_loop (es : List (SweepEvent C)) (n : ℕ) (K : LinkCrossing C)
    (hK : K ∈ (drawAll (es.take n) emptyPicture).2.crossings) (i : ZMod 4) :
    (∃ t, t ≤ n ∧ ∃ a ∈ (drawAll (es.take t) emptyPicture).1,
        quad (K.1.1, K.2.1.1, K.2.2.1, K.2.2.2.1) i = a.1 ∧
          quad (K.1.2.1, K.2.1.2.1, K.1.2.1, K.2.1.2.1) i = a.2.1) ∨
      ((i = 1 ∨ i = 2) ∧ K.2.1.1 = K.2.2.1) := by
  induction n with
  | zero => exact absurd hK List.not_mem_nil
  | succ n ih =>
    have hweak : K ∈ (drawAll (es.take n) emptyPicture).2.crossings →
        (∃ t, t ≤ n + 1 ∧ ∃ a ∈ (drawAll (es.take t) emptyPicture).1,
          quad (K.1.1, K.2.1.1, K.2.2.1, K.2.2.2.1) i = a.1 ∧
            quad (K.1.2.1, K.2.1.2.1, K.1.2.1, K.2.1.2.1) i = a.2.1) ∨
        ((i = 1 ∨ i = 2) ∧ K.2.1.1 = K.2.2.1) := fun h => by
      rcases ih h with ⟨t, ht, h'⟩ | h'
      · exact Or.inl ⟨t, Nat.le_succ_of_le ht, h'⟩
      · exact Or.inr h'
    by_cases hn : n < es.length
    · have hstep : drawAll (es.take (n + 1)) emptyPicture =
          es[n].draw (drawAll (es.take n) emptyPicture) := by
        rw [List.take_succ_eq_append_getElem hn, drawAll_append]
        rfl
      rw [hstep] at hK
      rcases SweepEvent.mem_crossings_draw _ _ K hK with h | h
      · exact hweak h
      · rcases h i with h' | h' | h'
        · exact Or.inl ⟨n, Nat.le_succ n, h'⟩
        · exact Or.inl ⟨n + 1, le_refl _, hstep ▸ h'⟩
        · exact Or.inr h'
    · rw [List.take_of_length_le (by omega),
        ← List.take_of_length_le (Nat.le_of_not_lt hn)] at hK
      exact hweak hK

/-- Every dart of a finished picture lies on the arc of a strand of some row, with the colour
of that strand, except the two darts of the loop of a curl. -/
theorem exists_strand_or_loop
    (_hfit : AllFit (es ++ [SweepEvent.cap 0]) emptyPicture)
    (hdraw : drawAll (es ++ [SweepEvent.cap 0]) emptyPicture = ([], s))
    (b : Fin s.crossings.length × ZMod 4) :
    (∃ t q, t ≤ es.length ∧ ∃ hq : q < (drawAll (es.take t) emptyPicture).1.length,
        s.arcAt b = s.name ((drawAll (es.take t) emptyPicture).1[q]).1 ∧
          s.colour b = ((drawAll (es.take t) emptyPicture).1[q]).2.1) ∨
      ((b.2 = 1 ∨ b.2 = 2) ∧ s.rawArc (b.1, 1) = s.rawArc (b.1, 2)) := by
  have hs : s.crossings = (drawAll (es.take es.length) emptyPicture).2.crossings := by
    have h := congrArg (fun y => y.2.crossings) hdraw
    simp only [drawAll_append, drawAll_cons, drawAll_nil] at h
    rw [SweepEvent.crossings_draw_cap] at h
    rw [List.take_length]
    exact h.symm
  have hK : s.crossings.get b.1 ∈ (drawAll (es.take es.length) emptyPicture).2.crossings :=
    hs ▸ List.get_mem _ _
  rcases exists_mem_row_or_loop es es.length _ hK b.2 with ⟨t, ht, a, ha, h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ha
    exact Or.inl ⟨t, q, ht, hq, congrArg s.name h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

end RibbonDiagramB
