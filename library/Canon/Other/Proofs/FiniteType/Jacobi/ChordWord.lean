import Canon.Other.Proofs.FiniteType.ChordDiagram
import Canon.Other.Proofs.FiniteType.JacobiDiagram

/-!
# Chord words as Jacobi diagrams

A chord word draws a Jacobi diagram without internal vertices and without legs: each end of a chord
is a vertex on the skeleton and each chord is an edge.

## Main definitions

* `Canon.FiniteType.ChordWord.toJacobiDiagram`: the Jacobi diagram drawn by a chord word.
-/

namespace Canon.FiniteType

open JacobiDiagram

variable {X : Skeleton} {α : Type*} [DecidableEq α]

/-- The number of places of a letter in a family of words. -/
theorem card_filter_get_eq (w : X.Component → List α) (a : α) :
    (Finset.univ.filter fun q : Σ c, Fin (w c).length => (w q.1).get q.2 = a).card =
      ∑ c, (w c).count a := by
  have h : ∀ l : List α, (∑ p : Fin l.length, if l.get p = a then 1 else 0 : ℕ) = l.count a := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, List.count_cons]
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ] at ih ⊢
      rw [ih, add_comm]
      by_cases hb : b = a <;> simp [hb]
  rw [Finset.card_filter, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun c _ => h (w c)

namespace ChordWord

variable (w : ChordWord X α)

/-- The name of the chord at the place `q` of the word on a component. -/
def pointName (q : Σ c, Fin (w.word c).length) : α :=
  (w.word q.1).get q.2

theorem card_filter_pointName (a : α) :
    (Finset.univ.filter fun q => w.pointName q = a).card = 2 :=
  (card_filter_get_eq w.word a).trans (w.count_eq_two a)

theorem existsUnique_pointName_eq (q : Σ c, Fin (w.word c).length) :
    ∃! q', q' ≠ q ∧ w.pointName q' = w.pointName q := by
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 (w.card_filter_pointName (w.pointName q))
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hs
  rcases (hs q).1 rfl with h | h
  · exact ⟨b, ⟨fun e => hab (h.symm.trans e.symm), (hs b).2 (.inr rfl)⟩,
      fun y hy => ((hs y).1 hy.2).resolve_left fun e => hy.1 (e.trans h.symm)⟩
  · exact ⟨a, ⟨fun e => hab (e.trans h), (hs a).2 (.inl rfl)⟩,
      fun y hy => ((hs y).1 hy.2).resolve_right fun e => hy.1 (e.trans h.symm)⟩

/-- The other end of the chord that ends at the place `q`. -/
def otherPoint (q : Σ c, Fin (w.word c).length) : Σ c, Fin (w.word c).length :=
  Fintype.choose _ (w.existsUnique_pointName_eq q)

theorem otherPoint_spec (q : Σ c, Fin (w.word c).length) :
    w.otherPoint q ≠ q ∧ w.pointName (w.otherPoint q) = w.pointName q :=
  Fintype.choose_spec _ (w.existsUnique_pointName_eq q)

theorem otherPoint_otherPoint (q : Σ c, Fin (w.word c).length) :
    w.otherPoint (w.otherPoint q) = q :=
  (w.existsUnique_pointName_eq (w.otherPoint q)).unique (w.otherPoint_spec _)
    ⟨(w.otherPoint_spec q).1.symm, (w.otherPoint_spec q).2.symm⟩

/-- The Jacobi diagram drawn by a chord word: no internal vertices and no legs, on each component
of the skeleton one vertex for each place of its word, in the same order, and an edge joining the
two ends of each chord. -/
def toJacobiDiagram : JacobiDiagram X Empty where
  numVertices := 0
  numPoints c := (w.word c).length
  numLegs := 0
  colour := Fin.elim0
  mate
    | .inl v => v.1.elim0
    | .inr (.inl q) => .inr (.inl (w.otherPoint q))
    | .inr (.inr j) => j.elim0
  mate_involutive a := by
    rcases a with ⟨v, _⟩ | q | j
    · exact v.elim0
    · exact congrArg (Sum.inr ∘ Sum.inl) (w.otherPoint_otherPoint q)
    · exact j.elim0
  mate_ne a := by
    rcases a with ⟨v, _⟩ | q | j
    · exact v.elim0
    · simpa using (w.otherPoint_spec q).1
    · exact j.elim0

theorem hasNoClosedComponent_toJacobiDiagram : w.toJacobiDiagram.HasNoClosedComponent :=
  fun v => v.elim0

theorem degree_toJacobiDiagram [Fintype α] : w.toJacobiDiagram.degree = Fintype.card α := by
  have h : ∑ c, (w.word c).length = 2 * Fintype.card α := by
    calc ∑ c, (w.word c).length = ∑ c, ∑ a, (w.word c).count a :=
          Finset.sum_congr rfl fun c _ => by
            simpa using (Multiset.sum_count_eq_card (s := Finset.univ)
              (m := (w.word c : Multiset α)) (by simp)).symm
      _ = ∑ a, ∑ c, (w.word c).count a := Finset.sum_comm
      _ = 2 * Fintype.card α := by simp [w.count_eq_two, mul_comm]
  have h' := w.toJacobiDiagram.two_mul_degree
  simp only [toJacobiDiagram, h, zero_add, add_zero] at h' ⊢
  omega

end ChordWord

end Canon.FiniteType
