/-
The trivalent graphs with two vertices.
-/
import Canon.Lemmas.Jacobi.Vacuum.Glue
import Canon.Lemmas.StatementNotions.AxelrodSinger.SlotNames

/-!
# The trivalent graphs with two vertices

All of them are connected, and only the dumbbell has an edge from a vertex to itself; it has nine
namings up to the order of the vertices.

* `StatementNotions.AxelrodSinger.slotsEquiv`: the graphs without legs are the pairings of the slots.
* `StatementNotions.AxelrodSinger.dumbbell`: the dumbbell.

This file contains lemmas and auxiliary definitions only.
-/

open Jacobi Jacobi.Diagram

namespace StatementNotions.AxelrodSinger

/-- The graphs without legs are the pairings of the slots. -/
def slotsEquiv (m : ℕ) : Diagram (Fin m) Empty ≃
    {f : Equiv.Perm (Fin m × Fin 3) // ∀ h, f (f h) = h ∧ f h ≠ h} where
  toFun D := ⟨D.slotPair, fun h => ⟨slotPair_slotPair D h, slotPair_ne D h⟩⟩
  invFun f :=
    { pair := Equiv.sumCongr f.1 (Equiv.refl Empty)
      pair_pair := fun
        | Sum.inl h => by simp [f.2]
      pair_ne := fun
        | Sum.inl h => by simp [f.2] }
  left_inv D := by
    ext x
    rcases x with h | e
    · rcases hx : D.pair (Sum.inl h) with a | e
      · simp [slotPair, hx]
      · exact e.elim
    · exact e.elim
  right_inv f := by
    ext1
    ext1 h
    simp [slotPair]

/-- Two vertices joined by one edge, each with an edge to itself. -/
def dumbbell : Diagram (Fin 2) Empty :=
  (slotsEquiv 2).symm
    ⟨Equiv.swap (0, 0) (1, 0) * Equiv.prodCongrRight fun _ => Equiv.swap 1 2, by decide⟩

theorem slotPair_dumbbell : dumbbell.slotPair =
    Equiv.swap (0, 0) (1, 0) * Equiv.prodCongrRight fun _ => Equiv.swap 1 2 :=
  congrArg Subtype.val ((slotsEquiv 2).apply_symm_apply _)

/-- A graph on two vertices with an edge from a vertex to itself is the dumbbell with other names
of the slots; there are nine. -/
theorem selfLoop_pairings_two :
    (∀ f : Equiv.Perm (Fin 2 × Fin 3), (∀ h, f (f h) = h ∧ f h ≠ h) → (¬ ∀ h, (f h).1 ≠ h.1) →
      ∃ σ : Fin 2 → Equiv.Perm (Fin 3), ∀ h, f (Equiv.prodCongrRight σ h) =
        Equiv.prodCongrRight σ (dumbbell.slotPair h)) ∧
    (Finset.univ.filter fun f : Equiv.Perm (Fin 2 × Fin 3) =>
      (∀ h, f (f h) = h ∧ f h ≠ h) ∧ ¬ ∀ h, (f h).1 ≠ h.1).card = 9 := by
  rw [slotPair_dumbbell]
  decide +kernel

/-- All graphs on two vertices are connected. -/
theorem connected_two (D : Diagram (Fin 2) Empty) : D.Connected := by
  have hD : ∀ f : Equiv.Perm (Fin 2 × Fin 3), (∀ h, f (f h) = h ∧ f h ≠ h) →
      ∃ i j, f (0, i) = (1, j) := by decide +kernel
  obtain ⟨i, j, hij⟩ := hD D.slotPair ((slotsEquiv 2) D).2
  have h : D.Linked (Sum.inl 0) (Sum.inl 1) := by
    refine Relation.ReflTransGen.single ⟨Sum.inl (0, i), rfl, ?_⟩
    rcases hx : D.pair (Sum.inl (0, i)) with a | e
    · rw [show a = (1, j) by simpa [slotPair, hx] using hij]
      rfl
    · exact e.elim
  have key : ∀ a : Fin 2 ⊕ Empty, D.Linked (Sum.inl 0) a := by
    rintro (v | e)
    · fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact h
    · exact e.elim
  exact ⟨⟨Sum.inl 0⟩, fun a c => (key a).symm.trans (key c)⟩

end StatementNotions.AxelrodSinger
