import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves

/-!
# Signs of the crossings taken out by a move

The monogon of a kink starts at an even slot exactly if the kink is positive, and the two
crossings of a bigon have opposite signs; so the numbers of negative crossings before and after a
move differ by the shift of the homological degree.
-/

namespace Canon.VirtualTangleDiagram

open Finset

variable {b : ℕ} {D D' : VirtualTangleDiagram b}

/-- The sign of a kink is the parity of the slot at which its monogon starts. -/
theorem isPositive_of_isKink {c : Fin D.numCrossings} {s : Fin 4} (h : D.IsKink c s) :
    D.isPositive c = decide ((s : ℕ) % 2 = 0) := by
  have h₁ := D.edge_outgoing (.inl (c, s))
  rw [h] at h₁
  simp only [Sum.elim_inl] at h₁
  clear h
  revert h₁
  generalize D.isPositive c = p
  revert p s
  decide

/-- The two crossings of a bigon have opposite signs. -/
theorem isPositive_of_isBigon {c d : Fin D.numCrossings} {s t : Fin 4} (h : D.IsBigon c d s t) :
    D.isPositive d = !D.isPositive c := by
  obtain ⟨-, h₁, h₂, hpar⟩ := h
  have e₁ := D.edge_outgoing (.inl (c, s))
  have e₂ := D.edge_outgoing (.inl (c, s + 3))
  rw [h₁] at e₁
  rw [h₂] at e₂
  simp only [Sum.elim_inl] at e₁ e₂
  clear h₁ h₂
  revert e₁ e₂ hpar
  generalize D.isPositive c = p
  generalize D.isPositive d = q
  revert p q s t
  decide

/-- Erasing crossings takes away those of either sign among them. -/
theorem card_isPositive_eq_of_isErasure {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings}
    (he : D.IsErasure S D'.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x)) (p : Bool) :
    (univ.filter fun c => D.isPositive c = p).card =
      (univ.filter fun c => D'.isPositive c = p).card +
        (S.filter fun c => D.isPositive c = p).card := by
  obtain ⟨hinj, hrange, -⟩ := he
  rw [← card_map ⟨e, hinj⟩, ← card_union_of_disjoint]
  · congr 1
    ext c
    simp only [mem_union, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hc
      by_cases hS : c ∈ S
      · exact .inr ⟨hS, hc⟩
      · obtain ⟨x, rfl⟩ := (hrange c).2 hS
        exact .inl ⟨x, (hsign x).trans hc, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨-, hc⟩)
      exacts [(hsign x).symm.trans hx, hc]
  · refine Finset.disjoint_left.2 fun c hc hc' => ?_
    obtain ⟨x, -, rfl⟩ := mem_map.1 hc
    exact (hrange _).1 ⟨x, rfl⟩ (mem_filter.1 hc').1

/-- Erasing crossings takes their negative ones away. -/
theorem numNegative_of_isErasure {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings}
    (he : D.IsErasure S D'.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x)) :
    D.numNegative = D'.numNegative + (S.filter fun c => D.isPositive c = false).card :=
  card_isPositive_eq_of_isErasure he hsign false

/-- Erasing crossings takes their positive ones away. -/
theorem numPositive_of_isErasure {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings}
    (he : D.IsErasure S D'.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x)) :
    D.numPositive = D'.numPositive + (S.filter fun c => D.isPositive c = true).card :=
  card_isPositive_eq_of_isErasure he hsign true

end Canon.VirtualTangleDiagram
