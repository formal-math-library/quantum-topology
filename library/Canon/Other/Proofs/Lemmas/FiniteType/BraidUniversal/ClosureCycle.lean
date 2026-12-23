import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# The permutation of a braid that closes up to a knot
-/

noncomputable section

namespace Canon.BraidGroup

/-- A braid whose closure is a knot has at least one strand, and its permutation has one orbit. -/
theorem IsClosure.sameCycle {n : ℕ} {β : BraidGroup n} {K : Knot} (h : β.IsClosure K.1) :
    0 < n ∧ ∀ i j, (toPerm β).SameCycle i j := by
  obtain ⟨w, rfl, hw⟩ := h
  have h1 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm (ofWord w)))) = 1 := by
    rw [← BraidWord.numComponents_closureDiagram]
    exact hw.numComponents_eq.trans K.2
  obtain ⟨hsub, hne⟩ := Nat.card_eq_one_iff_unique.1 h1
  refine ⟨?_, fun i j => Quotient.exact (hsub.elim (Quotient.mk _ i) (Quotient.mk _ j))⟩
  obtain ⟨q⟩ := hne
  induction q using Quotient.inductionOn with
  | h i => exact i.pos

end Canon.BraidGroup

end
