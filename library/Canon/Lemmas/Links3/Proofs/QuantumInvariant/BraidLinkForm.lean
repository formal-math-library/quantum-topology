import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidTermSplit

/-!
# The linking matrix of a closed braid as a quadratic form

A proof on the coloured Jones function of a closed braid has a quadratic form that adds up, over the
crossings, the sign times the values of a function at the two strands.  For functions on the
components of the closure it is the quadratic form of the official linking matrix.

## Main results

* `Published3.Links.BraidLinkForm.linkForm_eq_sum_linkingMatrix`
-/

open ReshetikhinTuraev

namespace Published3.Links.BraidLinkForm

variable {n : ℕ}

/-- Twice the form as a sum over the ordered pairs of strands, when the strand in the position `x`
started in the position `p x`. -/
theorem two_mul_linkForm {C : Type*} (κ : Fin n → C) (X : C → ℤ) (w : List (Fin (n - 1) × Bool))
    (p : Equiv.Perm (Fin n)) :
    2 * Canon.BraidWord.linkForm w (κ ∘ p) X =
      ∑ a, ∑ b, X (κ a) * X (κ b) * crossingAux w p a b := by
  induction w generalizing p with
  | nil => simp [Canon.BraidWord.linkForm, crossingAux]
  | cons l w ih =>
    rw [sum_crossingAux_cons (fun a => X (κ a)) (fun b => X (κ b)), ← ih, Canon.BraidWord.linkForm,
      show (κ ∘ p) ∘ Canon.BraidWord.letterSwap l =
        κ ∘ (p * Braid.BraidGroup.adjSwap n l.1) from rfl]
    obtain ⟨i, b⟩ := l
    cases b <;> simp [Canon.BraidWord.letterSign, Canon.BraidWord.upperPos,
      Canon.BraidWord.lowerPos, Canon.BraidGroup.left, Canon.BraidGroup.right] <;> ring

/-- **The quadratic form is that of the linking matrix** for functions on the components of the
closed braid. -/
theorem linkForm_eq_sum_linkingMatrix (w : List (Fin (n - 1) × Bool)) (X : Component w → ℤ) :
    Canon.BraidWord.linkForm w (Component.mk w) X =
      ∑ c, ∑ d, X c * linkingMatrix w c d * X d := by
  have h := two_mul_linkForm (Component.mk w) X w 1
  refine mul_left_cancel₀ two_ne_zero (Eq.trans h ?_)
  rw [← sum_sum_sum_sum_ite (Component.mk w)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [show 2 * (X c * linkingMatrix w c d * X d) = X c * X d * (2 * linkingMatrix w c d) by ring,
    two_mul_linkingMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [hab.1, hab.2]
    rfl
  · rw [mul_zero]

end Published3.Links.BraidLinkForm
