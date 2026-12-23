import Canon.Other.Proofs.Braid.Basic
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# Braids read backwards

Reading words backwards is a homomorphism from the braid group to its opposite group.

## Main definitions

* `Canon.BraidGroup.reversal`
-/

noncomputable section

namespace Canon.BraidGroup

open MulOpposite

variable {n : ℕ}

/-- Reading a braid backwards, as a homomorphism to the opposite group. -/
def reversal (n : ℕ) : BraidGroup n →* (BraidGroup n)ᵐᵒᵖ :=
  lift (fun i => op (σ i))
    (fun i j h => by rw [← op_mul, ← op_mul, σ_comm h])
    (fun i j h => by
      rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← mul_assoc, ← mul_assoc, σ_braid h])

/-- The reversal of the braid of a word is the braid of the word read backwards. -/
theorem reversal_ofWord (w : BraidWord n) : reversal n (ofWord w) = op (ofWord w.reverse) := by
  induction w with
  | nil => simp
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    cases b <;> rw [ofWord_cons, map_mul, ih] <;> simp [reversal]

end Canon.BraidGroup

end
