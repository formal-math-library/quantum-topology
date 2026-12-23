/-
Braid words and their Rouquier complexes: the proofs' versions and the official ones.
-/
import Canon.Lemmas.Soergel.Symmetrizer.Lifting
import Canon.Braid.ExponentSum
import Canon.Published3.Braid.SignedWord
import Canon.Published3.Soergel.CrossingComplex

/-!
# Braid words in the proofs about symmetrizers

The proofs about symmetrizers use the positive and the negative braid word with given letters, the
Rouquier complex of a letter and the exponent sum of a word. This file identifies them with the
official notions.

## Main results

* `posWord_eq_positiveBraidWord`, `negWord_eq_negativeBraidWord`
* `letterEH_eq_crossingComplex`
* `wordExp_eq_exponentSum`
-/

namespace Published3.Links

variable {n : ℕ}

/-- The positive braid word of the proofs is the official one. -/
theorem posWord_eq_positiveBraidWord (w : List (Fin (n - 1))) :
    Soergel.posWord w = positiveBraidWord w :=
  rfl

/-- The negative braid word of the proofs is the official one. -/
theorem negWord_eq_negativeBraidWord (w : List (Fin (n - 1))) :
    Soergel.negWord w = negativeBraidWord w :=
  rfl

/-- The complex of a letter in the proofs is the official Rouquier complex of the crossing. -/
theorem letterEH_eq_crossingComplex (k : Type) [CommRing k] (n : ℕ) (x : Fin (n - 1) × Bool) :
    Soergel.letterEH k n x = crossingComplex k n x :=
  rfl

/-- The exponent sum of a word in the proofs is the official exponent sum of its braid. -/
theorem wordExp_eq_exponentSum (w : List (Fin (n - 1) × Bool)) :
    Soergel.wordExp w =
      Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  induction w with
  | nil => exact (congrArg Multiplicative.toAdd (map_one _)).symm
  | cons x w ih =>
    have h : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := rfl
    rw [Soergel.wordExp_cons, ih, h, map_mul, map_mul, toAdd_mul]
    congr 1
    obtain ⟨i, _ | _⟩ := x <;> simp [Braid.BraidGroup.exponentSum, Braid.BraidGroup.lift_mk]

end Published3.Links
