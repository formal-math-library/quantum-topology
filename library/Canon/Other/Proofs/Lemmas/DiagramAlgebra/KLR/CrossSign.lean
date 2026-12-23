import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Group.Basic

/-!
# The sign of a crossing

The crossing of two strands of equal colours changes sign when it is read backwards, and carries
the sign `-1` in the lowest representations.
-/

noncomputable section

namespace Canon.KLR

universe u v

variable {I : Type u} {k : Type v} [CommRing k]

open scoped Classical in
/-- The sign of a crossing: `-1` for equal colours, `1` for different ones. -/
def crossSign (i j : I) : k :=
  if i = j then -1 else 1

lemma crossSign_self (i : I) : (crossSign i i : k) = -1 := if_pos rfl

lemma crossSign_of_ne {i j : I} (h : i ≠ j) : (crossSign i j : k) = 1 := if_neg h

lemma crossSign_comm (i j : I) : (crossSign i j : k) = crossSign j i := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  · rw [crossSign_of_ne h, crossSign_of_ne h.symm]

lemma crossSign_mul_self (i j : I) : (crossSign i j : k) * crossSign i j = 1 := by
  rcases eq_or_ne i j with rfl | h <;> simp [crossSign_self, *, crossSign_of_ne]

lemma crossSign_mul_crossSign (i j : I) : (crossSign i j : k) * crossSign j i = 1 := by
  rw [crossSign_comm j i, crossSign_mul_self]

end Canon.KLR

end
