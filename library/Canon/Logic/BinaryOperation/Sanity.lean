import Canon.Logic.BinaryOperation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.PNat.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

/-!
# Tests for `BinaryOperation`

Addition of natural numbers and subtraction of integers are binary operations, with computed
values.  Subtraction is not a binary operation on the positive integers.  A binary operation is
the same thing as a function of two arguments, and a set with `n` elements carries `n ^ (n * n)`
binary operations.
-/

namespace BinaryOperation

universe u

/-- Addition of natural numbers. -/
def natAdd : BinaryOperation ℕ := fun p => p.1 + p.2

/-- Addition sends the pair `(2, 3)` to `5`. -/
theorem natAdd_two_three : natAdd (2, 3) = 5 :=
  rfl

/-- Subtraction of integers. -/
def intSub : BinaryOperation ℤ := fun p => p.1 - p.2

/-- Subtraction sends the pair `(2, 3)` to `-1` and the pair `(3, 2)` to `1`: the value depends
on the order of the pair. -/
theorem intSub_two_three : intSub (2, 3) = -1 ∧ intSub (3, 2) = 1 :=
  ⟨rfl, rfl⟩

/-- Subtraction is not a binary operation on the positive integers: no binary operation on them
assigns to every pair `(a, b)` a positive integer `c` with `c + b = a`. -/
theorem not_exists_pnat_sub : ¬ ∃ f : BinaryOperation ℕ+, ∀ a b : ℕ+, f (a, b) + b = a := by
  rintro ⟨f, hf⟩
  have h := congrArg PNat.val (hf 1 1)
  have hpos := (f (1, 1)).pos
  rw [PNat.add_coe, PNat.one_coe] at h
  omega

/-- A binary operation on `S` is determined by its values on all pairs. -/
theorem ext_iff {S : Type u} (f g : BinaryOperation S) : f = g ↔ ∀ a b, f (a, b) = g (a, b) :=
  ⟨fun h _ _ => h ▸ rfl, fun h => funext fun p => h p.1 p.2⟩

/-- Binary operations on `S` correspond to functions of two arguments: the operation `f`
corresponds to the function `a ↦ b ↦ f (a, b)`. -/
def curryEquiv (S : Type u) : BinaryOperation S ≃ (S → S → S) :=
  Equiv.curry S S S

/-- The function of two arguments of a binary operation takes the value of the operation at the
pair. -/
theorem curryEquiv_apply {S : Type u} (f : BinaryOperation S) (a b : S) :
    curryEquiv S f a b = f (a, b) :=
  rfl

/-- A set with `n` elements has `n ^ (n * n)` binary operations. -/
theorem card_eq (S : Type u) [Finite S] :
    Nat.card (BinaryOperation S) = Nat.card S ^ (Nat.card S * Nat.card S) := by
  unfold BinaryOperation
  rw [Nat.card_fun, Nat.card_prod]

/-- A set with two elements has `16` binary operations. -/
theorem card_bool : Nat.card (BinaryOperation Bool) = 16 := by
  rw [card_eq, Nat.card_eq_fintype_card, Fintype.card_bool]
  norm_num

/-- A set with three elements has `19683` binary operations. -/
theorem card_fin_three : Nat.card (BinaryOperation (Fin 3)) = 19683 := by
  rw [card_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- A set with one element has exactly one binary operation, and the empty set has exactly
one. -/
theorem card_unit_and_empty :
    Nat.card (BinaryOperation Unit) = 1 ∧ Nat.card (BinaryOperation Empty) = 1 := by
  constructor
  · rw [card_eq, Nat.card_eq_fintype_card, Fintype.card_unit]
    norm_num
  · rw [card_eq, Nat.card_eq_fintype_card, Fintype.card_empty]
    norm_num

end BinaryOperation
