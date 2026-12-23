/-
Values computed before they are handed on.
-/
import Mathlib.Data.Fin.Basic

/-!
# Values computed before they are handed on

The kernel puts an argument into the value of a function as it stands, and computes it again at
each place.  A match makes it compute the argument first, so that a numeral is handed on.

## Main definitions

* `Numerals.numeralThen`, `Numerals.numeralsThen`, `Numerals.finThen`, `Numerals.boolThen`: a
  number, a list of numbers, an element of `Fin n` or a truth value handed on.
-/

namespace Numerals

variable {α : Type*}

/-- A number handed on as a numeral. -/
def numeralThen (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | .succ m => k (.succ m)

/-- A list handed on as numerals. -/
def numeralsThen : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | n :: L, k => numeralThen n fun n => numeralsThen L fun L => k (n :: L)

/-- An element of `Fin n` handed on with a numeral. -/
def finThen {n : ℕ} [NeZero n] (x : Fin n) (k : Fin n → α) : α :=
  numeralThen x.val fun v => k (Fin.ofNat n v)

/-- A truth value handed on. -/
def boolThen (b : Bool) (k : Bool → α) : α :=
  match b with
  | false => k false
  | true => k true

@[simp]
theorem numeralThen_eq (n : ℕ) (k : ℕ → α) : numeralThen n k = k n := by cases n <;> rfl

@[simp]
theorem numeralsThen_eq : ∀ (L : List ℕ) (k : List ℕ → α), numeralsThen L k = k L
  | [], _ => rfl
  | n :: L, k => by simp only [numeralsThen, numeralThen_eq, numeralsThen_eq L]

@[simp]
theorem finThen_eq {n : ℕ} [NeZero n] (x : Fin n) (k : Fin n → α) : finThen x k = k x := by
  rw [finThen, numeralThen_eq, Fin.ofNat_val_eq_self]

@[simp]
theorem boolThen_eq (b : Bool) (k : Bool → α) : boolThen b k = k b := by cases b <;> rfl

end Numerals
