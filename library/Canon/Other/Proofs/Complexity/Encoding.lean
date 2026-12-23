import Mathlib.Computability.Encoding

/-!
# Codes of data by bit strings

Inputs and outputs of computational problems are finite strings of bits (`List Bool`).
Natural numbers are written in binary by `Computability.encodeNat`, and in unary by
`Computability.unaryEncodeNat`. This file adds the pairing of two strings and the codes of lists
and of integers built from it.

## Main definitions

* `Canon.Complexity.pairCode`: an injective pairing of strings, readable from left to right.
* `Canon.Complexity.listCode`: the code of a list, given a code of its entries.
* `Canon.Complexity.intCode`: the code of an integer by a sign bit and a binary absolute value.
-/

namespace Canon.Complexity

/-- The pair `(x, y)` of bit strings as one string: each bit `b` of `x` is written as `1b`, then
follows `0`, then `y` unchanged. The length is `2 * x.length + 1 + y.length`. -/
def pairCode (x y : List Bool) : List Bool :=
  (x.flatMap fun b => [true, b]) ++ false :: y

/-- Reading a pair back: the inverse of `pairCode` on its range, and `none` elsewhere. -/
def pairDecode : List Bool → Option (List Bool × List Bool)
  | false :: y => some ([], y)
  | true :: b :: r => (pairDecode r).map fun p => (b :: p.1, p.2)
  | _ => none

/-- The code of a list: the empty list is the empty string, and a non-empty list is the pair of
the code of its head and the code of its tail. -/
def listCode {α : Type*} (c : α → List Bool) : List α → List Bool
  | [] => []
  | a :: l => pairCode (c a) (listCode c l)

/-- The code of an integer: the sign bit (`true` for negative numbers), then the absolute value in
binary. -/
def intCode (z : ℤ) : List Bool :=
  decide (z < 0) :: Computability.encodeNat z.natAbs

@[simp]
theorem pairDecode_pairCode (x y : List Bool) : pairDecode (pairCode x y) = some (x, y) := by
  induction x with
  | nil => simp [pairCode, pairDecode]
  | cons b x ih =>
    have h : pairCode (b :: x) y = true :: b :: pairCode x y := by simp [pairCode]
    rw [h, pairDecode, ih]
    rfl

theorem pairCode_inj {x y x' y' : List Bool} :
    pairCode x y = pairCode x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have := congrArg pairDecode h
  simpa using this

theorem length_pairCode (x y : List Bool) :
    (pairCode x y).length = 2 * x.length + 1 + y.length := by
  simp [pairCode, List.length_flatMap]
  omega

theorem pairCode_ne_nil (x y : List Bool) : pairCode x y ≠ [] := by simp [pairCode]

theorem listCode_injective {α : Type*} {c : α → List Bool} (hc : Function.Injective c) :
    Function.Injective (listCode c) := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons b m => exact absurd h.symm (pairCode_ne_nil _ _)
  | cons a l ih =>
    intro l' h
    cases l' with
    | nil => exact absurd h (pairCode_ne_nil _ _)
    | cons b m =>
      obtain ⟨h₁, h₂⟩ := pairCode_inj.1 h
      rw [hc h₁, ih h₂]

theorem intCode_injective : Function.Injective intCode := by
  intro a b h
  simp only [intCode, List.cons.injEq, decide_eq_decide] at h
  have := congrArg Computability.decodeNat h.2
  simp only [Computability.decode_encodeNat] at this
  have := h.1
  omega

end Canon.Complexity
