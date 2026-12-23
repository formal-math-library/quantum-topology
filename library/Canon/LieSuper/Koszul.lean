/-
The Koszul sign of a word and the ordered product along a word.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Koszul signs of words

Two operations on words (lists of letters) that enter the universal weight system of a metrized
Lie superalgebra (`LieSuper.universalWeightSystem` in `Canon.LieSuper.WeightSystem`).

## Main definitions

* `LieSuper.sign`: the sign `(-1) ^ k` of a degree `k` in `ZMod 2`.
* `LieSuper.koszul`: the Koszul exponent of a list of letters with degrees.
* `LieSuper.wordProd`: the ordered product along a word.
-/

namespace LieSuper

/-- The sign `(-1) ^ k` for a degree `k` in `ZMod 2`. -/
def sign (R : Type*) [Ring R] (k : ZMod 2) : R :=
  (-1) ^ k.val

/-- The Koszul exponent of a list of letters with degrees: the number, modulo two, of pairs of
places `s < t` of the list such that the letter at `t` is smaller than the letter at `s` and both
degrees are odd. It is the parity of the number of exchanges of neighbouring odd letters needed
to sort the list by its letters. -/
def koszul {α : Type*} [LinearOrder α] : List (α × ZMod 2) → ZMod 2
  | [] => 0
  | x :: l => x.2 * ((l.filter fun y => y.1 < x.1).map Prod.snd).sum + koszul l

/-- The ordered product along a word: the letter `a` contributes the factor `x a` where it is
followed by another occurrence of `a`, and the factor `y a` at its last occurrence. In a word in
which every letter occurs twice these are the first and the second occurrence. -/
def wordProd {α A : Type*} [DecidableEq α] [Monoid A] (x y : α → A) : List α → A
  | [] => 1
  | a :: w => (if a ∈ w then x a else y a) * wordProd x y w

end LieSuper
