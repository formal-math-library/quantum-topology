/-
Totally positive algebraic numbers.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Totally positive algebraic numbers

An algebraic number is totally positive when all its Galois conjugates are positive real
numbers. The conjugates of an element `x` of a field of characteristic zero are the complex
roots of its minimal polynomial over `ℚ`.

## Main definitions

* `IsTotallyPositiveB x`: every complex root of the minimal polynomial of `x` over `ℚ` is a
  positive real number.
-/

/-- An element `x` of a field of characteristic zero is totally positive when each of its
Galois conjugates is a positive real number: every complex root of the minimal polynomial of
`x` over `ℚ` is a positive real.

An element that is not algebraic over `ℚ` has minimal polynomial `0`, of which every complex
number is a root, so it is not totally positive.

See more: egno-tensor-categories p.198
Convention: the source's embeddings of the algebraic numbers of the field into `ℂ` send an algebraic `x` exactly to the complex roots of its minimal polynomial over `ℚ`; an element that is not algebraic over `ℚ`, outside the source's domain, is not totally positive. -/
def IsTotallyPositiveB {K : Type*} [Field K] [CharZero K] (x : K) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ x) = 0 → ∃ r : ℝ, 0 < r ∧ z = r
