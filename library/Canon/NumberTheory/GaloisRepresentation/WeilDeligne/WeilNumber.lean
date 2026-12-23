import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

namespace ComplementaryLemmas.FontaineOuyang

/-- `α` is a Weil number of weight `w` relative to a finite field with `q` elements, as Fontaine and
Ouyang define it: `qⁱ α` is an algebraic integer for some `i ∈ ℕ`, and `α` has absolute value
`q ^ (w / 2)` in every embedding into `ℂ`. The second condition is the library's `IsWeilNumber`,
which follows a source that leaves out the first. The source takes `α` from an algebraic closure of
`ℚ`; here it lies in any field `K` of characteristic zero.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 1.15. -/
structure IsWeilNumber {K : Type*} [Field K] [CharZero K] (q : ℕ) (w : ℤ) (α : K) : Prop where
  /-- Some multiple `qⁱ α` is an algebraic integer. -/
  exists_isIntegral : ∃ i : ℕ, IsIntegral ℤ ((q : K) ^ i * α)
  /-- Every complex conjugate of `α` has absolute value `q ^ (w / 2)`. -/
  isWeilNumber : _root_.IsWeilNumber q w α

end ComplementaryLemmas.FontaineOuyang
