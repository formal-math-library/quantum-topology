import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace Real

/-- The **prime-counting function** of a real variable: `π(x)` is the number of primes `p ∈ ℕ`
with `p ≤ x`, i.e. `π(x) = #{p ∈ ℕ : p ≤ x, p prime}`. It is Mathlib's `Nat.primeCounting`
evaluated at `⌊x⌋₊`; it vanishes for `x < 2` (in particular for negative `x`), is constant on
each `[n, n + 1)`, and jumps by one at each prime.

See more: Stein, *Elementary Number Theory*, §1.2, p. 15, prose (following Question 1.2.8).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.1, unnumbered.
Catalogue: nt-def-prime-counting-function. -/
noncomputable def primeCounting (x : ℝ) : ℕ :=
  Nat.primeCounting ⌊x⌋₊

end Real
