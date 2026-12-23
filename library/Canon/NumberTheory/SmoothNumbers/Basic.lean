import Canon.Analysis.Asymptotics.Elementary
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.SmoothNumbers

namespace Nat

/-- A natural number `m` is *`y`-smooth* (for a real bound `y`) if `m` is positive and every prime
divisor of `m` is at most `y`. It is Mathlib's `m ∈ Nat.smoothNumbers (⌊y⌋₊ + 1)`, whose bound is
strict and natural.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §15.1, unnumbered,
prose.
See more: Buhler–Stevenhagen (eds.), *Algorithmic Number Theory*, MSRI Publ. 44, pp. 13–14, prose.
Catalogue: nt-def-smooth-number. -/
def IsSmooth (y : ℝ) (m : ℕ) : Prop :=
  m ∈ smoothNumbers (⌊y⌋₊ + 1)

/-- *de Bruijn's function* `Ψ(y, x)`: the number of `y`-smooth integers in `{1, …, ⌊x⌋}`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §15.1, unnumbered,
prose.
Catalogue: nt-not-de-bruijn-s-psi-function. -/
noncomputable def deBruijnPsi (y x : ℝ) : ℕ :=
  (smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)).card

/-- The *`y`-smooth part* of `n`: the product of the prime powers `q ^ e` exactly dividing `n`
with `q ≤ y`. Shoup's `Q_p(y)` is `Nat.smoothPart y (p - 1)`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Exercise 11.13,
unnumbered notation.
Catalogue: nt-not-qp-y-product-of-small-prime-power-factors-of-p-1. -/
noncomputable def smoothPart (y : ℝ) (n : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ y), q ^ n.factorization q

/-- The product of the distinct primes `q ≤ y` dividing `n`, each taken once (the radical of
`Nat.smoothPart y n`). Shoup's `Q′_p(y)` is `Nat.smoothRadical y (p - 1)`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Exercise 11.14,
unnumbered notation.
Catalogue: nt-not-q-p-y-product-of-small-prime-factors-of-p-1-without-multipli. -/
noncomputable def smoothRadical (y : ℝ) (n : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ y), q

/-- The *greatest prime divisor* `P(m)` of `m`: the largest prime factor of `m` for `m ≥ 2`, and
`1` for `m = 1` (and, as a junk value, for `m = 0`).
See more: Agrawal–Kayal–Saxena, *PRIMES is in P*, §5, unnumbered, prose (p. 790).
Catalogue: nt-not-greatest-prime-divisor-p-m. -/
def greatestPrimeFactor (m : ℕ) : ℕ :=
  max 1 (m.primeFactors.sup id)

/-- The sources' `y`-smoothness is Mathlib's `smoothNumbers` at the bound `⌊y⌋₊ + 1`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §15.1, unnumbered,
prose.
See more: Buhler–Stevenhagen (eds.), *Algorithmic Number Theory*, MSRI Publ. 44, pp. 13–14, prose.
Catalogue: nt-def-smooth-number. -/
@[simp]
theorem isSmooth_iff_mem_smoothNumbers (y : ℝ) (m : ℕ) :
    IsSmooth y m ↔ m ∈ smoothNumbers (⌊y⌋₊ + 1) :=
  Iff.rfl

end Nat

namespace Real

/-- The *subexponential function* `L(x) = exp(√(log x · log log x))` (for `x > e` in the sources;
equal to `1` for `1 ≤ x ≤ e`). It grows faster than every power of `log x` and slower than every
positive power of `x`.
See more: Lenstra, *Factoring integers with elliptic curves*, Ann. of Math. 126 (1987), p. 670,
unnumbered.
See more: Buhler–Stevenhagen (eds.), *Algorithmic Number Theory*, MSRI Publ. 44, p. 18, prose.
Catalogue: nt-not-l-notation-subexponential-complexity-function. -/
noncomputable def subexponentialL (x : ℝ) : ℝ :=
  exp (√(log x * log (log x)))

end Real
