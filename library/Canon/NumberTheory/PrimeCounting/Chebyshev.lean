import Canon.NumberTheory.PrimeCounting.Elementary
import Canon.NumberTheory.ArithmeticFunction.Elementary
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace Int

/-- The arithmetic progression with first term `a` and common difference `d`: the set of
integers `a + d m` for `m = 0, 1, 2, …`. It is one-sided, with least element `a`. For `d = 0` it
is the trivial progression `{a}`; the source takes `d` positive.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4,
unnumbered (prose).
Catalogue: nt-def-arithmetic-progression. -/
def arithmeticProgression (a : ℤ) (d : ℕ) : Set ℤ :=
  Set.range fun m : ℕ => a + (d : ℤ) * m

end Int

namespace Real

/-- The **prime-counting function in an arithmetic progression** `π(x; d, a)`: the number of
primes `p ∈ ℕ` with `p ≤ x` and `p ≡ a (mod d)`. It is `Real.primeCounting x` restricted to the
residue class of `a` modulo `d`, and it vanishes for `x < 2`. It is defined for all `d : ℕ` and
`a : ℤ`; at `d = 1` it is `π(x)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4,
unnumbered (prose).
Catalogue: nt-not-prime-counting-function-in-an-arithmetic-progression-x-d-a. -/
noncomputable def primeCountingAP (x : ℝ) (d : ℕ) (a : ℤ) : ℕ :=
  ((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ => (p : ℤ) ≡ a [ZMOD d]).card

end Real

namespace ArithmeticFunction

variable {R : Type*} [MonoidWithZero R]

/-- An arithmetic function `f` is **multiplicative in Stein's sense** if `f (m n) = f m * f n`
whenever `gcd(m, n) = 1`. Unlike `ArithmeticFunction.IsMultiplicative`, `f 1 = 1` is not
required. So the zero function qualifies, and over a domain these are exactly `0` and the
multiplicative functions in Mathlib's sense.

See more: Stein, *Elementary Number Theory*, Definition 2.2.6 (Multiplicative Function).
Catalogue: nt-def-multiplicative-function-2. -/
def IsWeaklyMultiplicative (f : ArithmeticFunction R) : Prop :=
  ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n

end ArithmeticFunction
