import Canon.Data.ZMod.Elementary
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.NumberTheory.FermatPsp
import Mathlib.NumberTheory.LucasLehmer

namespace Nat

/-- A *Carmichael number* is a composite natural number `n` (that is, `1 < n` and `n` is not
prime) such that `a ^ (n - 1) ≡ 1 (mod n)` for every base `a` coprime to `n`: `n` passes
Mathlib's Fermat test `Nat.ProbablePrime n a` to every coprime base.
See more: Stein, *Elementary Number Theory*, p. 37, prose (definition of Carmichael number).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, p. 308, unnumbered
(prose following Theorem 10.1).
See more: Agrawal–Kayal–Saxena, *PRIMES is in P*, p. 781, parenthetical.
Catalogue: nt-def-carmichael-number. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬n.Prime ∧ ∀ a : ℕ, a.Coprime n → n.ProbablePrime a

/-- One run of the Miller–Rabin test on `n` with base `a`: write `n − 1 = 2^k m` with `m` odd,
set `b = a^m` in `ZMod n`; output `true` (⸢probably prime⸣) if `b = ±1` or if `b^(2^r) = −1` for
some `r` with `1 ≤ r ≤ k − 1`, and `false` (⸢definitely composite⸣) otherwise. The source's
hypotheses `n ≥ 5` and `1 < a < n` are not imposed here.
See more: Stein, *Elementary Number Theory*, Algorithm 2.4.4 (Miller–Rabin primality test).
Catalogue: nt-con-miller-rabin-primality-test. -/
def millerRabinTest (n a : ℕ) : Bool :=
  let k := padicValNat 2 (n - 1)
  let b : ZMod n := (a : ZMod n) ^ divMaxPow (n - 1) 2
  decide (b = 1 ∨ b = -1 ∨ ∃ r < k, 1 ≤ r ∧ b ^ 2 ^ r = -1)

/-- A *Mersenne prime* is a prime number of the form `2^q − 1` (Mathlib's `mersenne q`) for some
natural number `q`.
See more: Stein, *Elementary Number Theory*, §1.2.3, unnumbered, prose.
Catalogue: nt-def-mersenne-prime. -/
def IsMersennePrime (n : ℕ) : Prop :=
  n.Prime ∧ ∃ q : ℕ, mersenne q = n

end Nat
