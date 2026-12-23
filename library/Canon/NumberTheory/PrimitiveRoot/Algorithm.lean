import Canon.Computability.Probabilistic.Complexity
import Canon.NumberTheory.PrimitiveRoot.Elementary
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.PrimeFin

namespace EuclideanDomain

variable {R : Type*} [EuclideanDomain R] [DecidableEq R]

attribute [local instance] EuclideanDomain.wellFoundedRelation

/-- The rows of `EEA` from the consecutive rows `(r, s, t)`, `(r', s', t')`: stop after the row with
`r' = 0`; otherwise, with `q = r / r'`, the next row is `(r % r', s − q s', t − q t')`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §17.5, unnumbered
notation.
Catalogue: nt-not-extended-euclidean-algorithm-remainder-b-zout-coefficient-se. -/
def xgcdTraceAux (r s t r' s' t' : R) : List (R × R × R) :=
  if hr' : r' = 0 then [(r, s, t), (r', s', t')]
  else
    have _ := mod_lt r hr'
    (r, s, t) :: xgcdTraceAux r' s' t' (r % r') (s - r / r' * s') (t - r / r' * t')
termination_by r'

/-- `EEA(g, h)`: the remainder and Bézout-coefficient rows `(r_i, s_i, t_i)`, `i = 0, …, λ + 1`, of
the extended Euclidean algorithm on `(g, h)`: `(r_0, s_0, t_0) = (g, 1, 0)`,
`(r_1, s_1, t_1) = (h, 0, 1)`, `r_{i+1} = r_{i−1} − r_i q_i` with `q_i = r_{i−1} / r_i` (likewise
`s`, `t`), and `r_{λ+1} = 0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §17.5, unnumbered
notation.
Catalogue: nt-not-extended-euclidean-algorithm-remainder-b-zout-coefficient-se. -/
def xgcdTrace (g h : R) : List (R × R × R) := xgcdTraceAux g 1 0 h 0 1

end EuclideanDomain

namespace Nat

/-- A *Sophie Germain prime* is a prime `p` such that `2p + 1` is also prime.
See more: Agrawal–Kayal–Saxena, PRIMES is in P, p. 782, parenthetical.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §5.5.5, unnumbered.
Catalogue: nt-def-sophie-germain-prime. -/
def IsSophieGermainPrime (p : ℕ) : Prop := p.Prime ∧ (2 * p + 1).Prime

end Nat

namespace ZMod

open Computability ProbabilisticExecution

/-- Steps (3)–(4) of the primitive root search with `k` candidates left: output the first
`a, a + 1, …` with `a^((p−1)/q) ≠ 1` in `ℤ_p` for every `q ∈ qs`; `a + k` if the fuel runs out.
See more: Stein, Elementary Number Theory, Algorithm 2.5.16 (Primitive Root).
Catalogue: nt-con-algorithm-to-compute-the-smallest-primitive-root-modulo-a-pr. -/
def primitiveRootSearch (p : ℕ) (qs : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a =>
    if ∀ q ∈ qs, (a : ZMod p) ^ ((p - 1) / q) ≠ 1 then a else primitiveRootSearch p qs k (a + 1)

/-- The smallest positive primitive root modulo a prime `p`: `1` if `p = 2`; otherwise compute the
prime divisors `q` of `p − 1` and test `a = 2, 3, …` until `a^((p−1)/q) ≢ 1 (mod p)` for every `q`.
The `p − 2` candidates `2, …, p − 1` suffice for prime `p`; off primes the value is junk.
See more: Stein, Elementary Number Theory, Algorithm 2.5.16 (Primitive Root).
Catalogue: nt-con-algorithm-to-compute-the-smallest-primitive-root-modulo-a-pr. -/
def smallestPrimitiveRoot (p : ℕ) : ℕ :=
  if p = 2 then 1 else primitiveRootSearch p (p - 1).primeFactors (p - 2) 2

/-- For a prime `p` with `(p − 1)/2` prime: output `2` if `2` has order `p − 1` in `(ℤ/pℤ)^*`,
and `-2` otherwise (then `2` has order `(p − 1)/2` and `-2` has order `p − 1`).
See more: Stein, Elementary Number Theory, §3.2.2, unnumbered algorithm.
Catalogue: nt-con-finding-a-generator-of-z-pz-modulo-a-safe-prime-using-2-or-2. -/
noncomputable def safePrimeGenerator (p : ℕ) : ZMod p :=
  if orderOf (2 : ZMod p) = p - 1 then 2 else -2

/-- Shoup's generator algorithm for `ℤ_p^*`, run on the factorisation `fac = [(q_i, e_i)]` of
`p − 1` and the stream `αs` of random choices: for each `i`, consume choices `α` until
`α^((p−1)/q_i) ≠ 1`, set `γ_i = α^((p−1)/q_i^{e_i})`; output `∏ γ_i`, or `none` if `αs` runs out.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §11.1, unnumbered
algorithm.
Catalogue: nt-con-probabilistic-algorithm-to-construct-a-generator-of-z-p. -/
def randomGeneratorRun (p : ℕ) : List (ℕ × ℕ) → List (ZMod p)ˣ → Option (ZMod p)ˣ
  | [], _ => some 1
  | (q, e) :: fac, αs =>
    match αs.dropWhile fun α => α ^ ((p - 1) / q) = 1 with
    | [] => none
    | α :: rest => (randomGeneratorRun p fac rest).map (α ^ ((p - 1) / q ^ e) * ·)

/-- Shoup's trial-and-error square root of `-1` modulo a prime `p ≡ 1 (mod 4)`: repeat
`γ ← ℤ_p^*` (uniform: `γ ← ℤ_p` until `γ ≠ 0`), `β ← γ^((p−1)/4)` until `β² = −1`; output `β`.
The comparisons cost one step each; the power is taken at no declared cost. For `p ≡ 3 (mod 4)`
no path halts.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §4.5, unnumbered
(trial-and-error algorithm, pp. 87–88).
Catalogue: nt-con-trial-and-error-algorithm-for-a-square-root-of-1-modulo-p. -/
noncomputable def sqrtNegOneTrial (p : ℕ) : ProbabilisticExecution (ZMod p) :=
  rejectionSampling
    ((rejectionSampling (uniformZMod p) fun γ => deterministic 1 (decide (γ ≠ 0))).map
      fun γ => γ ^ ((p - 1) / 4))
    fun β => deterministic 1 (decide (β ^ 2 = -1))

/-- Steps (2)–(4) of the two-squares algorithm on a square root `β` of `-1` modulo `p`: with
`b = rep(β)` and `r* = ⌊√p⌋ + 1`, take the first row `(r_j, s_j, t_j)` of `EEA(p, b)` with
`r_j < r*` and output `(r, t) = (r_j, t_j)` (Shoup's Theorem 4.7; `t` may be negative).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §4.5, unnumbered
(algorithm, p. 88).
Catalogue: nt-con-algorithm-for-an-effective-two-squares-decomposition-of-a-pr. -/
def twoSquaresOfSqrtNegOne (p : ℕ) (β : ZMod p) : Option (ℤ × ℤ) :=
  ((EuclideanDomain.xgcdTrace (p : ℤ) (β.val : ℤ)).find? fun x => x.1 < ((p.sqrt + 1 : ℕ) : ℤ)).map
    fun x => (x.1, x.2.2)

/-- The two-squares algorithm for a prime `p ≡ 1 (mod 4)`: find `β` with `β² = −1` by
`sqrtNegOneTrial`, then run `twoSquaresOfSqrtNegOne` on it (its steps are not counted).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §4.5, unnumbered
(algorithm, p. 88).
Catalogue: nt-con-algorithm-for-an-effective-two-squares-decomposition-of-a-pr. -/
noncomputable def twoSquaresDecomposition (p : ℕ) : ProbabilisticExecution (Option (ℤ × ℤ)) :=
  (sqrtNegOneTrial p).map (twoSquaresOfSqrtNegOne p)

end ZMod
