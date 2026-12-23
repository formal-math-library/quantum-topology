import Canon.Computability.Probabilistic.Basic
import Canon.NumberTheory.PrimalityTest.Probabilistic

open scoped ENNReal
open Computability Computability.ProbabilisticExecution

namespace Nat

/-- An `ℓ`-bit prime: a prime number `n` in the interval `[2^(ℓ−1), 2^ℓ)`, i.e. a prime whose
binary representation has exactly `ℓ` digits. The source takes `ℓ ≥ 2`; for `ℓ = 1` the interval
is `{1}` and for `ℓ = 0` (where `ℓ − 1 = 0` in `ℕ`) it is empty, so there are no `0`- or `1`-bit
primes.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.3.3, unnumbered,
prose.
Catalogue: nt-def-bit-prime. -/
def IsBitPrime (ℓ n : ℕ) : Prop := n.Prime ∧ 2 ^ (ℓ - 1) ≤ n ∧ n < 2 ^ ℓ

/-- Algorithm RP on input `m`, with primality test `isPrime`: repeat `n ← {2, …, m}`
(`uniformIcc 2 m`, Algorithm RN on `m − 1` shifted by `2`) until `isPrime n` answers `true`;
output `n`. Each round costs the draw and the steps of the test. The source takes `m ≥ 2` and a
deterministic `isPrime` deciding primality; here the test is any execution family, and its
properties are hypotheses of the statements. For `m < 2` the set `{2, …, m}` is empty and the
execution never halts.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.4, Algorithm RP.
Catalogue: nt-con-rejection-sampling-of-a-random-prime. -/
noncomputable def randomPrimeLE (isPrime : ℕ → ProbabilisticExecution Bool) (m : ℕ) :
    ProbabilisticExecution ℕ :=
  rejectionSampling ((uniformIcc 2 m).map Int.toNat) isPrime

/-- Algorithm RP′ on input `ℓ`, with primality test `isPrime`: repeat
`n ← {2^(ℓ−1), …, 2^ℓ − 1}` (`uniformIcc`) until `isPrime n` answers `true`; output `n`. It is
Algorithm RP restricted to the `ℓ`-bit integers. The source takes `ℓ ≥ 2`; for `ℓ = 0` the
interval is empty and the execution never halts, and for `ℓ = 1` it is `{1}`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.3.3,
Algorithm RP′, unnumbered.
Catalogue: nt-con-algorithm-rp-random-bit-prime-generation. -/
noncomputable def randomBitPrime (isPrime : ℕ → ProbabilisticExecution Bool) (ℓ : ℕ) :
    ProbabilisticExecution ℕ :=
  rejectionSampling ((uniformIcc (2 ^ (ℓ - 1)) (2 ^ ℓ - 1)).map Int.toNat) isPrime

/-- The error probability `γ′(ℓ, k)` of the random prime generation algorithm RP′ when its
primality test `IsPrime` is implemented as `MR(·, k)` (`Nat.millerRabinRepeated`): the
probability that the output is composite (`n > 1` and not prime). It is the path sum of
`2^{-|ω|}` over the halting paths `ω` whose output is composite, so it is the probability of a
composite output under the output distribution when RP′ halts with probability `1` (as it does
for `ℓ ≥ 2`). The source takes `ℓ ≥ 2` and `k ≥ 1`; the definition is read verbatim for every
`ℓ, k`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.3.3, unnumbered,
prose.
Catalogue: nt-def-error-probability-of-algorithm-rp. -/
noncomputable def randomBitPrimeErrorProb (ℓ k : ℕ) : ℝ≥0∞ :=
  let p := randomBitPrime (fun n => millerRabinRepeated n k) ℓ
  ∑' ω : p.sampleSpace, if 1 < p.output ω ∧ ¬(p.output ω).Prime then pathProb ω else 0

/-- A probabilistic primality test `isPrime` has one-sided error `ε`: on every prime input `n` it
always outputs `true` (it halts with probability `1` and every halting path outputs `true`),
and on every composite input `n` (`n > 1`, not prime) the probability that it halts with output
`true` is at most `ε`. The inputs `0` and `1`, neither prime nor composite, are unconstrained.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.4.1, unnumbered,
prose (defining one-sided error).
Catalogue: nt-def-one-sided-error. -/
def HasOneSidedError (isPrime : ℕ → ProbabilisticExecution Bool) (ε : ℝ≥0∞) : Prop :=
  (∀ n, n.Prime → (isPrime n).haltingProb = 1 ∧
      ∀ ω : (isPrime n).sampleSpace, (isPrime n).output ω = true) ∧
    ∀ n, 1 < n → ¬n.Prime →
      (∑' ω : (isPrime n).sampleSpace,
        if (isPrime n).output ω = true then pathProb ω else 0) ≤ ε

end Nat
