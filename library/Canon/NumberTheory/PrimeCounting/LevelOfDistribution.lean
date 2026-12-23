import Canon.NumberTheory.PrimeCounting.Elementary
import Canon.NumberTheory.PrimeCounting.Chebyshev
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient

open Asymptotics Filter

namespace Real

/-- The **error sum of the primes in arithmetic progressions** up to modulus `Q`:
`Σ_{1 ≤ q ≤ Q} max_{(a,q)=1} |π(x; q, a) − π(x)/φ(q)|`, the left side of Maynard's (1.3) with
the cutoff `x^θ` replaced by `Q`. The maximum runs over the residues `0 ≤ a < q` coprime to `q`.
The sum is empty for `Q < 1`, and the term `q = 1` is `0`.

See more: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), §1, (1.3) and
footnote 1.
Catalogue: nt-def-level-of-distribution-of-the-primes. -/
noncomputable def primeCountingAPErrorSum (x Q : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
    ((((Finset.range q).filter fun a : ℕ => a.Coprime q).sup fun a : ℕ =>
      nnabs ((primeCountingAP x q a : ℝ) - (primeCounting x : ℝ) / (q.totient : ℝ)) : NNReal) : ℝ)

end Real

/-- The primes have **level of distribution `θ`** (Maynard's (1.3)): for every `A > 0`,
`Σ_{q ≤ x^θ} max_{(a,q)=1} |π(x; q, a) − π(x)/φ(q)| ≪_A x / (log x)^A` as `x → ∞`. The source
takes `θ > 0`. The same formula holds for every `θ ≤ 0`, where the sum vanishes for `x ≥ 1`.

See more: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), §1, (1.3) and
footnote 1.
Catalogue: nt-def-level-of-distribution-of-the-primes. -/
def PrimesHaveLevelOfDistribution (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A →
    (fun x : ℝ => Real.primeCountingAPErrorSum x (x ^ θ)) =O[atTop]
      fun x : ℝ => x / Real.log x ^ A

/-- The **Elliott–Halberstam conjecture**, as a hypothesis: the primes have level of
distribution `θ` for every `θ < 1`. It is the hypothesis of Maynard's Theorem 1.4.

See more: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), §1, p. 2 and
Theorem 1.4.
Catalogue: nt-def-elliott-halberstam-hypothesis. -/
def ElliottHalberstamConjecture : Prop :=
  ∀ θ : ℝ, θ < 1 → PrimesHaveLevelOfDistribution θ
