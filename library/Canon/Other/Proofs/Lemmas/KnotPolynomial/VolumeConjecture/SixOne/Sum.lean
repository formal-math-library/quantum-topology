import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.RootOfUnity

/-!
# The double sum of the knot `6₁`

At `q = exp (2π i / N)` the normalised coloured Jones polynomial of the twist knot `6₁` is a
double sum over `0 ≤ k ≤ n < N` of q-Pochhammer symbols. Its growth in `N` is the analytic half of
the volume conjecture for `6₁`.

## Main definitions

* `Canon.SixOne.summand`
* `Canon.SixOne.kashaevSum`
-/

noncomputable section

open Complex Finset

namespace Canon.SixOne

open QuantumDilog (root)

/-- A summand of the double sum of `6₁`: `|(q)_n|² [n, k] q ^ (-k (n + 1))`, the Gaussian binomial
coefficient being written by q-Pochhammer symbols. -/
def summand (N n k : ℕ) : ℂ :=
  qPochhammer (root N) n * qPochhammer (root N)⁻¹ n *
    (qPochhammer (root N) n / (qPochhammer (root N) k * qPochhammer (root N) (n - k))) *
      (root N ^ (k * (n + 1)))⁻¹

/-- The double sum of `6₁`. -/
def kashaevSum (N : ℕ) : ℂ := ∑ n ∈ range N, ∑ k ∈ range (n + 1), summand N n k

end Canon.SixOne

end
