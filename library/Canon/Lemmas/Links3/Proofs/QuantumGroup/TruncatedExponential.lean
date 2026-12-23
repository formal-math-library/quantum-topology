import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.QExponential
import Canon.Published3.QuantumGroup.TruncatedQExponential
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The finite `q`-exponential of rank one

The proofs on the R-matrix of quantum `sl₂` use finite sums `∑ c n • w ^ n` with coefficients such
that `c 0 = 1` and `c (n + 1) (1 + p + ⋯ + p ^ n) = δ c n`.  Over a field such a sum is the official
truncated `q`-exponential with base `p` of `δ w`.

## Main results

* `qexp_eq_truncatedQExp`: the sums in the proofs.
* `qexp_X_eq_truncatedQExp_iff`: other coefficients do not give the `q`-exponential.
-/

namespace Published3.Links.TruncatedExponential

open Canon.RankOneQExponential Finset

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {p δ : k} {c : ℕ → k} {N : ℕ}

/-- The official truncated `q`-exponential of `δ w` in terms of its coefficients. -/
theorem truncatedQExp_smul (w : A) : truncatedQExp p N (δ • w) =
    qexp (fun n => (∏ j ∈ range n, geom p (j + 1))⁻¹ * δ ^ n) N w :=
  sum_congr rfl fun n _ => by rw [smul_pow, smul_smul]; rfl

/-- **The finite `q`-exponential.**  With the coefficients of the proofs, over a field, the sum is
the official truncated `q`-exponential with base `p` of `δ w`. -/
theorem qexp_eq_truncatedQExp (hc : ∀ n, c (n + 1) * geom p (n + 1) = δ * c n) (h0 : c 0 = 1)
    (hg : ∀ n, IsUnit (geom p (n + 1))) (w : A) :
    qexp c N w = truncatedQExp p N (δ • w) := by
  rw [truncatedQExp_smul]
  congr 1
  funext n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [eq_div_of_mul_eq (hg n).ne_zero (hc n), ih, prod_range_succ, mul_inv, pow_succ]
    ring

/-- In a polynomial ring the sum with coefficients `c` at the variable `X` is the official truncated
`q`-exponential of `δ X` only if `c n` is `δ ^ n` divided by the `q`-factorial. -/
theorem qexp_X_eq_truncatedQExp_iff :
    qexp c N (Polynomial.X : Polynomial k) = truncatedQExp p N (δ • Polynomial.X) ↔
      ∀ n < N, c n = (∏ j ∈ range n, geom p (j + 1))⁻¹ * δ ^ n := by
  rw [truncatedQExp_smul]
  refine ⟨fun h n hn => ?_, fun h => sum_congr rfl fun n hn => by rw [h n (mem_range.1 hn)]⟩
  simpa [qexp, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, hn] using
    congrArg (Polynomial.coeff · n) h

end Published3.Links.TruncatedExponential
