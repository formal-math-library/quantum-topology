/-
Kashaev's sum for the knot `6₁` and the dilogarithm of its asymptotics.
-/
import Canon.Lemmas.Links3.KashaevInvariant.SixOne
import Canon.Lemmas.Links3.Proofs.ColoredJones.CrossingWeight
import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Sum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Classical

/-!
# Kashaev's sum for the knot `6₁`

The proof of the volume conjecture for the knot `6₁` estimates a double sum with Gaussian binomial
coefficients, written as quotients, at the root of unity `exp (2πi / N)`. It is the official value
of Kashaev's invariant for the mirror image of the knot. The estimates use a contour integral, which
is the dilogarithm in the coordinate of the exponential function.

## Main results

* `Published3.Links.SixOne.kashaevSum_eq`: the double sum.
* `Published3.Links.SixOne.summand_eq`: its terms.
* `Published3.Links.SixOne.dilog_eq`: the dilogarithm.
-/

namespace Published3.Links.SixOne

open Complex ComplexConjugate KashaevInvariant
open scoped Real

/-- The product `(ω)_n` and its conjugate. -/
theorem qPochhammer_mul_inv (N n : ℕ) :
    Canon.qPochhammer (Canon.QuantumDilog.root N) n *
      Canon.qPochhammer (Canon.QuantumDilog.root N)⁻¹ n =
        ‖qPochhammerSelf (expPrimitiveRoot N) n‖ ^ 2 := by
  have h : ‖expPrimitiveRoot N‖ = 1 := by
    rw [expPrimitiveRoot, norm_exp]
    simp
  rw [qPochhammer_eq_qPochhammerSelf, qPochhammer_eq_qPochhammerSelf, ← mul_conj',
    conj_qPochhammerSelf h]
  rfl

/-- **Kashaev's sum for `6₁`.** The double sum of the proof is the complex conjugate of the official
value, which is the value for the mirror image of the knot. -/
theorem kashaevSum_eq (N : ℕ) : Canon.SixOne.kashaevSum N = conj (sixOne N) := by
  rw [conj_sixOne]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Canon.SixOne.summand, qPochhammer_mul_inv]
  simp only [qPochhammer_eq_qPochhammerSelf]
  rfl

/-- The Gaussian binomial coefficient and the products `(q)_n`. -/
theorem qBinomial_mul_qPochhammerSelf {R : Type*} [CommRing R] (u : Rˣ) (m k : ℕ) :
    qBinomial u ((m + k : ℕ) : ℤ) k * (qPochhammerSelf (u : R) k * qPochhammerSelf (u : R) m) =
      qPochhammerSelf (u : R) (m + k) := by
  have h := QuantumSl2.qFallingProd_eq_qBinomialNat_mul u (m + k) k
  have h1 := CrossingWeight.qFallingProd_mul_qPochhammerSelf u m k
  have h2 := CrossingWeight.qFallingProd_mul_qPochhammerSelf u 0 k
  rw [zero_add, qPochhammerSelf_zero, mul_one] at h2
  rw [h, h2] at h1
  have h3 : (-1 : R) ^ k * (-1) ^ k = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  change qBinomialNat u (m + k) k * _ = _
  linear_combination (-1 : R) ^ k * h1 + (qPochhammerSelf (u : R) (m + k) - qBinomialNat u (m + k) k *
    (qPochhammerSelf (u : R) k * qPochhammerSelf (u : R) m)) * h3

/-- **The terms of the double sum.** For `k ≤ n` and `ω = exp (2πi / N)` the term is
`|(ω)_n|² ω ^ (-k (n + 1))` times the official Gaussian binomial coefficient of `n` and `k`. -/
theorem summand_eq {N n k : ℕ} (hk : k ≤ n) {u : ℂˣ} (hu : (u : ℂ) = expPrimitiveRoot N) :
    Canon.SixOne.summand N n k =
      ‖qPochhammerSelf (u : ℂ) n‖ ^ 2 * qBinomial u n k * ((u : ℂ) ^ (k * (n + 1)))⁻¹ := by
  rw [Canon.SixOne.summand, qPochhammer_mul_inv, hu]
  simp only [qPochhammer_eq_qPochhammerSelf]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := qBinomial_mul_qPochhammerSelf u m k
  rw [hu] at h
  change _ * (qPochhammerSelf (expPrimitiveRoot N) (m + k) / (qPochhammerSelf (expPrimitiveRoot N) k *
    qPochhammerSelf (expPrimitiveRoot N) (m + k - k))) * _ = _
  rw [Nat.add_sub_cancel]
  rcases eq_or_ne (qPochhammerSelf (expPrimitiveRoot N) (m + k)) 0 with h0 | h0
  · simp [h0]
  · rw [← h, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (h.symm ▸ h0))]
    rfl

/-- **The dilogarithm.** On the strip `0 < Re t < 1` the contour integral of the proof is
`Li₂ (exp (2πi t)) / (2πi)`. -/
theorem dilog_eq {t : ℂ} (h0 : 0 < t.re) (h1 : t.re < 1) :
    Canon.QuantumDilog.dilog t = Complex.dilog (exp (2 * π * I * t)) / (2 * π * I) := by
  rw [eq_div_iff two_pi_I_ne_zero, mul_comm, VolumeConjecture.Expansion.two_pi_I_mul_dilog h0 h1]

end Published3.Links.SixOne
