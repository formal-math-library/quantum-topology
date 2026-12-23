/-
The quantum Serre relations written with divided powers.
-/
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The quantum Serre relations with divided powers

The quantum Serre element of `Canon.QuantumGroup.Basic` has Gaussian binomial coefficients.  When
no quantum factorial vanishes it is zero exactly when the alternating sum
`∑ (-1) ^ a x^(a) y x^(b)`, `a + b = n`, of products of divided powers is
(`QuantumGroup.qSerre_eq_zero_iff_sum_dividedPower`).
-/

namespace QuantumGroup

/-- The quantum Serre element vanishes exactly when the alternating sum of the products
`x^(a) y x^(b)`, `a + b = n`, with divided powers does. -/
theorem qSerre_eq_zero_iff_sum_dividedPower {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {v : kˣ} (hv : ∀ n, qFactorial v n ≠ 0) (n : ℕ) (x y : A) :
    qSerre k v n x y = 0 ↔
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (-1 : k) ^ p.1 • (dividedPowerB v x p.1 * y * dividedPowerB v x p.2) = 0 := by
  have h : qSerre k v n x y = ((-1 : k) ^ n * qFactorial v n) •
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (-1 : k) ^ p.1 • (dividedPowerB v x p.1 * y * dividedPowerB v x p.2) := by
    rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      qSerre, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    show _ = ((-1 : k) ^ n * qFactorial v n) •
      (-1 : k) ^ (n - l) • (dividedPowerB v x (n - l) * y * dividedPowerB v x l)
    rw [← qFactorial_smul_dividedPower v x (hv (n - l)), ← qFactorial_smul_dividedPower v x (hv l),
      ← qBinomial_mul_qFactorial v hl']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl'
    rw [Nat.add_sub_cancel_left, pow_add]
    linear_combination (-(-1 : k) ^ l * (qBinomial v (l + m) l * qFactorial v l * qFactorial v m)) *
      ((Even.neg_one_pow ⟨m, rfl⟩ : (-1 : k) ^ (m + m) = 1))
  rw [h, smul_eq_zero,
    or_iff_right (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (hv n))]

end QuantumGroup
