/-
Gaussian binomial coefficients with an integer upper entry, balanced and unbalanced.
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.SharedLemmasB.GaussianBinomials
import Canon.Other.Proofs.QuantumGroup.SpecialisationModule
import Canon.QuantumGroup.RestrictedWeight

/-!
# Gaussian binomial coefficients with an integer upper entry

`Canon.qChoose v m t` is symmetric under `v ↦ v⁻¹`, while `qBinomial q m t` is a polynomial in `q`
for `m ≥ 0`. At `q = v ^ 2` they differ by the power `v ^ (t (m - t))`.

## Main results

* `Published3.Links.GaussianBinomial.qBinomial_sq_eq`: the two coefficients compared, for every
  integer `m`.
* `Published3.Links.GaussianBinomial.qChoose_eq_balancedBinomial`: the same coefficient as
  `balancedBinomial v m t`.
-/

namespace Published3.Links.GaussianBinomial

private theorem two_mul_choose_two (t : ℕ) : 2 * (t.choose 2 : ℤ) = t * (t - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.choose_succ_succ' t 1, Nat.choose_one_right]
    push_cast
    linear_combination ih

variable {R : Type*} [CommRing R] (v : Rˣ) (m : ℤ) (t : ℕ)

/-- The Gaussian binomial coefficient at `v ^ 2` is `v ^ (t (m - t))` times the symmetric one
at `v`. -/
theorem qBinomial_sq_eq :
    qBinomial (v ^ 2) m t = ((v ^ ((t : ℤ) * (m - t)) : Rˣ) : R) * Canon.qChoose v m t := by
  rcases m with a | a
  · rw [Canon.qChoose, if_pos (by simp), QuantumGroup.otherQBinom_eq]
    exact SharedLemmasB.GaussianBinomials.qBinomial_sq v a t
  · have h : ((t : ℤ) - Int.negSucc a - 1).toNat = a + t := by omega
    rw [Canon.qChoose, if_neg (by simp), QuantumGroup.otherQBinom_eq, h, qBinomial,
      SharedLemmasB.GaussianBinomials.qBinomialNat_sq, mul_left_comm _ ((-1 : R) ^ t), mul_assoc,
      ← mul_assoc (Units.val _) (Units.val _), ← Units.val_mul, ← zpow_natCast v 2, ← zpow_mul,
      ← zpow_add, Int.negSucc_eq]
    congr 5
    push_cast
    linear_combination -two_mul_choose_two t

/-- The symmetric Gaussian binomial coefficients of the two parts of the library agree. -/
theorem qChoose_eq_balancedBinomial : Canon.qChoose v m t = balancedBinomial v m t := by
  rw [balancedBinomial, qBinomial_sq_eq, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  simp

/-- The Gaussian binomial coefficients by which weight spaces are defined agree. -/
theorem qChoose_eq_qBinomialInt : Canon.qChoose v m t = QuantumGroup.qBinomialInt v m t := by
  have h (hm : ¬0 ≤ m) : ((t : ℤ) - m - 1).toNat = (-m).toNat + t - 1 := by omega
  simp only [Canon.qChoose, QuantumGroup.qBinomialInt, QuantumGroup.otherQBinom_eq]
  split_ifs with hm
  · rfl
  · rw [h hm]

end Published3.Links.GaussianBinomial
