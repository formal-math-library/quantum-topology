/-
Quantum integers and Gaussian binomial coefficients formed as quotients.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.BraidExpansion
import Canon.Lemmas.QuantumGroup.UqAtEquiv

/-!
# Quantum integers and Gaussian binomial coefficients formed as quotients

The official quantum integers and Gaussian binomial coefficients are Laurent polynomials in a unit
`v` of a commutative ring, formed without division.  The proofs on coloured HOMFLY polynomials and
on `q`-holonomic functions form them in a field, as quotients by `v - v⁻¹` and by `q`-factorials.
The two agree where these denominators do not vanish.

## Main results

In the namespace `Published3.Links.GaussianQuotients`:

* `symColourQInt_eq_iff`: the quantum integers of `m` agree exactly when `v ^ 2 ≠ 1` or `m = 0` in
  the field.
* `symBinom_eq_qBinomial`: the binomial coefficients of natural numbers.
* `zBinom_eq_balancedBinomial`, `zBinom_eq_qBinomial`: the binomial coefficients of integers,
  against the official balanced coefficient and the one in `q = v ^ 2`.
-/

noncomputable section

open Finset QHolonomic

namespace Published3.Links.GaussianQuotients

variable {K : Type*} [Field K] {v : Kˣ}

/-! ### Quantum integers -/

/-- The difference `v - v⁻¹` vanishes exactly when `v ^ 2 = 1`. -/
theorem val_sub_val_inv_eq_zero_iff : (v : K) - ((v⁻¹ : Kˣ) : K) = 0 ↔ v ^ 2 = 1 := by
  rw [sub_eq_zero, Units.val_inj, eq_inv_iff_mul_eq_one, pow_two]

/-- For `v ^ 2 ≠ 1` the quotient `(v ^ m - v ^ (-m)) / (v - v⁻¹)` is the official quantum
integer. -/
theorem symColourQInt_eq (hv : v ^ 2 ≠ 1) (m : ℤ) :
    Homfly.SymColour.qInt v m = QuantumGroup.qInt v m := by
  rw [Homfly.SymColour.qInt, ← QuantumGroup.sub_inv_mul_qInt,
    mul_div_cancel_left₀ _ (mt val_sub_val_inv_eq_zero_iff.1 hv)]

/-- For `v ^ 2 = 1` the official quantum integer of `m` is `v ^ (m - 1) m`. -/
theorem qInt_eq_mul_of_sq_eq_one (hv : v ^ 2 = 1) (m : ℤ) :
    QuantumGroup.qInt v m = ((v ^ (m - 1) : Kˣ) : K) * m := by
  have hpar : ∀ a b c : ℤ, a = b + 2 * c → v ^ a = v ^ b := fun a b c h => by
    rw [h, zpow_add, zpow_mul, zpow_ofNat, hv, one_zpow, mul_one]
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [QuantumGroup.qInt_add_one, ih, ← mul_assoc, QuantumGroup.val_mul_val_zpow,
      hpar (-n) ((n : ℤ) - 1 + 1) (-n) (by ring), hpar (n + 1 - 1) ((n : ℤ) - 1 + 1) 0 (by ring)]
    push_cast
    ring
  | pred n ih =>
    rw [QuantumGroup.qInt_sub_one, ih, ← mul_assoc, QuantumGroup.val_inv_mul_val_zpow,
      hpar (- -n) (-(n : ℤ) - 1 - 1) (n + 1) (by ring)]
    push_cast
    ring

/-- **Quantum integers.**  The quotient `(v ^ m - v ^ (-m)) / (v - v⁻¹)` is the official quantum
integer of `m` exactly when `v ^ 2 ≠ 1` or `m` vanishes in the field: for `v ^ 2 = 1` the quotient
by zero is `0`, and the official value is `m` up to sign. -/
theorem symColourQInt_eq_iff (m : ℤ) :
    Homfly.SymColour.qInt v m = QuantumGroup.qInt v m ↔ v ^ 2 ≠ 1 ∨ (m : K) = 0 := by
  by_cases hv : v ^ 2 = 1
  · rw [Homfly.SymColour.qInt, val_sub_val_inv_eq_zero_iff.2 hv, div_zero,
      qInt_eq_mul_of_sq_eq_one hv, eq_comm, mul_eq_zero, or_iff_right (Units.ne_zero _)]
    simp [hv]
  · simp [hv, symColourQInt_eq hv m]

/-! ### Binomial coefficients -/

/-- The bracket `{m} = v ^ m - v ^ (-m)` vanishes exactly when `v ^ (2 * m) = 1`. -/
theorem brc_eq_zero_iff (m : ℤ) : brc v m = 0 ↔ v ^ (2 * m) = 1 := by
  rw [brc, sub_eq_zero, Units.val_inj, zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add, two_mul]

/-- The `q`-factorial of `n` does not vanish when none of the powers `v ^ 2, …, v ^ (2 * n)`
is `1`. -/
theorem qFact_natCast_ne_zero {n : ℕ} (hv : ∀ i : ℕ, 0 < i → i ≤ n → v ^ (2 * i) ≠ 1) :
    qFact v n ≠ 0 := by
  rw [qFact_natCast_eq_prod]
  refine prod_ne_zero_iff.2 fun i hi h => hv (i + 1) i.succ_pos (mem_range.1 hi) ?_
  rw [brc_eq_zero_iff] at h
  exact_mod_cast h

/-- The `q`-factorial `{1} {2} ⋯ {n}` is `(v - v⁻¹) ^ n` times the official quantum factorial. -/
theorem qFact_natCast_eq_pow_mul (v : Kˣ) (n : ℕ) :
    qFact v n = ((v : K) - (v : K)⁻¹) ^ n * QuantumGroup.qFactorial v n := by
  simp only [qFact_natCast_eq_prod, brc_eq_mul_qInt, prod_mul_distrib, prod_const, card_range,
    QuantumGroup.qFactorial]

/-- **Gaussian binomial coefficients of natural numbers.**  The quotient of `q`-factorials is the
official coefficient of `n` over `t`, when none of the powers `v ^ 2, v ^ 4, …, v ^ (2 * n)`
is `1`. -/
theorem symBinom_eq_qBinomial {n : ℕ} (hv : ∀ i : ℕ, 0 < i → i ≤ n → v ^ (2 * i) ≠ 1) (t : ℕ) :
    Homfly.SymColour.symBinom v n t = QuantumGroup.qBinomial v n t := by
  rcases lt_or_ge n t with h | h
  · rw [Homfly.SymColour.symBinom_eq_zero h, QuantumGroup.qBinomial_eq_zero_of_lt v h]
  · have h1 : qFact v t ≠ 0 := qFact_natCast_ne_zero fun i hi hit => hv i hi (hit.trans h)
    have h2 : qFact v ((n - t : ℕ) : ℤ) ≠ 0 :=
      qFact_natCast_ne_zero fun i hi hit => hv i hi (hit.trans (Nat.sub_le n t))
    rw [Homfly.SymColour.symBinom_eq, ← Nat.cast_sub h, qFactInv_of_nonneg v (Int.natCast_nonneg _),
      qFactInv_of_nonneg v (Int.natCast_nonneg _), mul_assoc, ← mul_inv, ← div_eq_mul_inv,
      div_eq_iff (mul_ne_zero h1 h2), qFact_natCast_eq_pow_mul, qFact_natCast_eq_pow_mul,
      qFact_natCast_eq_pow_mul, ← QuantumGroup.qBinomial_mul_qFactorial v h]
    conv_lhs => rw [← Nat.add_sub_of_le h, pow_add, Nat.add_sub_of_le h]
    ring

/-- Reflection of the quotients of `q`-factorials to a natural upper argument. -/
theorem zBinom_neg_succ (v : Kˣ) (a t : ℕ) :
    zBinom v (-((a : ℤ) + 1)) t = (-1) ^ t * zBinom v ((a + t : ℕ) : ℤ) t := by
  have e1 : (t : ℤ) - -((a : ℤ) + 1) - 1 = ((a + t : ℕ) : ℤ) := by push_cast; ring
  have e2 : -(-((a : ℤ) + 1)) - 1 = (a : ℤ) := by ring
  have e3 : ((a + t : ℕ) : ℤ) - t = (a : ℤ) := by push_cast; ring
  rw [zBinom, zBinom, qFact_of_neg v (by omega : -((a : ℤ) + 1) < 0), e1, e2, e3,
    qFactInv_of_neg v (by omega : -((a + t : ℕ) : ℤ) - 1 < 0)]
  simp [sgn, mul_assoc]

/-- Reflection of the official balanced binomial coefficient to a natural upper argument. -/
theorem balancedBinomial_neg_succ {R : Type*} [CommRing R] (v : Rˣ) (a t : ℕ) :
    balancedBinomial v (-((a : ℤ) + 1)) t = (-1) ^ t * balancedBinomial v ((a + t : ℕ) : ℤ) t := by
  have h0 : 2 * (t.choose 2 : ℤ) = t * (t - 1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.choose_succ_succ' t 1, Nat.choose_one_right]
      push_cast
      linear_combination ih
  have h1 : qBinomial (v ^ 2) (-((a : ℤ) + 1)) t =
      (-1) ^ t * (((v ^ 2) ^ (-((t * (a + 1) + t.choose 2 : ℕ) : ℤ)) : Rˣ) : R) *
        qBinomialNat (v ^ 2) (a + t) t := rfl
  have h2 : qBinomial (v ^ 2) ((a + t : ℕ) : ℤ) t = qBinomialNat (v ^ 2) (a + t) t := rfl
  have h3 : ((v ^ (-((t : ℤ) * (-((a : ℤ) + 1) - t))) : Rˣ) : R) *
      (((v ^ 2) ^ (-((t * (a + 1) + t.choose 2 : ℕ) : ℤ)) : Rˣ) : R) =
        ((v ^ (-((t : ℤ) * (((a + t : ℕ) : ℤ) - t))) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_natCast v 2, ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    linear_combination -h0
  rw [balancedBinomial, balancedBinomial, h1, h2, ← h3]
  ring

/-- **Gaussian binomial coefficients of integers.**  The sum of two products of `q`-factorials is
the official balanced coefficient of `m` over `t`, and `0` for `t < 0`, when none of the powers
`v ^ 2, v ^ 4, …, v ^ (2 * N)` is `1`, where `N` is the larger one of `m` and `t - m - 1`. -/
theorem zBinom_eq_balancedBinomial {m t : ℤ}
    (hv : ∀ i : ℕ, 0 < i → (i : ℤ) ≤ max m (t - m - 1) → v ^ (2 * i) ≠ 1) :
    zBinom v m t = if 0 ≤ t then balancedBinomial v m t.toNat else 0 := by
  split_ifs with ht
  · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    rcases lt_or_ge m 0 with hm | hm
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = -((a : ℤ) + 1) := ⟨(-m - 1).toNat, by omega⟩
      rw [zBinom_neg_succ, ← Homfly.SymColour.symBinom, symBinom_eq_qBinomial, Int.toNat_natCast,
        balancedBinomial_neg_succ, QuantumGroup.Uq.balancedBinomial_natCast]
      exact fun i hi hit => hv i hi (le_max_of_le_right (by omega))
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [← Homfly.SymColour.symBinom, symBinom_eq_qBinomial, Int.toNat_natCast,
        QuantumGroup.Uq.balancedBinomial_natCast]
      exact fun i hi hit => hv i hi (le_max_of_le_left (by exact_mod_cast hit))
  · exact zBinom_of_neg v m (not_le.1 ht)

/-- The same agreement in terms of the official coefficient in `q = v ^ 2`: the balanced one differs
from it by the factor `v ^ (-t (m - t))`. -/
theorem zBinom_eq_qBinomial {m : ℤ} {t : ℕ}
    (hv : ∀ i : ℕ, 0 < i → (i : ℤ) ≤ max m (t - m - 1) → v ^ (2 * i) ≠ 1) :
    zBinom v m t = ((v ^ (-((t : ℤ) * (m - t))) : Kˣ) : K) * qBinomial (v ^ 2) m t := by
  rw [zBinom_eq_balancedBinomial hv, if_pos (Int.natCast_nonneg t), Int.toNat_natCast,
    balancedBinomial]

end Published3.Links.GaussianQuotients
