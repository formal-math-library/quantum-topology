/-
Gaussian binomial coefficients of multiples of the order of a root of unity.
-/
import Mathlib.RingTheory.Binomial
import Canon.Lemmas.QuantumGroup.FrobeniusDividedPowers
import Canon.Lemmas.QuantumGroup.RestrictedTensor

/-!
# Gaussian binomial coefficients at a root of unity of odd order

For a primitive root of unity `v` of odd order `ℓ` the Gaussian binomial coefficient
`[ℓ m choose t]` is `m choose t / ℓ` if `ℓ` divides `t` and zero otherwise.  So `[ℓ m + c choose t]`
is a polynomial in the integer `m`.
-/

noncomputable section

namespace QuantumGroup

open Polynomial

variable {k : Type*} [Field k] {v : kˣ} {ℓ : ℕ}

/-- `[x + ℓ choose t] = [x choose t] + [x choose t - ℓ]`, the last term present for `t ≥ ℓ`; the
order `ℓ` of the root may be `1`. -/
theorem qBinomialInt_add_odd_order (hv : IsPrimitiveRoot v ℓ) (hodd : Odd ℓ) (x : ℤ) (t : ℕ) :
    qBinomialInt v (x + ℓ) t =
      qBinomialInt v x t + if ℓ ≤ t then qBinomialInt v x (t - ℓ) else 0 := by
  obtain rfl | hl := (Nat.one_le_iff_ne_zero.2 hodd.pos.ne').eq_or_lt
  · obtain rfl : v = 1 := by simpa using hv.pow_eq_one
    have h1 : ∀ j, qBinomialInt (1 : kˣ) 1 (j + 2) = 0 := fun j => by
      rw [qBinomialInt, if_pos zero_le_one]
      exact qBinomial_eq_zero_of_lt _ (by simp)
    have h2 : qBinomialInt (1 : kˣ) 1 1 = 1 := by
      rw [qBinomialInt, if_pos zero_le_one]
      exact qBinomial_self _ 1
    rw [Nat.cast_one, qBinomialInt_add]
    cases t with
    | zero => simp [qBinomialInt_zero_right]
    | succ t =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
        rw [h1, mul_zero, mul_zero]]
      simp [h2, qBinomialInt_zero_right, add_comm]
  · exact qBinomialInt_add_order hv hl hodd x t

/-- `[ℓ m choose t]` is `m choose t / ℓ` if `ℓ` divides `t` and zero otherwise. -/
theorem qBinomialInt_order_mul (hv : IsPrimitiveRoot v ℓ) (hodd : Odd ℓ) (m : ℤ) (t : ℕ) :
    qBinomialInt v (ℓ * m) t = if ℓ ∣ t then ((Ring.choose m (t / ℓ) : ℤ) : k) else 0 := by
  have hl := hodd.pos
  have hg (m : ℤ) (t : ℕ) : (if ℓ ∣ t then ((Ring.choose (m + 1) (t / ℓ) : ℤ) : k) else 0) =
      (if ℓ ∣ t then ((Ring.choose m (t / ℓ) : ℤ) : k) else 0) + if ℓ ≤ t then
        (if ℓ ∣ t - ℓ then ((Ring.choose m ((t - ℓ) / ℓ) : ℤ) : k) else 0) else 0 := by
    by_cases ht : ℓ ∣ t
    · obtain ⟨s, rfl⟩ := ht
      cases s with
      | zero => simp [hl.ne']
      | succ s =>
        have h1 : ℓ * (s + 1) - ℓ = ℓ * s := by rw [mul_add, mul_one, Nat.add_sub_cancel]
        rw [if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _), h1, if_pos (dvd_mul_right _ _),
          if_pos (Nat.le_mul_of_pos_right _ s.succ_pos), Nat.mul_div_cancel_left _ hl,
          Nat.mul_div_cancel_left _ hl, Ring.choose_succ_succ]
        push_cast
        ring
    · rw [if_neg ht, if_neg ht, zero_add]
      split_ifs with h1 h2
      · exact absurd ((Nat.dvd_sub_iff_left h1 dvd_rfl).1 h2) ht
      · rfl
      · rfl
  have hstep : ∀ (m : ℤ) (t : ℕ), qBinomialInt v (ℓ * (m + 1)) t = qBinomialInt v (ℓ * m) t +
      if ℓ ≤ t then qBinomialInt v (ℓ * m) (t - ℓ) else 0 := fun m t => by
    rw [mul_add, mul_one, qBinomialInt_add_odd_order hv hodd]
  induction m using Int.induction_on generalizing t with
  | zero =>
    rw [mul_zero, qBinomialInt_zero]
    by_cases ht : ℓ ∣ t
    · obtain ⟨s, rfl⟩ := ht
      rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hl, Ring.choose_zero_ite]
      cases s with
      | zero => simp
      | succ s => simp [hl.ne']
    · rw [if_neg ht, if_neg]
      rintro rfl
      exact ht (dvd_zero ℓ)
  | succ m ih => rw [hstep, hg, ih, ih]
  | pred m ih =>
    induction t using Nat.strong_induction_on with
    | _ t iht =>
      have h1 := hstep (-m - 1) t
      have h2 := hg (-m - 1) t
      rw [sub_add_cancel] at h1 h2
      rw [ih, h2] at h1
      by_cases hlt : ℓ ≤ t
      · rw [if_pos hlt, if_pos hlt, iht (t - ℓ) (by omega)] at h1
        exact (add_right_cancel h1).symm
      · rw [if_neg hlt, if_neg hlt, add_zero, add_zero] at h1
        exact h1.symm

variable [CharZero k]

/-- The value of the binomial polynomial at an integer. -/
theorem eval_descPochhammer_intCast (m : ℤ) (n : ℕ) :
    ((n.factorial : k)⁻¹ • descPochhammer k n).eval (m : k) = ((Ring.choose m n : ℤ) : k) := by
  have hn : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h := congrArg (Int.cast : ℤ → k) (Ring.descPochhammer_eq_factorial_smul_choose m n)
  rw [← eval_eq_smeval, descPochhammer_eval_cast, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] at h
  rw [eval_smul, h, smul_eq_mul, inv_mul_cancel_left₀ hn]

/-- At a root of unity of odd order `ℓ` the Gaussian binomial coefficient `[ℓ m + c choose t]` is a
polynomial in the integer `m`. -/
theorem exists_polynomial_qBinomialInt (hv : IsPrimitiveRoot v ℓ) (hodd : Odd ℓ) (c : ℤ) (t : ℕ) :
    ∃ p : k[X], ∀ m : ℤ, p.eval (m : k) = qBinomialInt v (ℓ * m + c) t := by
  refine ⟨∑ j ∈ Finset.range (t + 1), C ((((v ^ c)⁻¹ : kˣ) : k) ^ (t - j) * qBinomialInt v c j) *
    if ℓ ∣ t - j then (((t - j) / ℓ).factorial : k)⁻¹ • descPochhammer k ((t - j) / ℓ) else 0,
    fun m => ?_⟩
  rw [qBinomialInt_add, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ((v ^ (ℓ * m : ℤ) : kˣ) : k) = 1 := by
    rw [zpow_mul, zpow_natCast, hv.pow_eq_one, one_zpow, Units.val_one]
  rw [h1, one_pow, one_mul, qBinomialInt_order_mul hv hodd, eval_mul, eval_C, mul_comm]
  split_ifs with h
  · rw [eval_descPochhammer_intCast]
  · rw [eval_zero]

end QuantumGroup
