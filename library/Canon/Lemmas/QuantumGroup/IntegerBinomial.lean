/-
Gaussian binomial coefficients with an integer upper argument.
-/
import Canon.QuantumGroup.RestrictedWeight

/-!
# Gaussian binomial coefficients with an integer upper argument

Pascal's rule, the values at negative arguments, and the separation of a natural weight from every
other integer weight by these coefficients.
-/

namespace QuantumGroup

/-- The first two Gaussian binomial coefficients with an integer upper argument:
`[m choose 0] = 1` and `[m choose 1] = [m]`. -/
theorem qBinomialInt_zero_and_one {R : Type*} [CommRing R] (v : Rˣ) (m : ℤ) :
    qBinomialInt v m 0 = 1 ∧ qBinomialInt v m 1 = qInt v m := by
  unfold qBinomialInt
  split_ifs with hm
  · refine ⟨qBinomial_zero_right v _, ?_⟩
    rw [qBinomial_one_right, Int.toNat_of_nonneg hm]
  · refine ⟨by rw [qBinomial_zero_right, pow_zero, mul_one], ?_⟩
    rw [qBinomial_one_right, pow_one, neg_one_mul, ← qInt_neg, Nat.add_sub_cancel,
      Int.toNat_of_nonneg (by omega), neg_neg]

/-! ### Gaussian binomial coefficients separate weights -/

section Separation

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The Gaussian binomial coefficient with a natural upper argument. -/
theorem qBinomialInt_natCast (n t : ℕ) : qBinomialInt v (n : ℤ) t = qBinomial v n t := by
  rw [qBinomialInt, if_pos (Int.natCast_nonneg n), Int.toNat_natCast]

/-- The Gaussian binomial coefficient with a negative upper argument:
`[-(m + 1) choose t] = (-1)^t [m + t choose t]`. -/
theorem qBinomialInt_neg_succ (m t : ℕ) :
    qBinomialInt v (-((m : ℤ) + 1)) t = (-1) ^ t * qBinomial v (m + t) t := by
  have h : ¬ (0 : ℤ) ≤ -((m : ℤ) + 1) := by omega
  have e : (-(-((m : ℤ) + 1))).toNat + t - 1 = m + t := by omega
  rw [qBinomialInt, if_neg h, e]

/-- Pascal's rule, solved for the coefficient with the smaller upper argument:
`[p + t + 1 choose t + 1] = v^(t+1) ([p + t + 2 choose t + 1] - v^(p+1) [p + t + 1 choose t])`. -/
theorem qBinomial_add_succ (p t : ℕ) :
    qBinomial v (p + (t + 1)) (t + 1) =
      (v : R) ^ (t + 1) * (qBinomial v (p + 1 + (t + 1)) (t + 1) -
        (v : R) ^ (p + 1) * qBinomial v (p + 1 + t) t) := by
  have h := qBinomial_succ_succ v (p + 1 + t) t
  have e1 : ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) * (v : R) ^ (t + 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    simp
  have e2 : ((v ^ (((p + 1 + t : ℕ) : ℤ) - (t : ℤ)) : Rˣ) : R) = (v : R) ^ (p + 1) := by
    rw [show ((p + 1 + t : ℕ) : ℤ) - (t : ℤ) = ((p + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, Units.val_pow_eq_pow_val]
  rw [e2] at h
  have e3 : p + 1 + (t + 1) = p + 1 + t + 1 := by omega
  have e4 : p + (t + 1) = p + 1 + t := by omega
  rw [e3, e4, h]
  linear_combination (-(qBinomial v (p + 1 + t) (t + 1))) * e1

/-- If `a` is killed by the coefficients `[p + t choose t]` for all large `t`, then `a = 0`. -/
theorem eq_zero_of_qBinomial_add_mul_eq_zero (p T : ℕ) (a : R)
    (h : ∀ t, T ≤ t → qBinomial v (p + t) t * a = 0) : a = 0 := by
  induction p generalizing T with
  | zero =>
    have h1 := h T le_rfl
    rw [Nat.zero_add, qBinomial_self, one_mul] at h1
    exact h1
  | succ p ih =>
    refine ih (T + 1) fun t ht => ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [qBinomial_add_succ, mul_assoc, sub_mul, mul_assoc, h (t + 1) (by omega),
      h t (by omega)]
    simp

/-- A natural weight `n` is separated from every other integer weight `y` by the Gaussian binomial
coefficients: an element `a` with `[y choose t] a = [n choose t] a` for all `t` is `0`. -/
theorem eq_zero_of_qBinomialInt_mul_eq_natCast (n : ℕ) (y : ℤ) (hy : y ≠ n) (a : R)
    (h : ∀ t, qBinomialInt v y t * a = qBinomialInt v n t * a) : a = 0 := by
  rcases y with m | m
  · rw [Int.ofNat_eq_natCast] at hy h
    have hmn : m ≠ n := fun e => hy (by rw [e])
    rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
    · have := h n
      rw [qBinomialInt_natCast, qBinomialInt_natCast, qBinomial_eq_zero_of_lt v hlt,
        qBinomial_self] at this
      simpa using this.symm
    · have := h m
      rw [qBinomialInt_natCast, qBinomialInt_natCast, qBinomial_eq_zero_of_lt v hgt,
        qBinomial_self] at this
      simpa using this
  · rw [Int.negSucc_eq] at h
    refine eq_zero_of_qBinomial_add_mul_eq_zero v m (n + 1) a fun t ht => ?_
    have := h t
    rw [qBinomialInt_neg_succ, qBinomialInt_natCast,
      qBinomial_eq_zero_of_lt v (by omega : n < t), zero_mul, mul_assoc] at this
    rcases neg_one_pow_eq_or R t with e | e
    · rwa [e, one_mul] at this
    · rw [e] at this
      simpa using this

end Separation

end QuantumGroup
