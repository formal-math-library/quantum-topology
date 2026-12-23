import Canon.Lemmas.ModularInvariant.SlTwo.Invariant

/-!
# Invariance of the candidates of types `A` and `D`

The reflection `a ↦ n - a` changes the kernel `sin (π a b / n)` by the sign `(-1) ^ (b + 1)`.
With this, the identity and the candidate of type `D` commute with the kernel.

## Main results

* `ModularInvariant.SlTwo.isInvariant_candA`: the identity is an invariant.
* `ModularInvariant.SlTwo.isInvariant_candD`: the candidate of type `D` is an invariant for even
  `n ≥ 4`.
-/

open Finset

namespace ModularInvariant.SlTwo

variable {n : ℕ}

/-- The kernel at a reflected label. -/
theorem sn_natCast_sub_mul {a : ℕ} (ha : a ≤ n) (hn : n ≠ 0) (b : ℕ) :
    sn n (((n - a : ℕ) : ℤ) * b) = (if b % 2 = 0 then -1 else 1) * sn n ((a : ℤ) * b) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold sn
  rw [show Real.pi * ((((n - a : ℕ) : ℤ) * (b : ℤ) : ℤ) : ℝ) / n =
      (b : ℕ) * Real.pi - Real.pi * ((((a : ℕ) : ℤ) * (b : ℤ) : ℤ) : ℝ) / n by
    push_cast [Nat.cast_sub ha]; field_simp]
  rw [Real.sin_nat_mul_pi_sub]
  rcases Nat.mod_two_eq_zero_or_one b with h | h
  · rw [(Nat.even_iff.2 h).neg_one_pow, if_pos h]; simp
  · rw [(Nat.odd_iff.2 h).neg_one_pow, if_neg (by omega)]; simp

/-- The kernel at a reflected second label. -/
theorem sn_mul_natCast_sub {b : ℕ} (hb : b ≤ n) (hn : n ≠ 0) (a : ℕ) :
    sn n ((a : ℤ) * ((n - b : ℕ) : ℤ)) = (if a % 2 = 0 then -1 else 1) * sn n ((a : ℤ) * b) := by
  rw [mul_comm, sn_natCast_sub_mul hb hn a, mul_comm (b : ℤ)]

/-- Multiplying by an indicator picks one term of a sum. -/
theorem sum_mul_indicator {d : ℕ} (hd₀ : 0 < d) (hd : d < n) (f : ℕ → ℝ) :
    ∑ c ∈ Ioo 0 n, f c * ((if c = d then (1 : ℤ) else 0 : ℤ) : ℝ) = f d := by
  rw [sum_eq_single d] <;> simp +contextual [hd₀, hd]

/-- The identity is an invariant. -/
theorem isInvariant_candA (n : ℕ) : IsInvariant n candA where
  nonneg a b := by unfold candA; split_ifs <;> norm_num
  vacuum := if_pos rfl
  sq_modEq a b _ _ _ _ h := by
    obtain rfl : a = b := by by_contra hab; exact h (if_neg hab)
    rfl
  comm a b ha₀ ha hb₀ hb := by
    unfold candA
    rw [sum_mul_indicator hb₀ hb fun c => sn n ((a : ℤ) * c)]
    simp only [mul_comm _ (sn n _), eq_comm (a := a)]
    exact (sum_mul_indicator ha₀ ha fun c => sn n ((c : ℤ) * b)).symm

/-- A column of the candidate of type `D`, for `n ≡ 2 (mod 4)`. -/
theorem candD_eq_of_two {a b : ℕ} (h4 : n % 4 = 2) (hb : b < n) :
    candD n a b = if b % 2 = 1 then
      (if a = b then 1 else 0) + (if a = n - b then 1 else 0) else 0 := by
  unfold candD; rw [if_pos h4]; split_ifs <;> omega

/-- A column of the candidate of type `D`, for `n ≢ 2 (mod 4)`. -/
theorem candD_eq_of_ne_two {a b : ℕ} (h4 : n % 4 ≠ 2) (hn : n % 2 = 0) (hb : b < n) :
    candD n a b = if b % 2 = 0 then (if a = n - b then 1 else 0) else (if a = b then 1 else 0) := by
  unfold candD; rw [if_neg h4]; split_ifs <;> omega

/-- A row of the candidate of type `D`, for `n ≡ 2 (mod 4)`. -/
theorem candD_row_eq_of_two {a b : ℕ} (h4 : n % 4 = 2) (ha : a < n) :
    candD n a b = if a % 2 = 1 then
      (if b = a then 1 else 0) + (if b = n - a then 1 else 0) else 0 := by
  unfold candD; rw [if_pos h4]; split_ifs <;> omega

/-- A row of the candidate of type `D`, for `n ≢ 2 (mod 4)`. -/
theorem candD_row_eq_of_ne_two {a b : ℕ} (h4 : n % 4 ≠ 2) (ha : a < n) :
    candD n a b = if a % 2 = 0 then (if b = n - a then 1 else 0) else (if b = a then 1 else 0) := by
  unfold candD; rw [if_neg h4]; split_ifs <;> omega

/-- The square congruence of two reflected labels of the right parity. -/
theorem sq_modEq_of_add_eq {a b : ℕ} (hab : a + b = n) (hn : n % 2 = 0)
    (h : 4 ∣ (n : ℤ) - 2 * a) : a * a ≡ b * b [MOD 4 * n] := by
  obtain ⟨t, ht⟩ := h
  refine Nat.modEq_iff_dvd.2 ⟨t, ?_⟩
  obtain rfl : b = n - a := by omega
  push_cast [Nat.cast_sub (show a ≤ n by omega)]
  linear_combination (n : ℤ) * ht

/-- The candidate of type `D` is an invariant. -/
theorem isInvariant_candD (hn : n % 2 = 0) (h₄ : 4 ≤ n) : IsInvariant n (candD n) where
  nonneg a b := by unfold candD; split_ifs <;> norm_num
  vacuum := by unfold candD; split_ifs <;> first | rfl | (exfalso; omega)
  sq_modEq a b ha₀ ha hb₀ hb h := by
    by_cases hab : a = b
    · subst hab; rfl
    · unfold candD at h
      split_ifs at h <;> first
        | omega
        | (refine sq_modEq_of_add_eq (n := n) ?_ hn ?_ <;> omega)
  comm a b ha₀ ha hb₀ hb := by
    have hn0 : n ≠ 0 := by omega
    by_cases h4 : n % 4 = 2
    · simp only [candD_eq_of_two h4 hb, candD_row_eq_of_two h4 ha, mul_comm _ (sn n _)]
      split_ifs with hb2 ha2 ha2 <;>
        simp only [Int.cast_add, mul_add, sum_add_distrib, Int.cast_zero, mul_zero,
          sum_const_zero, sum_mul_indicator hb₀ hb, sum_mul_indicator ha₀ ha,
          sum_mul_indicator (show 0 < n - b by omega) (show n - b < n by omega),
          sum_mul_indicator (show 0 < n - a by omega) (show n - a < n by omega),
          sn_natCast_sub_mul ha.le hn0, sn_mul_natCast_sub hb.le hn0] <;>
        simp_all
    · simp only [candD_eq_of_ne_two h4 hn hb, candD_row_eq_of_ne_two h4 ha, mul_comm _ (sn n _)]
      split_ifs with hb2 ha2 ha2 <;>
        simp only [sum_mul_indicator hb₀ hb, sum_mul_indicator ha₀ ha,
          sum_mul_indicator (show 0 < n - b by omega) (show n - b < n by omega),
          sum_mul_indicator (show 0 < n - a by omega) (show n - a < n by omega),
          sn_natCast_sub_mul ha.le hn0, sn_mul_natCast_sub hb.le hn0] <;>
        simp_all

end ModularInvariant.SlTwo
