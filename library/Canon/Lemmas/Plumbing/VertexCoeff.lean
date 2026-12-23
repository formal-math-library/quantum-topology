import Canon.Lemmas.GukovManolescu.PlumbingSeries

/-!
# The vertex coefficients as powers, their recursion and their growth

The coefficient of a vertex of degree `d` is half the sum of the coefficients of the power
`E ^ (2 - d)` of the expansion `E` of `T - T⁻¹` and of `(-E) ^ (2 - d)`, the second read
backwards.  Hence `(z - 1/z)` times the series of degree `d + 1` is the series of degree `d`,
and the coefficient at `l` grows at most like `|l| ^ d`.

## Main statements

* `Plumbing.vertexCoeff_eq_zpow`: the coefficients as coefficients of integer powers.
* `Plumbing.vertexCoeff_succ`: the recursion in the degree.
* `Plumbing.abs_vertexCoeff_le`: the polynomial bound.
-/

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Plumbing

/-- The expansion at `0` of `T - T⁻¹` is its two monomials. -/
theorem expansionAtOrigin_T_sub_T :
    expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]) =
      HahnSeries.single (1 : ℤ) (1 : ℚ) - HahnSeries.single (-1 : ℤ) 1 := by
  have hE : ∀ i : ℤ, expansionAtOrigin (T i : ℚ[T;T⁻¹]) = HahnSeries.single i (1 : ℚ) := fun i => by
    rw [expansionAtOrigin, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      ← RatFunc.single_zpow]
  rw [map_sub, hE, hE]

/-- Multiplication by the expansion of `T - T⁻¹` takes differences of neighbours. -/
theorem coeff_expansionAtOrigin_T_sub_T_mul (R : LaurentSeries ℚ) (m : ℤ) :
    (expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]) * R).coeff m =
      R.coeff (m - 1) - R.coeff (m + 1) := by
  rw [expansionAtOrigin_T_sub_T, sub_mul, HahnSeries.coeff_sub]
  congr 1
  · conv_lhs => rw [show m = m - 1 + 1 by ring, HahnSeries.coeff_single_mul_add, one_mul]
  · conv_lhs => rw [show m = m + 1 + -1 by ring, HahnSeries.coeff_single_mul_add, one_mul]

/-- The expansion of `T - T⁻¹` is not zero. -/
theorem expansionAtOrigin_T_sub_T_ne_zero :
    expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun R : LaurentSeries ℚ => R.coeff 1) h
  simp [expansionAtOrigin_T_sub_T] at h1

/-- The vertex coefficient as a coefficient of integer powers of `E`, the expansion of `T - T⁻¹`,
and of `-E`. -/
theorem vertexCoeff_eq_zpow (d : ℕ) (l : ℤ) :
    vertexCoeff d l =
      ((expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]) ^ ((2 : ℤ) - d)).coeff l +
        ((-expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹])) ^ ((2 : ℤ) - d)).coeff (-l)) / 2 := by
  have key : ∀ x : LaurentSeries ℚ, x ≠ 0 →
      x ^ (2 - d) / x ^ (d - 2) = x ^ ((2 : ℤ) - d) := fun x hx => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hx]
    congr 1
    omega
  rw [vertexCoeff, balancedExpansion, map_pow invert, map_pow invert, invert_T_sub_T,
    map_pow, map_pow, map_pow, map_pow, map_neg, key _ expansionAtOrigin_T_sub_T_ne_zero,
    key _ (neg_ne_zero.2 expansionAtOrigin_T_sub_T_ne_zero)]

/-- The series of degree `d` is `z - 1/z` times that of degree `d + 1`. -/
theorem vertexCoeff_succ (d : ℕ) (l : ℤ) :
    vertexCoeff d l = vertexCoeff (d + 1) (l - 1) - vertexCoeff (d + 1) (l + 1) := by
  have h : ∀ x : LaurentSeries ℚ, x ≠ 0 →
      x ^ ((2 : ℤ) - d) = x * x ^ ((2 : ℤ) - (d + 1 : ℕ)) := fun x hx => by
    rw [← zpow_one_add₀ hx]
    congr 1
    push_cast
    ring
  rw [vertexCoeff_eq_zpow, vertexCoeff_eq_zpow, vertexCoeff_eq_zpow,
    h _ expansionAtOrigin_T_sub_T_ne_zero,
    h _ (neg_ne_zero.2 expansionAtOrigin_T_sub_T_ne_zero), neg_mul, HahnSeries.coeff_neg,
    coeff_expansionAtOrigin_T_sub_T_mul, coeff_expansionAtOrigin_T_sub_T_mul,
    show -l - 1 = -(l + 1) by ring, show -l + 1 = -(l - 1) by ring]
  ring

/-- The coefficients of a power of `T - T⁻¹` are at most `2 ^ k`. -/
theorem abs_coeff_expansion_pow_le (k : ℕ) (m : ℤ) :
    |((expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹])) ^ k).coeff m| ≤ 2 ^ k := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, pow_zero, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ', coeff_expansionAtOrigin_T_sub_T_mul, pow_succ]
    linarith [abs_sub _ _ |>.trans (add_le_add (ih (m - 1)) (ih (m + 1)))]

/-- The coefficients of a power of `1 / (T - T⁻¹)` at `0` grow polynomially. -/
theorem abs_coeff_inv_expansion_pow_le (k : ℕ) (m : ℤ) :
    |((expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]))⁻¹ ^ k).coeff m| ≤ ((|m| : ℤ) + 1 : ℚ) ^ k := by
  set p : PowerSeries ℚ := PowerSeries.mk fun j => if j % 2 = 1 then (-1 : ℚ) else 0 with hp
  have hU : (expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]))⁻¹ =
      HahnSeries.ofPowerSeries ℤ ℚ p := by
    ext j
    rw [coeff_inv_expansionAtOrigin_T_sub_T]
    rcases le_or_gt 0 j with hj | hj
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      rw [HahnSeries.ofPowerSeries_apply_coeff, hp, PowerSeries.coeff_mk]
      exact if_congr (by omega) rfl rfl
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range, if_neg]
      · omega
      · rintro ⟨i, hi⟩
        simp at hi
        omega
  have hb : ∀ (k n : ℕ), |PowerSeries.coeff n (p ^ k)| ≤ ((n : ℚ) + 1) ^ k := by
    intro k
    induction k with
    | zero =>
      intro n
      rw [pow_zero, pow_zero, PowerSeries.coeff_one]
      split_ifs <;> simp
    | succ k ih =>
      intro n
      rw [pow_succ, PowerSeries.coeff_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, |PowerSeries.coeff x.1 (p ^ k) * PowerSeries.coeff x.2 p|
          ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal n, ((n : ℚ) + 1) ^ k := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hx' : x.1 ≤ n := by
              have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
              omega
            have h1 : |PowerSeries.coeff x.2 p| ≤ 1 := by
              rw [hp, PowerSeries.coeff_mk]
              split_ifs <;> simp
            rw [abs_mul]
            refine (mul_le_mul (ih x.1) h1 (abs_nonneg _) (by positivity)).trans ?_
            rw [mul_one]
            exact pow_le_pow_left₀ (by positivity) (by gcongr) k
        _ = ((n : ℚ) + 1) ^ (k + 1) := by
            rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, pow_succ]
            push_cast
            ring
  rw [hU, ← map_pow]
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    simpa using hb k i
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range, abs_zero]
    · positivity
    · rintro ⟨i, hi⟩
      simp at hi
      omega

/-- The coefficient of a vertex of degree `d` at `l` is at most `4 (|l| + 1) ^ d`. -/
theorem abs_vertexCoeff_le (d : ℕ) (l : ℤ) :
    |vertexCoeff d l| ≤ 4 * ((|l| : ℤ) + 1 : ℚ) ^ d := by
  set E : LaurentSeries ℚ := expansionAtOrigin (T 1 - T (-1) : ℚ[T;T⁻¹]) with hE
  have h1 : (1 : ℚ) ≤ ((|l| : ℤ) + 1 : ℚ) := by
    have : (0 : ℚ) ≤ ((|l| : ℤ) : ℚ) := by exact_mod_cast abs_nonneg l
    linarith
  have hE' : ∀ m : ℤ, |(E ^ ((2 : ℤ) - d)).coeff m| ≤ 4 * ((|m| : ℤ) + 1 : ℚ) ^ d := fun m => by
    have h1 : (1 : ℚ) ≤ ((|m| : ℤ) + 1 : ℚ) := by
      have : (0 : ℚ) ≤ ((|m| : ℤ) : ℚ) := by exact_mod_cast abs_nonneg m
      linarith
    rcases le_or_gt d 2 with hd | hd
    · rw [show (2 : ℤ) - d = ((2 - d : ℕ) : ℤ) by omega, zpow_natCast]
      refine (abs_coeff_expansion_pow_le _ m).trans ?_
      calc (2 : ℚ) ^ (2 - d) ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ 4 * ((|m| : ℤ) + 1 : ℚ) ^ d := by
            rw [show (2 : ℚ) ^ 2 = 4 * 1 by norm_num]
            exact mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (by norm_num)
    · rw [show (2 : ℤ) - d = -((d - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
      refine (abs_coeff_inv_expansion_pow_le _ m).trans ?_
      calc ((|m| : ℤ) + 1 : ℚ) ^ (d - 2) ≤ ((|m| : ℤ) + 1 : ℚ) ^ d :=
            pow_le_pow_right₀ h1 (by omega)
        _ ≤ 4 * ((|m| : ℤ) + 1 : ℚ) ^ d := le_mul_of_one_le_left (by positivity) (by norm_num)
  have hneg : |((-E) ^ ((2 : ℤ) - d)).coeff (-l)| = |(E ^ ((2 : ℤ) - d)).coeff (-l)| := by
    rcases Int.even_or_odd ((2 : ℤ) - d) with he | ho
    · rw [show (-E) ^ ((2 : ℤ) - d) = E ^ ((2 : ℤ) - d) from Even.neg_zpow he E]
    · rw [show (-E) ^ ((2 : ℤ) - d) = -E ^ ((2 : ℤ) - d) from Odd.neg_zpow ho E,
        HahnSeries.coeff_neg, abs_neg]
  rw [vertexCoeff_eq_zpow, ← hE, abs_div, abs_two, div_le_iff₀ two_pos]
  refine (abs_add_le _ _).trans ?_
  rw [hneg]
  have h2 := hE' (-l)
  rw [abs_neg] at h2
  linarith [hE' l]

end Plumbing
