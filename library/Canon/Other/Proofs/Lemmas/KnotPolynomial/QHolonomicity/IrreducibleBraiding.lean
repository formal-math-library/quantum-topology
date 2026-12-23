import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Braiding
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.StateSumGrowth

/-!
# The braiding of two irreducible modules

In the bases by lowerings from the highest weight the braiding of two irreducible modules has the
entries `transitionEntry`.
-/

noncomputable section

open Matrix

namespace Canon.QHolonomicity

variable {K : Type*} [Field K] {A : Kˣ}

theorem forall_pow_ne_one (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (n : ℕ) (hn : n ≠ 0) :
    (A : K) ^ n ≠ 1 := fun h => hn <| by
  have := hA n (Units.ext (by simpa using h))
  omega

theorem forall_inv_zpow_eq_one (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (k : ℤ) (h : A⁻¹ ^ k = 1) :
    k = 0 :=
  hA k (by simpa using h)

/-- The coefficient of `E ^ k ⊗ F ^ k` as `A ^ (k (k - 1)) (A² - A⁻²) ^ k / [k]!`. -/
theorem braidingCoeff_eq (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) : ∀ k : ℕ,
    braidingCoeff A k = ((A ^ ((k : ℤ) * (k - 1)) : Kˣ) : K) * raisingScalar A true ^ k *
      (qFactorial (quantumUnit A) k)⁻¹
  | 0 => by simp [qFactorial]
  | k + 1 => by
    have h0 : (A : K) ≠ 0 := A.ne_zero
    have hx := inv_pow_four_pow_ne_one (forall_pow_ne_one hA) k
    have hk1 : qNat (quantumUnit A) (k + 1) ≠ 0 := by
      have hq := qFactorial_quantumUnit_ne_zero hA (k + 1)
      rw [qFactorial_succ] at hq
      exact right_ne_zero_of_mul hq
    have hc := quantumUnit_sub_inv_ne_zero hA
    have key : (1 - (((A⁻¹ : Kˣ) : K) ^ 4) ^ (k + 1)) * ((A ^ (2 * (k : ℤ)) : Kˣ) : K) *
        raisingScalar A true =
          ((A : K) - ((A⁻¹ : Kˣ) : K) ^ 3) ^ 2 * qNat (quantumUnit A) (k + 1) := by
      refine mul_left_cancel₀ hc ?_
      rw [mul_left_comm _ (((A : K) - ((A⁻¹ : Kˣ) : K) ^ 3) ^ 2), sub_inv_mul_qNat]
      simp only [raisingScalar, if_true, quantumUnit, ← zpow_natCast, ← zpow_mul, Nat.cast_add,
        Nat.cast_ofNat, Nat.cast_one, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
        inv_zpow, zpow_neg, mul_add, mul_one]
      rw [show (4 : ℤ) * k = 2 * k + 2 * k by ring, zpow_add₀ h0, zpow_add₀ h0, zpow_add₀ h0]
      have hy : (A : K) ^ (2 * (k : ℤ)) ≠ 0 := zpow_ne_zero _ h0
      generalize (A : K) ^ (2 * (k : ℤ)) = y at hy ⊢
      simp only [zpow_ofNat]
      field_simp
    refine mul_left_cancel₀ (sub_ne_zero.2 hx.symm) ?_
    rw [braidingCoeff_succ (forall_pow_ne_one hA), braidingCoeff_eq hA k, pow_succ (raisingScalar A
      true), qFactorial_succ, mul_inv, show ((k + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) - 1) =
        (k : ℤ) * (k - 1) + 2 * k by push_cast; ring, zpow_add, Units.val_mul]
    have hinv := mul_inv_cancel₀ hk1
    linear_combination (-((A ^ ((k : ℤ) * (k - 1)) : Kˣ) : K) * raisingScalar A true ^ k *
        (qFactorial (quantumUnit A) k)⁻¹ * (qNat (quantumUnit A) (k + 1))⁻¹) * key -
      ((A : K) - ((A⁻¹ : Kˣ) : K) ^ 3) ^ 2 * ((A ^ ((k : ℤ) * (k - 1)) : Kˣ) : K) *
        raisingScalar A true ^ k * (qFactorial (quantumUnit A) k)⁻¹ * hinv

namespace WeightModule

/-- The powers of the raising operator of an irreducible module. -/
theorem irreducible_raise_pow (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (n : ℕ) :
    ∀ (k : ℕ) (i j : Fin n), ((irreducible A n).raise ^ k) i j =
      if (i : ℕ) + k = j then
        qFactorial (quantumUnit A) j * (qFactorial (quantumUnit A) i)⁻¹ *
          (qFactorial (quantumUnit A) (n - 1 - i) *
            (qFactorial (quantumUnit A) (n - 1 - j))⁻¹)
      else 0
  | 0, i, j => by
    by_cases h : i = j
    · subst h
      simp [qFactorial_quantumUnit_ne_zero hA]
    · simp [Matrix.one_apply_ne h, Fin.val_ne_of_ne h]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : (i : ℕ) + (k + 1) = j
    · rw [if_pos h, Finset.sum_eq_single ⟨j - 1, by omega⟩]
      · rw [irreducible_raise_pow hA n k, if_pos (by simp only; omega)]
        simp only [irreducible, of_apply]
        rw [if_pos (by omega)]
        have h1 : qFactorial (quantumUnit A) j =
            qFactorial (quantumUnit A) (j - 1) * qNat (quantumUnit A) j := by
          conv_lhs => rw [show (j : ℕ) = (j - 1) + 1 by omega, qFactorial_succ]
          rw [show (j : ℕ) - 1 + 1 = j by omega]
        have h2 : qFactorial (quantumUnit A) (n - 1 - (j - 1 : ℕ)) =
            qFactorial (quantumUnit A) (n - 1 - j) * qNat (quantumUnit A) (n - j) := by
          rw [show n - 1 - ((j : ℕ) - 1) = (n - 1 - j) + 1 by omega, qFactorial_succ,
            show n - 1 - (j : ℕ) + 1 = n - j by omega]
        have h0 := qFactorial_quantumUnit_ne_zero hA
        have h3 := h0 (n - 1 - (j - 1 : ℕ))
        rw [h2] at h3 ⊢
        rw [h1]
        have := right_ne_zero_of_mul h3
        have := h0 i
        have := h0 (n - 1 - j)
        field_simp
      · intro l _ hl
        simp only [irreducible, of_apply]
        rw [if_neg fun h' => hl (Fin.ext (by simp only; omega)), mul_zero]
      · simp
    · rw [if_neg h, Finset.sum_eq_zero fun l _ => ?_]
      rw [irreducible_raise_pow hA n k]
      simp only [irreducible, of_apply]
      split_ifs <;> first | omega | simp

/-- The powers of the lowering operator of an irreducible module. -/
theorem irreducible_lower_pow (n : ℕ) : ∀ (k : ℕ) (i j : Fin n),
    ((irreducible A n).lower ^ k) i j = if (i : ℕ) = j + k then 1 else 0
  | 0, i, j => by simp [Matrix.one_apply, Fin.ext_iff]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : (i : ℕ) = j + (k + 1)
    · rw [if_pos h, Finset.sum_eq_single ⟨j + 1, by omega⟩]
      · rw [irreducible_lower_pow n k, if_pos (by simp only; omega)]
        simp [irreducible]
      · intro l _ hl
        simp only [irreducible, of_apply]
        rw [if_neg fun h' => hl (Fin.ext (by simp only; omega)), mul_zero]
      · simp
    · rw [if_neg h, Finset.sum_eq_zero fun l _ => ?_]
      rw [irreducible_lower_pow n k]
      simp only [irreducible, of_apply]
      split_ifs <;> first | omega | simp

/-- The braiding of two irreducible modules. -/
theorem braiding_irreducible (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (pos : Bool) (n m : ℕ)
    (u u' : Fin n) (l l' : Fin m) :
    braiding A pos (irreducible A n) (irreducible A m) u l u' l' =
      transitionEntry A pos ((n : ℤ) - 1) ((m : ℤ) - 1) (u : ℕ) (l : ℕ) (u' : ℕ) (l' : ℕ) := by
  have hk : (((irreducible A n).wt u' - (irreducible A n).wt u) / 2).toNat =
      (u : ℕ) - u' := by simp only [irreducible]; omega
  have hk' : (((irreducible A n).dual.wt u - (irreducible A n).dual.wt u') / 2).toNat =
      (u : ℕ) - u' := by simp only [irreducible, dual]; omega
  by_cases hle : (u' : ℕ) ≤ u
  swap
  · have h0 : transitionEntry A pos ((n : ℤ) - 1) ((m : ℤ) - 1) (u : ℕ) (l : ℕ) (u' : ℕ)
        (l' : ℕ) = 0 := by
      rw [transitionEntry]
      split_ifs
      · by_contra h
        have := range_of_irreducibleEntry_ne_zero A h
        omega
      · rfl
    have h1 : (u : ℕ) - u' = 0 := by omega
    rw [h0]
    cases pos
    · have : u ≠ u' := fun h => hle (by rw [h])
      simp [braiding, rMatrix, hk', h1, Matrix.one_apply_ne this]
    · have : u' ≠ u := fun h => hle (by rw [h])
      simp [braiding, rMatrix, hk, h1, Matrix.one_apply_ne this]
  obtain ⟨k, hu⟩ := Nat.exists_eq_add_of_le hle
  have e : (u : ℕ) - u' = k := by omega
  rw [e] at hk hk'
  by_cases hl : (l' : ℕ) = l + k
  swap
  · rw [transitionEntry, if_neg (by omega)]
    cases pos
    · rw [braiding, if_neg Bool.false_ne_true, rMatrix, hk']
      simp [WeightModule.dual, ← Matrix.transpose_pow, irreducible_lower_pow, hl]
    · simp [braiding, rMatrix, hk, irreducible_lower_pow, hl]
  rw [transitionEntry, if_pos (by omega), show ((u : ℕ) : ℤ) - (u' : ℕ) = (k : ℕ) by omega,
    show (n : ℤ) - 1 = (n - 1 : ℕ) by omega, show (m : ℤ) - 1 = (m - 1 : ℕ) by omega,
    irreducibleEntry_natCast A (by omega) (by omega) (by omega)]
  have e1 : n - 1 - (u : ℕ) + k = n - 1 - u' := by omega
  rw [e1, show (u : ℕ) - k = u' by omega]
  cases pos
  · simp only [braiding, rMatrix, Bool.false_eq_true, if_false, hk']
    simp only [WeightModule.dual, ← Matrix.transpose_pow, Matrix.transpose_apply,
      irreducible_raise_pow hA, irreducible_lower_pow, if_pos hu.symm, if_pos hl, mul_one,
      braidingCoeff_eq (forall_inv_zpow_eq_one hA)]
    rw [show raisingScalar A⁻¹ true = raisingScalar A false by simp [raisingScalar, inv_pow],
      show quantumUnit A⁻¹ = (quantumUnit A)⁻¹ from inv_pow A 2, qFactorial_inv,
      show entryExponent false (n - 1 : ℕ) (m - 1 : ℕ) (u : ℕ) (l : ℕ) (k : ℕ) =
        -((k : ℤ) * (k - 1)) + -((irreducible A n).wt u' * (irreducible A m).wt l') by
          simp only [entryExponent, Bool.false_eq_true, if_false, irreducible]
          rw [hl, hu, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ m)]
          push_cast
          ring,
      zpow_add, Units.val_mul, zpow_neg, zpow_neg, neg_mul_neg, inv_zpow, inv_zpow]
    ring
  · simp only [braiding, rMatrix, if_true, hk, irreducible_raise_pow hA, irreducible_lower_pow,
      if_pos hu.symm, if_pos hl, mul_one, braidingCoeff_eq hA]
    rw [show entryExponent true (n - 1 : ℕ) (m - 1 : ℕ) (u : ℕ) (l : ℕ) (k : ℕ) =
        (k : ℤ) * (k - 1) + (irreducible A n).wt u * (irreducible A m).wt l by
          simp only [entryExponent, if_true, irreducible]
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ m)]
          push_cast
          ring,
      zpow_add, Units.val_mul]
    ring

end WeightModule

end Canon.QHolonomicity

end
