/-
The q-exponential of a multiple of a pure tensor as a series in divided powers.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiExpansion

/-!
# The `q`-exponential in divided powers

For a unit `v` of a commutative ring the balanced quantum factorials and the numbers
`(m)_p! = ∏_{j=1}^{m} (1 + p + ⋯ + p^(j-1))` at the base `p = v⁻²` are related by
`[m]_v! = v^(m (m - 1)/2) (m)_{v⁻²}!` (`QuantumGroup.qFactorial_eq_pow_choose_mul_prod`).  With
it the `q`-exponential at the base `v⁻²` of a multiple `(v - v⁻¹) • a ⊗̂ b` of a pure tensor in a
completed tensor product over `k⟦X⟧` is the sum of the series
`∑_m v^(m (m - 1)) (v - v⁻¹)^m (m)_{v⁻²}! • a^(m) ⊗̂ b^(m)` in the divided powers
`a^(m) = a^m / [m]_v!` (`Hadic.hasSum_dividedPower_tmul_qExp`): this is the form in which the
factors of the universal R-matrix of a quantum group are written.
-/

open PowerSeries

namespace QuantumGroup

/-- The quantum factorial in the unbalanced numbers: `[m]_v! = v^(m (m - 1)/2) (m)_{v⁻²}!`, where
`(m)_p!` is the product of the numbers `(j)_p = 1 + p + ⋯ + p^(j - 1)` for `1 ≤ j ≤ m`. -/
theorem qFactorial_eq_pow_choose_mul_prod {R : Type*} [CommRing R] (v : Rˣ) (m : ℕ) :
    qFactorial v m = ((v ^ m.choose 2 : Rˣ) : R) *
      ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), ((v ^ (-2 : ℤ) : Rˣ) : R) ^ l := by
  induction m with
  | zero => simp [qFactorial_zero]
  | succ m ih =>
    rw [qFactorial_succ, ih, Finset.prod_range_succ, Nat.choose_succ_succ', Nat.choose_one_right]
    have h : qInt v ((m : ℤ) + 1) =
        ((v ^ m : Rˣ) : R) * ∑ l ∈ Finset.range (m + 1), ((v ^ (-2 : ℤ) : Rˣ) : R) ^ l := by
      have h' := qInt_natCast v (m + 1)
      rw [Nat.cast_add, Nat.cast_one] at h'
      rw [h', Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_add]
      congr 2
      ring
    rw [h, pow_add, Units.val_mul]
    ring

end QuantumGroup

namespace Hadic

open QuantumGroup

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B]

/-- The numbers `(m)_{v⁻²}!` are units of `k⟦X⟧` for a unit `v` whose quantum factorials are
units. -/
theorem isUnit_prod_sum_range_zpow_neg_two {v : k⟦X⟧ˣ} (hv : ∀ m, IsUnit (qFactorial v m))
    (m : ℕ) :
    IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) := by
  have hu : IsUnit (qFactorial v m) := hv m
  rw [qFactorial_eq_pow_choose_mul_prod] at hu
  exact isUnit_of_mul_isUnit_right hu

/-- **The `q`-exponential of a multiple of a pure tensor, in divided powers.**  For a unit `v`
of `k⟦X⟧` whose quantum factorials are units and whose difference `v - v⁻¹` is a multiple of
`h`, the `q`-exponential at the base `v⁻²` of `(v - v⁻¹) • a ⊗̂ b` in a completed tensor product
is the sum of the terms `v^(m (m - 1)) (v - v⁻¹)^m (m)_{v⁻²}! • a^(m) ⊗̂ b^(m)`, `m ≥ 0`, in the
divided powers at the parameter `v`. -/
theorem hasSum_dividedPower_tmul_qExp (v : k⟦X⟧ˣ) (hv : ∀ m, IsUnit (qFactorial v m))
    (hc : ∃ c : k⟦X⟧, (v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = X * c) (a : A) (b : B) :
    HasSum k
      (fun m : ℕ =>
        (((v ^ (m * (m - 1)) : k⟦X⟧ˣ) : k⟦X⟧) *
            ((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m *
            ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
              ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) •
          tmul k (dividedPowerB v a m) (dividedPowerB v b m))
      (qExp k ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        (((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • tmul k a b)) := by
  obtain ⟨c, hc⟩ := hc
  have h := hasSum_tsum_smul_pow k
    (fun m : ℕ => Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l))
    (x := ((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • tmul k a b)
    ⟨c • tmul k a b, by rw [hc, mul_smul]⟩
  rw [qExp_eq_tsum_smul k _ (isUnit_prod_sum_range_zpow_neg_two k hv)]
  have e : (fun m : ℕ =>
        (((v ^ (m * (m - 1)) : k⟦X⟧ˣ) : k⟦X⟧) *
            ((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m *
            ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
              ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) •
          tmul k (dividedPowerB v a m) (dividedPowerB v b m)) =
      fun m : ℕ => Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
          ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) •
        (((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • tmul k a b) ^ m := by
    funext m
    have hF := qFactorial_eq_pow_choose_mul_prod v m
    have hφu := isUnit_prod_sum_range_zpow_neg_two k hv m
    generalize (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) = φ at hF hφu ⊢
    have hinv : Ring.inverse (qFactorial v m) =
        (((v ^ m.choose 2)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * Ring.inverse φ := by
      rw [hF, Ring.mul_inverse_rev, Ring.inverse_unit, mul_comm]
    have hsq : ((v ^ (m * (m - 1)) : k⟦X⟧ˣ) : k⟦X⟧) =
        ((v ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) * ((v ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) := by
      rw [← Units.val_mul, ← pow_add, ← two_mul, Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    rw [smul_tmul_pow, dividedPowerB, dividedPowerB, smul_tmul, tmul_smul, smul_smul, smul_smul,
      smul_smul, hinv, hsq]
    congr 1
    have h1 : φ * Ring.inverse φ = 1 := Ring.mul_inverse_cancel _ hφu
    have h2 : ((v ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) * (((v ^ m.choose 2)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 :=
      Units.mul_inv _
    linear_combination
      ((((v ^ m.choose 2 : k⟦X⟧ˣ) : k⟦X⟧) * (((v ^ m.choose 2)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) + 1) *
        ((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m * φ * Ring.inverse φ *
          Ring.inverse φ) * h2 +
      (((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m * Ring.inverse φ) * h1
  rw [e]
  exact h

end Hadic
