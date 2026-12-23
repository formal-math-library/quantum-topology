import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Regular
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# Orders at `q = 0` of rational functions

The predicate that a rational function lies in `q ^ n A_0`, and the orders of the quantum integers
at a power of `q`.

## Main statements

* `Canon.CrystalLattice.hasOrderGE_qNat_div`: the order of a ratio of quantum integers.
-/

noncomputable section

namespace Canon.CrystalLattice

lemma X_zpow_natCast_mem (n : ℕ) : (RatFunc.X : RatFunc ℚ) ^ (n : ℤ) ∈ regularAtZero := by
  rw [zpow_natCast]
  exact pow_mem X_mem_regularAtZero n

/-- `x` lies in `q ^ n A_0`: its order at `q = 0` is at least `n`. -/
def HasOrderGE (n : ℤ) (x : RatFunc ℚ) : Prop := x * RatFunc.X ^ (-n) ∈ regularAtZero

lemma hasOrderGE_zero_iff {x : RatFunc ℚ} : HasOrderGE 0 x ↔ x ∈ regularAtZero := by
  simp [HasOrderGE]

lemma hasOrderGE_zero (n : ℤ) : HasOrderGE n (0 : RatFunc ℚ) := by simp [HasOrderGE, zero_mem]

lemma hasOrderGE_one : HasOrderGE 0 (1 : RatFunc ℚ) := hasOrderGE_zero_iff.2 (one_mem _)

lemma hasOrderGE_X_zpow (n : ℤ) : HasOrderGE n ((RatFunc.X : RatFunc ℚ) ^ n) := by
  have h : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  simp [HasOrderGE, mul_inv_cancel₀ (zpow_ne_zero n h), one_mem]

namespace HasOrderGE

variable {k m n : ℤ} {x y : RatFunc ℚ}

lemma add (hx : HasOrderGE n x) (hy : HasOrderGE n y) : HasOrderGE n (x + y) := by
  rw [HasOrderGE, add_mul]
  exact add_mem hx hy

lemma neg (hx : HasOrderGE n x) : HasOrderGE n (-x) := by
  rw [HasOrderGE, neg_mul]
  exact neg_mem hx

lemma sub (hx : HasOrderGE n x) (hy : HasOrderGE n y) : HasOrderGE n (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma mul (hx : HasOrderGE m x) (hy : HasOrderGE n y) : HasOrderGE (m + n) (x * y) := by
  rw [HasOrderGE, neg_add, zpow_add₀ RatFunc.X_ne_zero, mul_mul_mul_comm]
  exact mul_mem hx hy

lemma mono (hx : HasOrderGE n x) (h : m ≤ n) : HasOrderGE m x := by
  have e : x * RatFunc.X ^ (-m) = x * RatFunc.X ^ (-n) * RatFunc.X ^ (((n - m).toNat : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero]
    ring_nf
  rw [HasOrderGE, e]
  exact mul_mem hx (X_zpow_natCast_mem _)

lemma X_zpow_mul (hx : HasOrderGE n x) (h : m ≤ k + n) :
    HasOrderGE m ((RatFunc.X : RatFunc ℚ) ^ k * x) :=
  ((hasOrderGE_X_zpow k).mul hx).mono h

end HasOrderGE

lemma hasOrderGE_sum {ι : Type*} {n : ℤ} (s : Finset ι) (f : ι → (RatFunc ℚ))
    (h : ∀ i ∈ s, HasOrderGE n (f i)) : HasOrderGE n (∑ i ∈ s, f i) := by
  rw [HasOrderGE, Finset.sum_mul]
  exact sum_mem h

/-- Being small means order at least one. -/
lemma isSmall_iff_hasOrderGE {x : RatFunc ℚ} : IsSmall x ↔ HasOrderGE 1 x := by
  rw [IsSmall, HasOrderGE, zpow_neg_one, div_eq_mul_inv]

/-- A rational function congruent to one modulo `q` has a regular inverse. -/
lemma inv_mem_of_sub_one {x : RatFunc ℚ} (hx : HasOrderGE 1 (x - 1)) : x⁻¹ ∈ regularAtZero :=
  inv_mem_of_not_isSmall (not_isSmall_of_sub_one (isSmall_iff_hasOrderGE.2 hx))

/-- A rational function congruent to one modulo `q` is not zero. -/
lemma ne_zero_of_hasOrderGE_sub_one {x : RatFunc ℚ} (hx : HasOrderGE 1 (x - 1)) : x ≠ 0 :=
  ne_zero_of_sub_one (isSmall_iff_hasOrderGE.2 hx)

section QuantumInteger

variable (d : ℕ)

lemma qNat_qVar_pow (n : ℕ) : qNat (qVar ^ d) n =
    ∑ j ∈ Finset.range n, (RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) * ((n : ℤ) - 1 - 2 * j)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, coe_qVar, ← zpow_natCast, ← zpow_mul]

lemma hasOrderGE_qNat (n : ℕ) : HasOrderGE ((d : ℤ) * (1 - n)) (qNat (qVar ^ d) n : RatFunc ℚ) := by
  rw [qNat_qVar_pow]
  refine hasOrderGE_sum _ _ fun j hj => (hasOrderGE_X_zpow _).mono ?_
  have hj' : (j : ℤ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

variable {d}

/-- `q_i ^ n [n + 1]` is congruent to one. -/
lemma hasOrderGE_qNat_succ_sub_one (hd : 0 < d) (n : ℕ) :
    HasOrderGE 1 ((RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) * n) * qNat (qVar ^ d) (n + 1) - 1) := by
  rw [qNat_qVar_pow, Finset.mul_sum, Finset.sum_range_succ, ← zpow_add₀ RatFunc.X_ne_zero,
    show (d : ℤ) * n + (d : ℤ) * (((n + 1 : ℕ) : ℤ) - 1 - 2 * n) = 0 by push_cast; ring, zpow_zero,
    add_sub_cancel_right]
  refine hasOrderGE_sum _ _ fun j hj => ?_
  rw [← zpow_add₀ RatFunc.X_ne_zero]
  refine (hasOrderGE_X_zpow _).mono ?_
  have hj' : (j : ℤ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
  push_cast
  nlinarith [(by exact_mod_cast hd : (0 : ℤ) < d)]

/-- The order of a ratio of quantum integers. -/
lemma hasOrderGE_qNat_div (hd : 0 < d) (a r : ℕ) :
    HasOrderGE ((d : ℤ) * ((r : ℤ) + 1 - a))
      (qNat (qVar ^ d) a / qNat (qVar ^ d) (r + 1) : RatFunc ℚ) := by
  set u := (RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) * r) * qNat (qVar ^ d) (r + 1) with hu
  have h := (hasOrderGE_zero_iff.2 (inv_mem_of_sub_one (hasOrderGE_qNat_succ_sub_one hd r))).mul
    ((hasOrderGE_X_zpow ((d : ℤ) * r)).mul (hasOrderGE_qNat d a))
  have e : u⁻¹ * ((RatFunc.X : RatFunc ℚ) ^ ((d : ℤ) * r) * qNat (qVar ^ d) a) =
      qNat (qVar ^ d) a / qNat (qVar ^ d) (r + 1) := by
    rw [hu, mul_inv, ← mul_assoc, mul_comm _ ((RatFunc.X : RatFunc ℚ) ^ _), ← mul_assoc,
      mul_inv_cancel₀ (zpow_ne_zero _ RatFunc.X_ne_zero), one_mul, mul_comm, div_eq_mul_inv]
  rw [← e]
  exact h.mono (le_of_eq (by ring))

/-- `1 - q_i ^ (2 j)` is congruent to one for positive `j`. -/
lemma hasOrderGE_one_sub_X_zpow (hd : 0 < d) {j : ℤ} (hj : 0 < j) :
    HasOrderGE 1 ((1 - (RatFunc.X : RatFunc ℚ) ^ (2 * (d : ℤ) * j)) - 1) := by
  rw [sub_right_comm, sub_self, zero_sub]
  refine (hasOrderGE_X_zpow _).neg.mono ?_
  nlinarith [(by exact_mod_cast hd : (0 : ℤ) < d)]

end QuantumInteger

end Canon.CrystalLattice

end
