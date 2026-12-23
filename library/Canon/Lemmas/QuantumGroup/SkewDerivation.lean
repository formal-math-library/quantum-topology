/-
The twisted derivations of Lusztig's algebra: product rules on weight vectors, values, uniqueness.
-/
import Mathlib.Algebra.Field.GeomSum
import Canon.Lemmas.QuantumGroup.VermaRelations

/-!
# The twisted derivations `_i r` and `r_i` of `f` on weight vectors

The Leibniz rules of `_i r = LusztigAlgebraB.der C i` and `r_i = LusztigAlgebraB.derRight C i`
are written with the twist `τ_i`.  On a weight vector the twist is a power of `q`, which gives
the rules in the form of the sources, and these rules together with the values on the generators
determine the two maps.

## Main results

* `QuantumGroup.LusztigAlgebraB.der_mul_of_mem_weightSpace`,
  `QuantumGroup.LusztigAlgebraB.derRight_mul_of_mem_weightSpace`: the two product rules.
* `QuantumGroup.LusztigAlgebraB.der_theta_pow_eq`,
  `QuantumGroup.LusztigAlgebraB.derRight_theta_pow_eq`: the values on the powers of `θ_i`.
* `QuantumGroup.LusztigAlgebraB.eq_der_of_mul`, `QuantumGroup.LusztigAlgebraB.eq_derRight_of_mul`:
  a linear map with the product rule and the values `δ_ij` on the generators is `_i r`, resp.
  `r_i`.
-/

open FreeAlgebra

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The product rule of `_i r` for `x` of weight `ν`:
`_i r (x y) = _i r (x) y + q ^ (-i·ν) x _i r (y)`. -/
theorem der_mul_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) (y : LusztigAlgebraB C) :
    der C i (x * y) = der C i x * y +
      ((RatFunc.X : RatFunc ℚ) ^ (-(ν.sum fun j k => (k : ℤ) * C.pairing i j))) •
        (x * der C i y) := by
  rw [der_mul, twist_of_mem_weightSpace C i hx, smul_mul_assoc]

/-- The product rule of `r_i` for `y` of weight `ν`:
`r_i (x y) = x r_i (y) + q ^ (-i·ν) r_i (x) y`. -/
theorem derRight_mul_of_mem_weightSpace (i : I) (x : LusztigAlgebraB C) {ν : I →₀ ℕ}
    {y : LusztigAlgebraB C} (hy : y ∈ weightSpace C ν) :
    derRight C i (x * y) = x * derRight C i y +
      ((RatFunc.X : RatFunc ℚ) ^ (-(ν.sum fun j k => (k : ℤ) * C.pairing i j))) •
        (derRight C i x * y) := by
  rw [derRight_mul, twist_of_mem_weightSpace C i hy, mul_smul_comm, add_comm]

/-- The twist of `θ_i` by itself: `q^(-i·i) = v_i²` with `v_i = (q⁻¹)^(d_i)`. -/
theorem zpow_neg_pairing_self (i : I) :
    (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i) = ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ 2 := by
  have hii : C.pairing i i = ((C.d i * 2 : ℕ) : ℤ) := by
    rw [CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  rw [hii, zpow_neg, zpow_natCast, ← inv_pow, pow_mul]

/-- `1 - v_i² ≠ 0` with `v_i = (q⁻¹)^(d_i)`. -/
theorem one_sub_inv_pow_sq_ne_zero (i : I) :
    1 - ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ 2 ≠ 0 := by
  rw [← pow_mul, inv_pow]
  intro h
  exact LusztigFree.X_pow_ne_one (mul_ne_zero (C.d_pos i).ne' two_ne_zero)
    (inv_eq_one.mp (sub_eq_zero.mp h).symm)

/-- The geometric sum of the twists: `∑_{s<n} q^(-s (i·i)) = (1 - v_i^(2n)) / (1 - v_i²)` with
`v_i = (q⁻¹)^(d_i)`. -/
theorem sum_zpow_neg_pairing_self (i : I) (n : ℕ) :
    ∑ s ∈ Finset.range n, ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) ^ s =
      (1 - ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ (2 * n)) /
        (1 - ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ 2) := by
  have hy := zpow_neg_pairing_self C i
  have h1 : ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ 2 ≠ 1 := by
    rw [← pow_mul, inv_pow]
    intro h
    exact LusztigFree.X_pow_ne_one (mul_ne_zero (C.d_pos i).ne' two_ne_zero) (inv_eq_one.mp h)
  rw [hy, geom_sum_eq h1, ← pow_mul, ← neg_sub, ← neg_sub (1 : RatFunc ℚ), neg_div_neg_eq]

/-- `_i r (θ_i ^ n) = ((1 - v_i^(2n)) / (1 - v_i²)) θ_i ^ (n - 1)` with `v_i = (q⁻¹)^(d_i)`. -/
theorem der_theta_pow_eq (i : I) (n : ℕ) :
    der C i (theta C i ^ n) =
      ((1 - ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ (2 * n)) /
        (1 - ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ 2)) • theta C i ^ (n - 1) := by
  rw [der_theta_pow, sum_zpow_neg_pairing_self]

/-- `r_i (θ_i ^ n) = ((1 - v_i^(2n)) / (1 - v_i²)) θ_i ^ (n - 1)` with `v_i = (q⁻¹)^(d_i)`. -/
theorem derRight_theta_pow_eq (i : I) (n : ℕ) :
    derRight C i (theta C i ^ n) =
      ((1 - ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ (2 * n)) /
        (1 - ((RatFunc.X : RatFunc ℚ)⁻¹ ^ C.d i) ^ 2)) • theta C i ^ (n - 1) := by
  rcases n with _ | n
  · rw [pow_zero, derRight_one, mul_zero, pow_zero, sub_self, zero_div, zero_smul]
  · rw [derRight_theta_pow_self, sum_zpow_neg_pairing_self, Nat.add_sub_cancel]

open Classical in
/-- A linear map `D` of `f` with `D (x y) = D (x) y + q ^ (-i·ν) x D (y)` for `x` of weight `ν`
and `D (θ_j) = δ_ij` is `_i r`. -/
theorem eq_der_of_mul (i : I) (D : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
    (hmul : ∀ (ν : I →₀ ℕ) (x y : LusztigAlgebraB C), x ∈ weightSpace C ν →
      D (x * y) = D x * y +
        ((RatFunc.X : RatFunc ℚ) ^ (-(ν.sum fun j k => (k : ℤ) * C.pairing i j))) • (x * D y))
    (hθ : ∀ j, D (theta C j) = if j = i then 1 else 0) : D = der C i := by
  have h1 : D 1 = 0 := by
    have h := hmul 0 1 1 (one_mem_weightSpace C)
    simp only [mul_one, one_mul, Finsupp.sum_zero_index, neg_zero, zpow_zero, one_smul] at h
    exact left_eq_add.mp h
  refine LinearMap.ext fun x => ?_
  induction x using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      induction w with
      | nil => rw [LusztigFree.word_nil, map_one, h1, der_one]
      | cons j w ih =>
        rw [LusztigFree.word_cons, map_mul, mk_ι, hmul _ _ _ (theta_mem_weightSpace C j), hθ, ih,
          der_theta_mul, Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul]
        split_ifs <;> simp
    | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | hsmul c a ha => rw [map_smul, map_smul, map_smul, ha]

open Classical in
/-- A linear map `D` of `f` with `D (x y) = x D (y) + q ^ (-i·ν) D (x) y` for `y` of weight `ν`
and `D (θ_j) = δ_ij` is `r_i`. -/
theorem eq_derRight_of_mul (i : I) (D : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
    (hmul : ∀ (ν : I →₀ ℕ) (x y : LusztigAlgebraB C), y ∈ weightSpace C ν →
      D (x * y) = x * D y +
        ((RatFunc.X : RatFunc ℚ) ^ (-(ν.sum fun j k => (k : ℤ) * C.pairing i j))) • (D x * y))
    (hθ : ∀ j, D (theta C j) = if j = i then 1 else 0) : D = derRight C i := by
  have h1 : D 1 = 0 := by
    have h := hmul 0 1 1 (one_mem_weightSpace C)
    simp only [mul_one, one_mul, Finsupp.sum_zero_index, neg_zero, zpow_zero, one_smul] at h
    exact left_eq_add.mp h
  have key : ∀ (n : ℕ) (w : List I), w.length = n →
      D (mk C (LusztigFree.word w)) = derRight C i (mk C (LusztigFree.word w)) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      rw [List.length_eq_zero_iff.mp hw, LusztigFree.word_nil, map_one, h1, derRight_one]
    | succ n ih =>
      intro w hw
      rcases List.eq_nil_or_concat w with rfl | ⟨w', k, rfl⟩
      · simp at hw
      · have hw' : w'.length = n := by simpa using hw
        rw [List.concat_eq_append, LusztigFree.word_append, LusztigFree.word_cons,
          LusztigFree.word_nil, mul_one, map_mul, mk_ι, hmul _ _ _ (theta_mem_weightSpace C k), hθ,
          ih w' hw', derRight_mul, derRight_theta, twist_theta,
          Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, mul_smul_comm, add_comm]
  refine LinearMap.ext fun x => ?_
  induction x using induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w => exact key _ w rfl
    | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | hsmul c a ha => rw [map_smul, map_smul, map_smul, ha]

end LusztigAlgebraB

end QuantumGroup
