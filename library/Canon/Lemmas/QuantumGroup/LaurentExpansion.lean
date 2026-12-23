/-
Laurent expansions at `q = 0` of elements of `ℚ(q)` that lie in `1 + q ℤ[[q]]`.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Expansions in `1 + q ℤ[[q]]`

An element `a` of `ℚ(q) = RatFunc ℚ` has an expansion as a Laurent series in `q`, its image
under `algebraMap (RatFunc ℚ) (LaurentSeries ℚ)`.  `QuantumGroup.IsOnePlusExpansion a` says that
this expansion is `1` plus `q` times a power series with integer coefficients.  Such elements
form a group under multiplication, which contains `1 - q ^ k` for `k ≥ 1`; this is how the
almost orthonormality of canonical basis elements is checked.

* `QuantumGroup.IsOnePlusExpansion.mul`, `QuantumGroup.IsOnePlusExpansion.inv`,
  `QuantumGroup.isOnePlusExpansion_one_sub_X_pow`: the group property and the basic members.
* `QuantumGroup.coeff_zero_ofPowerSeries_X_mul`: a series in `q ℚ[[q]]` has constant term `0`.
-/

namespace QuantumGroup

open Classical RatFunc in
/-- The Laurent expansion at `q = 0` of `a ∈ ℚ(q)` lies in `1 + q ℤ[[q]]`. -/
def IsOnePlusExpansion (a : RatFunc ℚ) : Prop :=
  ∃ p : PowerSeries ℤ, algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a =
    1 + HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p)

/-- A Laurent series in `q ℚ[[q]]` has constant term `0`. -/
theorem coeff_zero_ofPowerSeries_X_mul (p : PowerSeries ℚ) :
    (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * p)).coeff 0 = 0 := by
  have h := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (PowerSeries.X * p) 0
  rw [PowerSeries.coeff_zero_X_mul] at h
  exact_mod_cast h

open Classical RatFunc in
/-- The expansion of `a` is in `1 + q ℤ[[q]]` exactly when it is the image of a power series with
integer coefficients and constant term `1`. -/
theorem isOnePlusExpansion_iff (a : RatFunc ℚ) :
    IsOnePlusExpansion a ↔ ∃ u : PowerSeries ℤ, PowerSeries.constantCoeff u = 1 ∧
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a =
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) u) := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨1 + PowerSeries.X * p, by simp, ?_⟩
    simp only [hp, map_add, map_one, map_mul, PowerSeries.map_X]
  · rintro ⟨u, hu, ha⟩
    refine ⟨PowerSeries.mk fun n => PowerSeries.coeff (n + 1) u, ?_⟩
    rw [ha]
    nth_rewrite 1 [PowerSeries.eq_X_mul_shift_add_const u]
    simp only [hu, map_add, map_mul, PowerSeries.map_X, map_one]
    rw [add_comm]

/-- `1` has expansion in `1 + q ℤ[[q]]`. -/
theorem isOnePlusExpansion_one : IsOnePlusExpansion 1 :=
  ⟨0, by simp⟩

/-- The elements with expansion in `1 + q ℤ[[q]]` are stable under products. -/
theorem IsOnePlusExpansion.mul {a b : RatFunc ℚ} (ha : IsOnePlusExpansion a)
    (hb : IsOnePlusExpansion b) : IsOnePlusExpansion (a * b) := by
  rw [isOnePlusExpansion_iff] at ha hb ⊢
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨w, hw, hwb⟩ := hb
  exact ⟨u * w, by rw [map_mul, hu, hw, mul_one], by rw [map_mul, hua, hwb, map_mul, map_mul]⟩

/-- The elements with expansion in `1 + q ℤ[[q]]` are stable under inverses. -/
theorem IsOnePlusExpansion.inv {a : RatFunc ℚ} (ha : IsOnePlusExpansion a) :
    IsOnePlusExpansion a⁻¹ := by
  rw [isOnePlusExpansion_iff] at ha ⊢
  obtain ⟨u, hu, hua⟩ := ha
  have hunit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)
  obtain ⟨w, hw⟩ := hunit.exists_left_inv
  refine ⟨w, ?_, ?_⟩
  · have h := congrArg PowerSeries.constantCoeff hw
    rwa [map_mul, hu, mul_one, map_one] at h
  · rw [map_inv₀, hua]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← map_mul, hw, map_one, map_one]

/-- The elements with expansion in `1 + q ℤ[[q]]` are stable under finite products. -/
theorem isOnePlusExpansion_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ)
    (h : ∀ i ∈ s, IsOnePlusExpansion (f i)) : IsOnePlusExpansion (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isOnePlusExpansion_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- `1 - q ^ k` has expansion in `1 + q ℤ[[q]]` for `k ≥ 1`. -/
theorem isOnePlusExpansion_one_sub_X_pow {k : ℕ} (hk : k ≠ 0) :
    IsOnePlusExpansion (1 - (RatFunc.X : RatFunc ℚ) ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine ⟨-PowerSeries.X ^ m, ?_⟩
  rw [map_sub, map_one, map_pow, RatFunc.coe_X, map_neg, map_pow, PowerSeries.map_X, mul_neg,
    map_neg, ← pow_succ', map_pow, PowerSeries.coe_X, sub_eq_add_neg]

/-- `(1 - q ^ k)⁻¹ = 1 + q ^ k + q ^ (2 k) + ⋯` has expansion in `1 + q ℤ[[q]]` for `k ≥ 1`. -/
theorem isOnePlusExpansion_inv_one_sub_X_pow {k : ℕ} (hk : k ≠ 0) :
    IsOnePlusExpansion (1 - (RatFunc.X : RatFunc ℚ) ^ k)⁻¹ :=
  (isOnePlusExpansion_one_sub_X_pow hk).inv

open Classical RatFunc in
/-- An expansion in `1 + q ℤ[[q]]` has constant term `1`. -/
theorem IsOnePlusExpansion.coeff_zero {a : RatFunc ℚ} (ha : IsOnePlusExpansion a) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).coeff 0 = 1 := by
  obtain ⟨p, hp⟩ := ha
  rw [hp, HahnSeries.coeff_add, coeff_zero_ofPowerSeries_X_mul, add_zero, HahnSeries.coeff_one,
    if_pos rfl]

/-- An element with expansion in `1 + q ℤ[[q]]` is not zero. -/
theorem IsOnePlusExpansion.ne_zero {a : RatFunc ℚ} (ha : IsOnePlusExpansion a) : a ≠ 0 := by
  rintro rfl
  have h := ha.coeff_zero
  rw [map_zero, HahnSeries.coeff_zero] at h
  exact zero_ne_one h

/-- `1 + q` has expansion in `1 + q ℤ[[q]]`. -/
theorem isOnePlusExpansion_one_add_X : IsOnePlusExpansion ((1 : RatFunc ℚ) + RatFunc.X) := by
  refine ⟨1, ?_⟩
  rw [map_add, map_one, RatFunc.coe_X, map_one (PowerSeries.map (Int.castRingHom ℚ)), mul_one,
    PowerSeries.coe_X]

/-- `2` does not have an expansion in `1 + q ℤ[[q]]`. -/
theorem not_isOnePlusExpansion_two : ¬ IsOnePlusExpansion (2 : RatFunc ℚ) := by
  intro h
  have h1 := h.coeff_zero
  rw [map_ofNat, ← HahnSeries.single_zero_ofNat, HahnSeries.coeff_single_same] at h1
  norm_num at h1

end QuantumGroup
