/-
Laurent polynomials in `q` with integer coefficients inside `ℚ(q) ∩ ℤ((q))`.
-/
import Canon.Lemmas.QuantumGroup.IntegerExpansion
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra
import Canon.Lemmas.QuantumGroup.BarField

/-!
# Laurent polynomials with integer coefficients

The subring `QuantumGroup.integerExpansion` of `ℚ(q)` consists of the rational functions whose
Laurent expansion at `q = 0` has integer coefficients.  This file compares it with the rings
`ℚ[q, q⁻¹]` and `ℤ[q, q⁻¹]` of Laurent polynomials.

## Main results

* `QuantumGroup.mem_laurentSubalgebra_int_of_mem_integerExpansion`: a Laurent polynomial over
  `ℚ` whose expansion has integer coefficients is a Laurent polynomial over `ℤ`.
* `QuantumGroup.mem_laurentSubalgebra_int_of_ratFuncBar_eq`: for a Laurent polynomial fixed by
  the bar involution it is enough that the coefficients in degrees at most `0` are integers.
* `QuantumGroup.exists_eq_evalZero_add`: a rational function that is regular at `q = 0` and has
  integer coefficients is its value at `q = 0` plus an element of `q ℤ[[q]]`.
-/

namespace QuantumGroup

open scoped RatFunc

/-- The expansion of `q ^ n` is the monomial of degree `n`. -/
theorem algebraMap_X_zpow (n : ℤ) :
    algebraMap (RatFunc ℚ) (LaurentSeries ℚ) ((RatFunc.X : RatFunc ℚ) ^ n) =
      HahnSeries.single n 1 := by
  rw [map_zpow₀, RatFunc.coe_X, ← RatFunc.single_zpow]

/-- The integer powers of `q` have integer coefficients. -/
theorem X_zpow_mem_integerExpansion (n : ℤ) :
    (RatFunc.X : RatFunc ℚ) ^ n ∈ integerExpansion := by
  intro t
  rw [algebraMap_X_zpow, HahnSeries.coeff_single]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-- The natural powers of `q` have integer coefficients. -/
theorem X_pow_mem_integerExpansion (n : ℕ) :
    (RatFunc.X : RatFunc ℚ) ^ n ∈ integerExpansion := by
  have h := X_zpow_mem_integerExpansion n
  rwa [zpow_natCast] at h

/-- `(1 - q ^ k)⁻¹` has integer coefficients for `k ≥ 1`. -/
theorem inv_one_sub_X_pow_mem_integerExpansion {k : ℕ} (hk : k ≠ 0) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ k)⁻¹ ∈ integerExpansion :=
  (isOnePlusExpansion_inv_one_sub_X_pow hk).mem_integerExpansion

/-- The expansion of a constant is the constant series. -/
theorem algebraMap_ratFunc_C (c : ℚ) :
    algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (RatFunc.C c) = HahnSeries.C c := by
  have h2 := RatFunc.coe_coe (F := ℚ) (Polynomial.C c)
  rw [Polynomial.coe_C, PowerSeries.coe_C] at h2
  rw [← RatFunc.algebraMap_C]
  exact h2.symm

/-- The coefficients of the expansion of a Laurent polynomial in `q` are its coefficients. -/
theorem coeff_algebraMap_sum (f : ℤ →₀ ℚ) (t : ℤ) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
      (f.sum fun n c => RatFunc.C c * (RatFunc.X : RatFunc ℚ) ^ n)).coeff t = f t := by
  classical
  rw [Finsupp.sum, map_sum, HahnSeries.coeff_sum]
  have h : ∀ n ∈ f.support, (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
      (RatFunc.C (f n) * (RatFunc.X : RatFunc ℚ) ^ n)).coeff t = if t = n then f n else 0 := by
    intro n _
    rw [map_mul, algebraMap_ratFunc_C, algebraMap_X_zpow, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with h1
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h1).symm

open LaurentPolynomial in
/-- A Laurent polynomial in `q` over `ℚ` is a finite combination of integer powers of `q`. -/
theorem exists_finsupp_of_mem_laurentSubalgebra {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℚ ℚ) :
    ∃ f : ℤ →₀ ℚ, a = f.sum fun n c => RatFunc.C c * (RatFunc.X : RatFunc ℚ) ^ n := by
  let _ : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  rw [laurentSubalgebra, ← range_laurentAEval] at ha
  obtain ⟨f, hf⟩ := ha
  change laurentAEval _ f = a at hf
  subst hf
  refine ⟨f.coeff, ?_⟩
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [single_eq_C_mul_T, map_mul, laurentAEval_C, laurentAEval_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0, eq_ratCast, eq_ratCast RatFunc.C]

/-- A Laurent polynomial in `q` over `ℚ` whose coefficients are integers is a Laurent polynomial
over `ℤ`. -/
theorem mem_laurentSubalgebra_int_of_mem_integerExpansion {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℚ ℚ) (hz : a ∈ integerExpansion) :
    a ∈ laurentSubalgebra ℤ ℚ := by
  obtain ⟨f, rfl⟩ := exists_finsupp_of_mem_laurentSubalgebra ha
  refine sum_mem fun n _ => ?_
  obtain ⟨z, hz⟩ := hz n
  rw [coeff_algebraMap_sum] at hz
  rw [hz]
  change RatFunc.C ((z : ℤ) : ℚ) * (RatFunc.X : RatFunc ℚ) ^ n ∈ _
  rw [eq_ratCast RatFunc.C, Rat.cast_intCast]
  refine mul_mem (intCast_mem _ z) ?_
  have h := zpow_mem_adjoin_unit (R₀ := ℤ) (genericParameter ℚ) n
  rwa [Units.val_zpow_eq_zpow_val, Units.val_mk0] at h

/-- The bar involution reverses the coefficients of a Laurent polynomial in `q`. -/
theorem coeff_algebraMap_ratFuncBar {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℚ ℚ) (t : ℤ) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (ratFuncBar a)).coeff t =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).coeff (-t) := by
  classical
  obtain ⟨f, rfl⟩ := exists_finsupp_of_mem_laurentSubalgebra ha
  rw [coeff_algebraMap_sum, Finsupp.sum, map_sum, map_sum, HahnSeries.coeff_sum]
  have h : ∀ n ∈ f.support, (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
      (ratFuncBar (RatFunc.C (f n) * (RatFunc.X : RatFunc ℚ) ^ n))).coeff t =
      if n = -t then f n else 0 := by
    intro n _
    rw [map_mul, ratFuncBar_C, ratFuncBar_X_zpow, map_mul, algebraMap_ratFunc_C,
      algebraMap_X_zpow, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (by rw [h1, neg_neg]) h2
    · exact absurd (by rw [h2, neg_neg]) h1
    · simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs with h1
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h1).symm

/-- A Laurent polynomial in `q` over `ℚ` that is fixed by the bar involution and whose
coefficients in degrees at most `0` are integers is a Laurent polynomial over `ℤ`. -/
theorem mem_laurentSubalgebra_int_of_ratFuncBar_eq {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℚ ℚ) (hbar : ratFuncBar a = a)
    (hz : ∀ t : ℤ, t ≤ 0 → ∃ z : ℤ,
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).coeff t = z) :
    a ∈ laurentSubalgebra ℤ ℚ := by
  refine mem_laurentSubalgebra_int_of_mem_integerExpansion ha fun t => ?_
  rcases le_total t 0 with ht | ht
  · exact hz t ht
  · have h := coeff_algebraMap_ratFuncBar ha t
    rw [hbar] at h
    rw [h]
    exact hz (-t) (by omega)

/-- A rational function that is regular at `q = 0` and whose expansion has integer coefficients
is its value at `q = 0` plus `q` times a power series with integer coefficients. -/
theorem exists_eq_evalZero_add {a : RatFunc ℚ} (ha : a ∈ Crystal.regularAtZero)
    (hz : a ∈ integerExpansion) :
    ∃ p : PowerSeries ℤ, algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a =
      HahnSeries.C (Crystal.evalZero a) +
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) := by
  obtain ⟨P, hP⟩ := exists_ofPowerSeries_eq_of_mem_regularAtZero ha
  have hc : PowerSeries.constantCoeff P = Crystal.evalZero a := by
    have h2 := coeff_zero_of_mem_regularAtZero ha
    have h3 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) P 0
    rw [hP] at h2
    rw [Nat.cast_zero, h2] at h3
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h3.symm
  have hint : ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n P = z := by
    intro n
    obtain ⟨z, hz⟩ := hz n
    rw [hP, HahnSeries.ofPowerSeries_apply_coeff] at hz
    exact ⟨z, hz⟩
  choose c hc' using hint
  refine ⟨PowerSeries.mk fun n => c (n + 1), ?_⟩
  rw [hP, ← PowerSeries.coe_C, ← map_add]
  congr 1
  ext n
  rcases n with _ | n
  · rw [map_add, PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_zero_C, ← hc,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [map_add, PowerSeries.coeff_succ_C, zero_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_map, PowerSeries.coeff_mk, hc' (n + 1)]
    rfl

end QuantumGroup
