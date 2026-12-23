import Canon.Models.QuantumSl2H.Rel

noncomputable section

open PowerSeries

namespace UhSl2

theorem add_const_pow_div (s a : ℚ) (n : ℕ) :
    (s ^ n / n.factorial : ℚ) • (hU + algebraMap ℚ U a) ^ n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (s ^ p.1 / p.1.factorial : ℚ) • hU ^ p.1 *
          ((a * s) ^ p.2 / p.2.factorial : ℚ) • (1 : U) := by
  rw [(Algebra.commute_algebraMap_right a hU).add_pow, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have e1 : hU ^ m * (algebraMap ℚ U a) ^ (n - m) * (n.choose m : U) =
      (a ^ (n - m) * n.choose m) • hU ^ m := by
    rw [Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc]
    exact (((Algebra.commute_algebraMap_right a (hU ^ m)).pow_right _).mul_right
      (Nat.cast_commute _ _).symm).eq
  dsimp only
  rw [e1, smul_mul_smul_comm, mul_one, smul_smul]
  congr 1
  have h := Nat.choose_mul_factorial_mul_factorial hmn
  have hs : s ^ n = s ^ m * s ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [← h, hs, mul_pow]
  push_cast
  have h1 : (m.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - m).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n.choose m : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hmn).ne'
  field_simp

theorem expH_mul_const (s a : ℚ) {x : U}
    (hx : ∀ n : ℕ, hU ^ n * x = x * (hU + algebraMap ℚ U a) ^ n) :
    expH s * C x = C x * expH s * algebraMap ℚ⟦X⟧ UU (expQ (a * s)) := by
  ext n
  rw [coeff_mul_C, mul_assoc, coeff_C_mul]
  simp only [expH, coeff_mk, smul_mul_assoc, hx]
  rw [← mul_smul_comm, add_const_pow_div, Finset.mul_sum, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = x * (coeff p.1 (mk _) * coeff p.2 (PowerSeries.map (algebraMap ℚ U) _))
  rw [coeff_map, coeff_mk, expQ, coeff_mk, Algebra.algebraMap_eq_smul_one]

/-- `exp(s h H) E = E exp(s h H) e^{2sh}`; at `s = 1/8`, `K E = v² E K`. -/
theorem expH_mul_E (s : ℚ) :
    expH s * E = E * expH s * algebraMap ℚ⟦X⟧ UU (expQ (2 * s)) :=
  expH_mul_const s 2 fun n => by rw [map_ofNat]; exact hU_pow_mul_eU n

/-- `exp(s h H) f = f exp(s h H) e^{-2sh}`; at `s = 1/8`, `K f = v⁻² f K`. -/
theorem expH_mul_Fc (s : ℚ) :
    expH s * Fc = Fc * expH s * algebraMap ℚ⟦X⟧ UU (expQ (-2 * s)) :=
  expH_mul_const s (-2) fun n => by
    rw [map_neg, map_ofNat, ← sub_eq_add_neg]; exact hU_pow_mul_fU n

end UhSl2
