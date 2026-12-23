/-
The brane of a torus knot and the surface `x = 0`.
-/
import Canon.Lemmas.Supplements.TorusKnotBrane.Slice

/-!
# The brane of a torus knot and the surface `x = 0`

The base point of a covector over `x = 0` and the constant pairing of the covector with the velocity
of the knot leave room for a point of the brane exactly if `Q < P (1 + ε²)`.

## Main results

* `Supplements.TorusKnotBrane.exists_mem_brane_fst_eq_zero_iff`: where the brane meets `x = 0`.
-/

noncomputable section

namespace Supplements.TorusKnotBrane

open Complex ComplexConjugate GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

/-- The brane meets the surface `x = 0` exactly if `Q < P (1 + ε²)`. -/
theorem exists_mem_brane_fst_eq_zero_iff {P Q : ℕ} (hQ : 0 < Q) {ε : ℝ} :
    (∃ p ∈ brane P Q ε, p 0 = 0) ↔ Q < P * (1 + ε ^ 2) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hC : 0 < Q + P * (1 + ε ^ 2) := by positivity
  have he : √(1 + ε ^ 2) ≠ 0 := by positivity
  have he2 : √(1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hn (θ : ℝ) (k : ℕ) : ‖exp (k * θ * I)‖ = 1 := by
    exact_mod_cast norm_exp_ofReal_mul_I (k * θ)
  constructor
  · rintro ⟨p, hp, h0⟩
    obtain ⟨-, R, θ, hR, hA, hB, h⟩ := mem_brane_iff.1 hp
    have h1 : ‖stretch ε p * (p 1 * p 2)‖ = R := by
      rw [baseFst, h0, zero_add] at hA
      rw [← norm_conj, hA, norm_mul, hn, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hR]
    have h2 : ‖stretch ε p * p 1‖ ^ 2 = R ^ 2 * (1 + ε ^ 2) := by
      rw [baseSnd, h0, zero_mul, map_zero, sub_zero] at hB
      rw [hB, norm_mul, norm_mul, hn, mul_one, norm_real, norm_real, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, he2]
    rw [h1, h2, h0, zero_mul, norm_zero] at h
    have h3 : R ^ 2 * (P * (1 + ε ^ 2) - Q) = Q + P * (1 + ε ^ 2) := by linear_combination h
    exact sub_pos.1 (pos_of_mul_pos_right (h3 ▸ hC) (sq_nonneg R))
  · intro h
    set e := √(1 + ε ^ 2) with he'
    have h0 : 0 < e := by positivity
    have h1 : (1 : ℂ) - e * conj ((e⁻¹ : ℝ) : ℂ) = 0 := by
      rw [conj_ofReal, ← ofReal_mul, mul_inv_cancel₀ he, ofReal_one, sub_self]
    have h2 : ‖(e : ℂ) + conj ((e⁻¹ : ℝ) : ℂ)‖ = e + e⁻¹ := by
      rw [conj_ofReal, ← ofReal_add, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h3 : 0 < P * e ^ 2 - Q := by
      rw [he2]
      exact sub_pos.2 h
    have h4 : sliceValue P Q ε (e⁻¹ : ℝ) = (P * e ^ 2 - Q) * (e + e⁻¹) ^ 2 / e ^ 2 := by
      rw [sliceValue, ← he', h1, h2, norm_real, Real.norm_eq_abs, sq_abs, norm_zero]
      field_simp
      ring
    have h5 : 0 < sliceValue P Q ε (e⁻¹ : ℝ) := by
      rw [h4]
      positivity
    have h6 : sliceNorm P Q ε (e⁻¹ : ℝ) =
        (1 + e ^ 2) * (Q + P * (1 + ε ^ 2)) / (P * e ^ 2 - Q) := by
      rw [sliceNorm, ← he', h2, mul_pow, sliceRadius, Real.sq_sqrt (div_pos hC h5).le, h4,
        norm_real, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    refine ⟨slicePoint P Q ε (e⁻¹ : ℝ), slicePoint_mem_brane hQ h5 ?_, ?_⟩
    · rw [h6, lt_div_iff₀ h3, he2]
      nlinarith [sq_nonneg ε]
    · change (sliceRadius P Q ε (e⁻¹ : ℝ) : ℂ) * (1 - e * conj ((e⁻¹ : ℝ) : ℂ)) = 0
      rw [h1, mul_zero]

end Supplements.TorusKnotBrane

end
