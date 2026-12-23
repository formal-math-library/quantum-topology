import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic

/-!
# Parameters of the Ising categories

For `ζ ^ 8 = -1` the sum `ζ ^ 2 + ζ ^ (-2)` is `ε √2` for a sign `ε`, and `ξ = ε ζ⁻¹` is
again a primitive sixteenth root of unity with the same sign; so `ζ ↦ ε ζ⁻¹` is an involution
of the eight primitive sixteenth roots of unity.  It relates the braiding of an Ising object
with itself on the unit to the twist of this object.
-/

namespace StandardForms.SixteenFold

variable {ζ : ℂ}

/-- A root of `ζ ^ 8 = -1` is not zero. -/
theorem ne_zero_of_pow_eight (h : ζ ^ 8 = -1) : ζ ≠ 0 := by
  rintro rfl
  norm_num at h

/-- For `ζ ^ 8 = -1` the square of `ζ ^ 2 + ζ ^ (-2)` is `2`. -/
theorem sq_add_inv_sq_sq (h : ζ ^ 8 = -1) : (ζ ^ 2 + (ζ ^ 2)⁻¹) ^ 2 = 2 := by
  have h0 := ne_zero_of_pow_eight h
  field_simp
  linear_combination h

/-- For `ζ ^ 8 = -1` there is a sign `ε` with `ζ ^ 2 + ζ ^ (-2) = ε √2`, and it is `1` exactly
when this sum is `√2`. -/
theorem exists_sign (h : ζ ^ 8 = -1) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ζ ^ 2 + (ζ ^ 2)⁻¹ = ε * (Real.sqrt 2 : ℝ) ∧
      ((ζ ^ 2 + (ζ ^ 2)⁻¹ = (Real.sqrt 2 : ℝ)) ↔ ε = 1) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0] at hs
    norm_num at hs
  have h2 := sq_add_inv_sq_sq h
  rw [← hs, sq_eq_sq_iff_eq_or_eq_neg] at h2
  rcases h2 with h2 | h2
  · exact ⟨1, Or.inl rfl, by rw [h2, one_mul], by simp [h2]⟩
  · refine ⟨-1, Or.inr rfl, by rw [h2, neg_one_mul], ?_⟩
    refine ⟨fun h3 => absurd (h2.symm.trans h3) fun h4 => hs0 ?_, fun h3 => by norm_num at h3⟩
    linear_combination (-1 / 2 : ℂ) * h4

/-- The involution `ζ ↦ ε ζ⁻¹` preserves `ζ ^ 8 = -1` and `ζ ^ 2 + ζ ^ (-2)`. -/
theorem pow_eight_of_sign (h : ζ ^ 8 = -1) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    (ε * ζ⁻¹) ^ 8 = -1 ∧
      (ε * ζ⁻¹) ^ 2 + ((ε * ζ⁻¹) ^ 2)⁻¹ = ζ ^ 2 + (ζ ^ 2)⁻¹ := by
  have h8 : ε ^ 8 = 1 ∧ ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  simp [mul_pow, h8.1, h8.2, h, add_comm, inv_neg]

/-- The first R-symbol of the standard Ising data of `ξ` is `ζ = ε ξ⁻¹`, and the second is
`ζ ^ (-3)`. -/
theorem rSymbols_eq {ξ ε : ℂ} (h : ξ ^ 8 = -1) (hε : ε = 1 ∨ ε = -1)
    (hξ : ξ ^ 2 + (ξ ^ 2)⁻¹ = ε * (Real.sqrt 2 : ℝ)) :
    (ξ - ξ ^ 5) / (Real.sqrt 2 : ℝ) = ε * ξ⁻¹ ∧
      (ξ + ξ ^ 5) / (Real.sqrt 2 : ℝ) = ((ε * ξ⁻¹) ^ 3)⁻¹ := by
  have h0 := ne_zero_of_pow_eight h
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 (by norm_num)).ne'
  have hi : (ξ ^ 2)⁻¹ = -ξ ^ 6 := by
    field_simp
    linear_combination h
  rw [hi] at hξ
  have he : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · field_simp
    linear_combination hξ
  · rw [div_eq_iff hs, mul_pow, mul_inv, inv_pow, inv_inv,
      show ε ^ 3 = ε by linear_combination ε * he]
    have he' : ε⁻¹ = ε := by rcases hε with rfl | rfl <;> norm_num
    rw [he']
    linear_combination ξ ^ 3 * hξ + ξ * h

end StandardForms.SixteenFold
