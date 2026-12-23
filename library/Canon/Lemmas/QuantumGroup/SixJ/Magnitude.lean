import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic

/-!
# The absolute value of a quantum 6j-symbol at a root of unity

The number `QuantumGroup.sixJMagnitude` is the absolute value of the quantum `6j`-symbol in the
factorials `{n}!`, whatever square roots are taken in the triangle coefficients.
-/

open Complex

namespace QuantumGroup

/-- **The absolute value of the quantum `6j`-symbol** at `q = e^{2πi/r}`.  The symbol is
`ζ_r⁻¹ i^λ` times the four triangle coefficients `Δ` and Racah's alternating sum, where `λ` is the
sum of the six colours and `Δ` any square root of the quotient of factorials of the three colours,
times `i ζ_r`. -/
theorem sixJMagnitude_eq_norm (r : ℕ) (a : Fin 6 → ℕ) {Δ : ℕ → ℕ → ℕ → ℂ}
    (hΔ : ∀ i j k, Δ i j k ^ 2 = I * turaevViroZeta r *
      (curlyFactorial r ((i + j - k) / 2) * curlyFactorial r ((i + k - j) / 2) *
        curlyFactorial r ((j + k - i) / 2) / curlyFactorial r ((i + j + k) / 2 + 1))) :
    sixJMagnitude r a = ‖(turaevViroZeta r : ℂ)⁻¹ * I ^ (∑ i, a i) *
      (Δ (a 0) (a 1) (a 2) * Δ (a 0) (a 4) (a 5) * Δ (a 1) (a 3) (a 5) * Δ (a 2) (a 3) (a 4)) *
        racahSum (curlyFactorial r) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)‖ := by
  have hζ : 0 ≤ turaevViroZeta r := by
    refine mul_nonneg zero_le_two ?_
    rcases r with _ | _ | r
    · simp
    · simp
    · refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left (by push_cast; linarith [r.cast_nonneg (α := ℝ)])
        Real.pi_pos.le
  have h : ∀ i j k, ‖Δ i j k‖ = √(turaevViroZeta r) * triangleMagnitude r i j k := fun i j k => by
    rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, hΔ, triangleMagnitude, ← Real.sqrt_mul hζ]
    simp only [norm_mul, norm_div, norm_I, norm_real, Real.norm_of_nonneg hζ, one_mul]
    ring_nf
  simp only [norm_mul, norm_inv, norm_pow, norm_I, one_pow, norm_real, Real.norm_of_nonneg hζ, h,
    sixJMagnitude]
  rcases hζ.eq_or_lt with h0 | h0
  · simp [← h0]
  · field_simp
    rw [show √(turaevViroZeta r) ^ 4 = (√(turaevViroZeta r) ^ 2) ^ 2 by ring, Real.sq_sqrt hζ]
    ring

end QuantumGroup
