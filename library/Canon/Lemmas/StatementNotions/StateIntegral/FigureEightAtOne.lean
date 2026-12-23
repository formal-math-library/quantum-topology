/-
The state integral of the figure-eight knot at the parameter one.
-/
import Canon.Lemmas.AndersenKashaev.ComplexDilogarithm
import Canon.Lemmas.StateIntegral.FigureEightValue
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightIntegral

/-!
# The state integral of the figure-eight knot at `b = 1`

The state integral of Dimofte and Garoufalidis's gluing matrices at `b = 1` is the value that
Garoufalidis and Kashaev found for the one-variable integral, up to an 8th root of unity.
-/

open MeasureTheory AndersenKashaev
open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

/-- **The state integral of the figure-eight knot at `b = 1`** is `2 sinh (V / 2π) / √3`, up to an
8th root of unity, where `V` is the volume. -/
theorem integral_figureEight_one {D : NeumannZagierDatum (Fin 2)} (hB : D.B = !![1, 1; 1, 0])
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (h : η 0 + η 1 < 1) {F : (Fin 2 → ℂ) → ℂ}
    (hF : ∀ z, F z = Complex.exp (-(π * Complex.I * (centre 1 ^ 2 * (D.f 0 + D.f 1)))) *
      pairIntegrand 1 0 (z 0) (z 1)) :
    ((1 : ℂ) ^ 3 * (√|(D.B.det : ℝ)| : ℂ))⁻¹ *
        ∫ t : Fin 2 → ℝ, F (fun i => t i + η i * Complex.I) =
      Complex.exp (π * Complex.I * (D.f 0 + D.f 1 + 3 / 4)) *
        ((2 * Real.sinh (Hyperbolic.figureEightVolume 0 / (2 * π)) / √3 : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < (1 : ℂ).re := by simp
  have h1 := integrable_figureEight hF hb hη (by simpa using hη 1) (by norm_num; linarith)
    (by norm_num; linarith)
  obtain ⟨h2, h3⟩ := integral_eq_of_pairIntegrand hF (Complex.exp_ne_zero _) η
  obtain ⟨-, h4⟩ := integral_pairIntegrand hb (hη 0) (hη 1) (h2.1 h1)
  have h5 := StateIntegral.value_one_two_one (1 - η 0) (by linarith [hη 1]) (by linarith [hη 0])
  have hw : width 1 / 2 = 1 := by simp [width]
  have h6 : ∀ t : ℝ, lineIntegrand 1 0 (t + (width 1 / 2 - η 0 : ℝ) * Complex.I) =
      StateIntegral.integrand 1 2 1 (1 - η 0) t := fun t => by
    rw [hw, lineIntegrand, StateIntegral.integrand, ← Complex.ofReal_one,
      faddeevPhiC_ofReal one_pos]
    push_cast
    ring_nf
  simp only [h6] at h4
  rw [h3, h4]
  change _ * (_ * (_ * StateIntegral.value 1 2 1 (1 - η 0))) = _
  rw [h5, Complex.two_mul_im_dilog_eq_figureEightVolume, Real.sinh_eq]
  have hc : centre 1 ^ 2 = -1 := by
    rw [centre]
    linear_combination Complex.I_sq
  have hdet : ((1 : ℂ) ^ 3 * (√|(D.B.det : ℝ)| : ℂ))⁻¹ = 1 := by
    rw [hB]; simp [Matrix.det_fin_two]
  have hexp : Complex.exp (-(π * Complex.I * (-1 * (D.f 0 + D.f 1)))) *
      Complex.exp (π * Complex.I * ((1 ^ 2 + (1 ^ 2)⁻¹) / 6 + 1 / 4 + 2 * -1) -
        2 * π * 0 * centre 1) * Complex.exp (π * Complex.I / 6) =
      Complex.exp (π * Complex.I * (D.f 0 + D.f 1 + 3 / 4)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  rw [hdet, pairFactor, hc, one_mul, ← mul_assoc, ← mul_assoc, hexp]
  congr 2
  ring

end StatementNotions.StateIntegral

end
