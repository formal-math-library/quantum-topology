/-
The state integral of the sister of the figure-eight knot complement at the parameter one.
-/
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightAtOne
import Canon.Lemmas.StatementNotions.StateIntegral.SisterDatum

/-!
# The state integral of the figure-eight sister at `b = 1`

The datum `sisterPair` has the integrand of the figure-eight knot, and `det B` is `-2`.  So its
state integral is that of the knot divided by the square root of `2`.

## Main results

* `StatementNotions.StateIntegral.integrand_sister`: the integrand.
* `StatementNotions.StateIntegral.integral_sister_one`: the value at `b = 1`.
-/

open AndersenKashaev MeasureTheory NeumannZagierDatum
open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

/-- **The integrand of the sister** is that of the figure-eight knot. -/
theorem integrand_sister (b : ℂ) (z : Fin 2 → ℂ) :
    (let c : ℂ := Complex.I * (b + b⁻¹) / 2
      let w : Fin 2 → ℂ := (sisterPair.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec fun i =>
        (sisterPair.ν i : ℂ)
      (∏ i, Complex.faddeevPhiC b (c - z i)) * Complex.exp (-π * Complex.I *
        (c ^ 2 * ∑ i, sisterPair.f i * w i - 2 * c * z ⬝ᵥ w +
          z ⬝ᵥ sisterPair.quadraticMatrix.mulVec z)) *
          Complex.exp (2 * π * ∑ i, (b * (0 : Fin 2 → ℤ) i + b⁻¹ * (0 : Fin 2 → ℤ) i) * z i)) =
      pairIntegrand b 0 (z 0) (z 1) := by
  obtain ⟨D, hA, hB, hν, hf⟩ := exists_datum_figureEight 0
  have h0 : (sisterPair.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![1 / 2, 1 / 2; 1 / 2, -(1 / 2)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sisterPair, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ : sisterPair.quadraticMatrix = D.quadraticMatrix := by
    rw [quadraticMatrix, quadraticMatrix, h0, inv_B hB, hA]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sisterPair, Matrix.mul_apply, Fin.sum_univ_two]
  have hw : (sisterPair.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec (fun i => (sisterPair.ν i : ℂ)) =
      (D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec (fun i => (D.ν i : ℂ)) := by
    rw [h0, inv_B hB, hν]
    funext i
    fin_cases i <;> norm_num [sisterPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h := integrand_figureEight hA hB hν b 0 0 z
  have hf' : sisterPair.f = D.f := by
    rw [hf]
    rfl
  simp only [hQ, hw, hf', zero_smul, hf] at h ⊢
  simpa using h

/-- **The state integral of the sister at `b = 1`** is `2 sinh (V / 2π) / √6`, up to an 8th root of
unity, where `V` is the volume. -/
theorem integral_sister_one {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (h : η 0 + η 1 < 1)
    {F : (Fin 2 → ℂ) → ℂ} (hF : ∀ z, F z = pairIntegrand 1 0 (z 0) (z 1)) :
    ((1 : ℂ) ^ 3 * (√|(sisterPair.B.det : ℝ)| : ℂ))⁻¹ *
        ∫ t : Fin 2 → ℝ, F (fun i => t i + η i * Complex.I) =
      Complex.exp (3 * π * Complex.I / 4) *
        ((2 * Real.sinh (Hyperbolic.figureEightVolume 0 / (2 * π)) / √6 : ℝ) : ℂ) := by
  obtain ⟨D, -, hB, -, hf⟩ := exists_datum_figureEight 0
  have h1 := integral_figureEight_one hB hη h (F := F) fun z => by simp [hF, hf]
  have h2 : √(2 : ℝ) * √3 = √6 := by rw [← Real.sqrt_mul zero_le_two]; norm_num
  have h3 : (√(2 : ℝ) : ℂ) ≠ 0 := by simp
  have h4 : ((1 : ℂ) ^ 3 * (√|(sisterPair.B.det : ℝ)| : ℂ))⁻¹ = (√(2 : ℝ) : ℂ)⁻¹ := by
    norm_num [sisterPair, Matrix.det_fin_two]
  have h5 : ((1 : ℂ) ^ 3 * (√|(D.B.det : ℝ)| : ℂ))⁻¹ = 1 := by
    rw [hB]; simp [Matrix.det_fin_two]
  rw [h5, one_mul] at h1
  rw [h4, h1, hf, ← h2]
  push_cast
  simp only [zero_add, show π * Complex.I * (3 / 4) = 3 * π * Complex.I / 4 by ring]
  field_simp

end StatementNotions.StateIntegral

end
