/-
The generator of the translations along the axis of a hyperbolic matrix.
-/
import Canon.Lemmas.Teichmuller.Penner.WPStrip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The axis generator and the variation of the translation length

For a real unimodular matrix `M` of trace `2 cosh (L / 2)` with `L ≠ 0`, the matrix
`A = (M - cosh (L / 2)) / (2 sinh (L / 2))` is traceless of determinant `-1/4` and commutes
with `M`. Along a curve of such matrices the trace of `M⁻¹ A M'` is half the derivative of `L`.
-/

namespace Teichmuller.Penner

open Matrix Real

/-- The generator of the translations along the axis of a unimodular matrix `M` of translation
length `L`. -/
noncomputable def axisGen (M : Matrix (Fin 2) (Fin 2) ℝ) (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * sinh (L / 2))⁻¹ • (M - cosh (L / 2) • 1)

/-- The axis generator has trace zero. -/
theorem axisGen_trace {M : Matrix (Fin 2) (Fin 2) ℝ} {L : ℝ}
    (htr : Matrix.trace M = 2 * cosh (L / 2)) :
    axisGen M L 0 0 + axisGen M L 1 1 = 0 := by
  rw [Matrix.trace_fin_two] at htr
  simp only [axisGen, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul]
  linear_combination (2 * sinh (L / 2))⁻¹ * htr

/-- A matrix is the combination of the identity and its axis generator. -/
theorem cosh_smul_add_sinh_smul_axisGen {M : Matrix (Fin 2) (Fin 2) ℝ} {L : ℝ} (hL : L ≠ 0) :
    cosh (L / 2) • 1 + (2 * sinh (L / 2)) • axisGen M L = M := by
  have h : 2 * sinh (L / 2) ≠ 0 := by
    simpa [Real.sinh_eq_zero] using hL
  rw [axisGen, smul_inv_smul₀ h, add_sub_cancel]

/-- The axis generator has determinant `-1/4`. -/
theorem axisGen_det {M : Matrix (Fin 2) (Fin 2) ℝ} {L : ℝ} (hL : L ≠ 0) (hdet : M.det = 1)
    (htr : Matrix.trace M = 2 * cosh (L / 2)) : 4 * (axisGen M L).det = -1 := by
  have h : sinh (L / 2) ≠ 0 := by simpa [Real.sinh_eq_zero] using hL
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  rw [axisGen, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  field_simp
  linear_combination
    4 * hdet - 4 * cosh (L / 2) * htr - 4 * cosh_sq_sub_sinh_sq (L / 2)

/-- The twist pairing is half the derivative of the translation length. -/
theorem trace_adjugate_axisGen_mul {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {L : ℝ → ℝ} {L' t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun u => M u i j) (M' i j) t) (hdet : ∀ u, (M u).det = 1)
    (htr : ∀ u, Matrix.trace (M u) = 2 * cosh (L u / 2)) (hL : HasDerivAt L L' t)
    (h0 : L t ≠ 0) :
    Matrix.trace ((M t).adjugate * axisGen (M t) (L t) * M') = L' / 2 := by
  have hs : sinh (L t / 2) ≠ 0 := by simpa [Real.sinh_eq_zero] using h0
  have hvar : Matrix.trace ((M t).adjugate * M') = 0 := by
    have h1 : HasDerivAt (fun u => M u 0 0 * M u 1 1 - M u 0 1 * M u 1 0)
        (M' 0 0 * M t 1 1 + M t 0 0 * M' 1 1 -
          (M' 0 1 * M t 1 0 + M t 0 1 * M' 1 0)) t :=
      ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
    have h2 : HasDerivAt (fun u => M u 0 0 * M u 1 1 - M u 0 1 * M u 1 0) 0 t := by
      simpa [← Matrix.det_fin_two, hdet] using hasDerivAt_const t (1 : ℝ)
    have h := h1.unique h2
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.adjugate_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, empty_val']
    linear_combination h
  have hder : Matrix.trace M' = sinh (L t / 2) * L' := by
    have h1 : HasDerivAt (fun u => M u 0 0 + M u 1 1) (M' 0 0 + M' 1 1) t :=
      (hM 0 0).add (hM 1 1)
    have h2 : HasDerivAt (fun u => M u 0 0 + M u 1 1) (2 * (sinh (L t / 2) * (L' / 2))) t := by
      simpa [← Matrix.trace_fin_two, htr] using (((Real.hasDerivAt_cosh (L t / 2)).comp t (hL.div_const 2)).const_mul (2 : ℝ))
    rw [Matrix.trace_fin_two, h1.unique h2]
    ring
  have heq : cosh (L t / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (2 * sinh (L t / 2)) • axisGen (M t) (L t) = M t := cosh_smul_add_sinh_smul_axisGen h0
  have key := two_mul_trace_adjugate_mul (axisGen_trace (htr t)) (axisGen_det h0 (hdet t) (htr t))
    (cosh_sq_sub_sinh_sq (L t / 2)) M' (by rw [heq]; exact hvar)
  rw [heq, hder] at key
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs)
  rw [key]
  ring

end Teichmuller.Penner
