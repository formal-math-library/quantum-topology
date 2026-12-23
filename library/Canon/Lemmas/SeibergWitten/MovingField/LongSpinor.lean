/-
Spinors that are nearly as long as the vacuum of a large field.
-/
import Canon.Lemmas.SeibergWitten.MovingField.SpinorBounds

/-!
# Spinors that are nearly as long as the vacuum

A solution for a large field that varies has a small part across the vacuum. So where it is nearly
as long as the vacuum, its field is near the given one.

## Main result

* `SeibergWitten.MovingField.exists_norm_sub_le`
-/

open Metric SeibergWitten.ZeroLine
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.MovingField

/-- The distance between the fields of two spinors. -/
private theorem norm_sub_sq_add (s t α β : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    (‖α p‖ ^ 2 - ‖β p‖ ^ 2 - (‖s p‖ ^ 2 - ‖t p‖ ^ 2)) ^ 2 +
        4 * ‖conj (α p) * β p - conj (s p) * t p‖ ^ 2 =
      defect s t α β p ^ 2 + 4 * ‖secondPart s t α β p‖ ^ 2 := by
  simp only [defect, secondPart, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **A spinor that is nearly as long as the vacuum** is near a multiple of it. -/
theorem exists_norm_sub_le (D : ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) : ∃ ε' K : ℝ, 0 < ε' ∧
    0 < K ∧ ∀ κ, K ≤ κ → ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {p : ℂ × ℂ}, IsVacuumOn D U s t →
      IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β →
      closedBall p r ⊆ U → defect s t α β p ≤ ε' →
      |‖α p‖ ^ 2 - ‖β p‖ ^ 2 - (‖s p‖ ^ 2 - ‖t p‖ ^ 2)| ≤ ε ∧
        ‖conj (α p) * β p - conj (s p) * t p‖ ≤ ε := by
  obtain ⟨K, hK, h⟩ := exists_secondPart_le D hr
  refine ⟨ε / 2, K + 8 * K / ε, by positivity, by positivity,
    fun κ hκ U s t α β A p hs hα hp hd => ?_⟩
  have h1 : 0 < 8 * K / ε := by positivity
  have hκ0 : 0 < κ := by linarith
  obtain ⟨h2, h3⟩ := h κ (by linarith) hs hα hp
  have h4 : K / κ ≤ ε / 8 := by
    rw [div_le_iff₀ hκ0]
    have h5 := (div_le_iff₀ hε).1 (show 8 * K / ε ≤ κ by linarith)
    linarith
  have h5 : ‖secondPart s t α β p‖ ^ 2 ≤ K / κ * (ε / 2 + K / κ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ0, mul_comm]
    exact h3.trans (by gcongr)
  have h6 := norm_sub_sq_add s t α β p
  have h7 : K / κ * (ε / 2 + K / κ) ≤ ε / 8 * (ε / 2 + ε / 8) := by gcongr
  have h8 : defect s t α β p ^ 2 ≤ (ε / 2) ^ 2 := sq_le_sq' (by linarith) hd
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖conj (α p) * β p - conj (s p) * t p‖]) hε.le,
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (‖α p‖ ^ 2 - ‖β p‖ ^ 2 -
      (‖s p‖ ^ 2 - ‖t p‖ ^ 2))]) hε.le |>.2⟩

end SeibergWitten.MovingField
