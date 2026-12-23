/-
The bilinear form of the state integral of the figure-eight knot.
-/
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightIntegral
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightSeries

/-!
# The bilinear form of the state integral of the figure-eight knot

The entries of Garoufalidis, Gu and Mariño's matrix of the figure-eight knot are Laurent series on
both sides of the unit circle, and the state integral is one bilinear form in them.

## Main results

* `StatementNotions.StateIntegral.exists_hasSum_figureEight`: the entries are Laurent series.
* `StatementNotions.StateIntegral.exists_form_figureEight`: the bilinear form.
-/

open MeasureTheory AndersenKashaev FigureEightDescendant
open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

variable {W : Fin 2 → ℂ → ℤ → ℂ} {D : NeumannZagierDatum (Fin 2)}

/-- The entries of the matrix are Laurent series on both sides of the unit circle. -/
theorem exists_hasSum_figureEight (hW : IsFigureEightMatrix W) (j : Fin 2) (m : ℤ) :
    ∃ (d : ℤ) (f g : ℕ → ℚ), ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      HasSum (fun n : ℕ => (f n : ℂ) * q ^ (n + d)) (W j q m) ∧
        HasSum (fun n : ℕ => (g n : ℂ) * q ^ (n + d)) (W j q⁻¹ m) := by
  have hin : ∀ q : ℂ, ‖q‖ < 1 → _ := fun q hq => (hW q m).1 hq
  have hout : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → _ := fun q h0 hq => (hW q⁻¹ m).2 (by
    rw [norm_inv]; exact (one_lt_inv₀ h0).2 hq)
  simp only [inv_inv] at hout
  refine ⟨-((m.natAbs ^ 2 : ℕ) : ℤ), ?_⟩
  fin_cases j
  · obtain ⟨f, hf⟩ := exists_hasSum_gZero m
    obtain ⟨g, hg⟩ := exists_hasSum_gZero (-m)
    rw [Int.natAbs_neg] at hg
    exact ⟨f, g, fun q h0 hq => ⟨(hin q hq).1 ▸ hf q (norm_pos_iff.1 h0) hq,
      (hout q h0 hq).1 ▸ hg q (norm_pos_iff.1 h0) hq⟩⟩
  · obtain ⟨f, hf⟩ := exists_hasSum_gOne m
    obtain ⟨g, hg⟩ := exists_hasSum_gOne (-m)
    rw [Int.natAbs_neg] at hg
    exact ⟨f, -g, fun q h0 hq => ⟨(hin q hq).2 ▸ hf q (norm_pos_iff.1 h0) hq,
      (hout q h0 hq).2 ▸ by simpa using (hg q (norm_pos_iff.1 h0) hq).neg⟩⟩

/-- **The bilinear form** of the state integral of the figure-eight knot, in the entries of a matrix
`W'` whose entries inside the unit circle times those outside are proportional to those of `W`. -/
theorem exists_form_figureEight (hB : D.B = !![1, 1; 1, 0]) (hW : IsFigureEightMatrix W)
    {W' : Fin 2 → ℂ → ℤ → ℂ} {r : ℂ} (hr : r ≠ 0)
    (h : ∀ q p : ℂ, ‖q‖ < 1 → 1 < ‖p‖ → ∀ j l m n,
      W' j q m * W' l p n = r * (W j q m * W l p n))
    {F : ℂ → ℤ → ℤ → (Fin 2 → ℂ) → ℂ} (hF : ∀ b m n z, F b m n z =
      Complex.exp (-(π * Complex.I * (centre b ^ 2 * (D.f 0 + D.f 1)))) *
        pairIntegrand b (m * b + n * b⁻¹) (z 0) (z 1)) :
    ∃ (κ : Fin 2 → ℤ) (c : Matrix (Fin 2) (Fin 2) ℚ) (C : ℂ) (e : ℚ), c.det ≠ 0 ∧ C ≠ 0 ∧
      ∀ b : ℂ, 0 < b.re → b.im ≠ 0 →
        (∃ η : Fin 2 → ℝ, (∀ i, 0 < η i) ∧
          Integrable fun t : Fin 2 → ℝ => F b 0 0 fun i => t i + η i * Complex.I) ∧
        ∀ (m n : ℤ) (η : Fin 2 → ℝ), (∀ i, 0 < η i) →
          (Integrable fun t : Fin 2 → ℝ => F b m n fun i => t i + η i * Complex.I) →
            (b ^ 3 * (√|(D.B.det : ℝ)| : ℂ))⁻¹ *
                ∫ t : Fin 2 → ℝ, F b m n (fun i => t i + η i * Complex.I) =
              C * Complex.exp (π * Complex.I * e * (b ^ 2 + b⁻¹ ^ 2)) *
                ∑ j, ∑ l, c j l * b ^ κ j * W' j (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
                  W' l (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n := by
  refine ⟨![-4, -2], !![0, 1; 1, 0],
    -(Complex.I / 2) * Complex.exp (π * Complex.I * (2 * (D.f 0 + D.f 1) - 3) / 4) / r,
    (D.f 0 + D.f 1 - 1) / 4, by simp [Matrix.det_fin_two], by simp [hr],
    fun b hb him => ⟨?_, fun m n η hη hint => ?_⟩⟩
  · have hpos : 0 < (b + b⁻¹).re := by
      rw [Complex.add_re]; exact add_pos hb (inv_re_pos hb)
    have h1 := hF b 0 0
    simp only [Int.cast_zero, zero_mul, add_zero] at h1
    exact ⟨fun _ => (b + b⁻¹).re / 5, fun _ => by positivity, integrable_figureEight h1 hb
      (fun _ => by positivity) (by rw [Complex.zero_re]; positivity) (by linarith)
      (by rw [Complex.zero_re]; linarith)⟩
  · have h2 : b⁻¹ ^ 2 = b ^ (-2 : ℤ) := by rw [inv_pow, zpow_neg, zpow_ofNat]
    have h4 : b⁻¹ ^ 4 = b ^ (-4 : ℤ) := by rw [inv_pow, zpow_neg, zpow_ofNat]
    rw [integral_figureEight hB hW hb him m n hη (hF b m n) hint]
    have key (j l : Fin 2) : W' j (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
          W' l (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n =
        r * (W j (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
          W l (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n) := by
      rcases lt_or_gt_of_ne him with h3 | h3
      · have h5 := norm_nomes (inv_re_pos hb) (by
          rw [Complex.inv_im]
          exact div_pos (neg_pos.2 h3) (Complex.normSq_pos.2 (ne_zero_of_re_pos hb)))
        rw [inv_inv] at h5
        rw [mul_comm, h _ _ h5.1 h5.2, mul_comm (W l _ _)]
      · exact h _ _ (norm_nomes hb h3).1 (norm_nomes hb h3).2 j l m n
    simp only [Fin.sum_univ_two, mul_assoc _ (W' _ _ m), key, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← h2, ← h4]
    generalize b⁻¹ ^ 2 = x
    push_cast
    field_simp
    ring

end StatementNotions.StateIntegral

end
