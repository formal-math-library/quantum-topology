/-
The series of the figure-eight knot determine the bilinear form of its state integral.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantOne
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightIntegral

/-!
# The bilinear form of the state integral of the figure-eight knot

For `1 / 3 < |b|² < 1` four descendants of the state integral of the figure-eight knot determine the
bilinear form that expresses them in the series of Garoufalidis, Gu and Mariño.

## Main results

* `StatementNotions.StateIntegral.eq_zero_of_bilinear`: the four values of a bilinear form.
* `StatementNotions.StateIntegral.eq_of_integral_figureEight`: the form of the state integral.
-/

open MeasureTheory AndersenKashaev FigureEightDescendant
open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

variable {b q p : ℂ} {W : Fin 2 → ℂ → ℤ → ℂ} {D : NeumannZagierDatum (Fin 2)}

/-- The Casoratian of the columns on both sides of the unit circle. -/
theorem IsFigureEightMatrix.casoratian (hW : IsFigureEightMatrix W) (hq : q ≠ 0) (hq' : ‖q‖ ≠ 1)
    (m : ℤ) : W 0 q m * W 1 q (m + 1) - W 1 q m * W 0 q (m + 1) = 2 := by
  rcases lt_or_gt_of_ne hq' with h | h
  · rw [((hW q m).1 h).1, ((hW q m).1 h).2, ((hW q _).1 h).1, ((hW q _).1 h).2]
    exact FigureEightDescendant.casoratian hq h m
  · rw [((hW q m).2 h).1, ((hW q m).2 h).2, ((hW q _).2 h).1, ((hW q _).2 h).2]
    have h1 := FigureEightDescendant.casoratian (inv_ne_zero hq)
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h) (-(m + 1))
    rw [show -(m + 1) + 1 = -m by ring] at h1
    linear_combination h1

/-- The recurrence of the columns on both sides of the unit circle. -/
theorem IsFigureEightMatrix.recurrence (hW : IsFigureEightMatrix W) (hq : q ≠ 0) (hq' : ‖q‖ ≠ 1)
    (j : Fin 2) (m : ℤ) :
    W j q (m + 1) - (2 - q ^ m) * W j q m + W j q (m - 1) = 0 := by
  rcases lt_or_gt_of_ne hq' with h | h
  · have h1 (k) := (hW q k).1 h
    fin_cases j
    · simpa [fun k => (h1 k).1] using FigureEightDescendant.recurrence hq h m
    · simpa [fun k => (h1 k).2] using recurrence_gOne hq h m
  · have h1 (k) := (hW q k).2 h
    have h2 : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    have h3 := FigureEightDescendant.recurrence (inv_ne_zero hq) h2 (-m)
    have h4 := recurrence_gOne (inv_ne_zero hq) h2 (-m)
    rw [inv_zpow', neg_neg, show -m + 1 = -(m - 1) by ring, show -m - 1 = -(m + 1) by ring] at h3 h4
    fin_cases j
    · simp only [Fin.zero_eta, fun k => (h1 k).1]
      linear_combination h3
    · simp only [Fin.mk_one, fun k => (h1 k).2]
      linear_combination -h4

/-- Two linear equations with a non-zero determinant. -/
theorem eq_zero_of_linear {x y u v u' v' : ℂ} (h : x * u + y * v = 0) (h' : x * u' + y * v' = 0)
    (hd : u * v' - v * u' = 2) : x = 0 ∧ y = 0 :=
  ⟨by linear_combination (v' * h - v * h' - x * hd) / 2,
    by linear_combination (u * h' - u' * h - y * hd) / 2⟩

/-- Three consecutive rows of the matrix and a column of ones are linearly independent. -/
theorem eq_zero_of_rows (hW : IsFigureEightMatrix W) (hq : q ≠ 0) (hq' : ‖q‖ ≠ 1) (m : ℤ)
    {x y z : ℂ} (h : ∀ k ∈ ({m - 1, m, m + 1} : Set ℤ), x * W 0 q k + y * W 1 q k + z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hz : z = 0 := (mul_eq_zero.1 (show q ^ m * z = 0 by
    linear_combination h3 - (2 - q ^ m) * h2 + h1 - x * hW.recurrence hq hq' 0 m -
      y * hW.recurrence hq hq' 1 m)).resolve_left (zpow_ne_zero m hq)
  rw [hz, add_zero] at h2 h3
  exact and_assoc.1 ⟨eq_zero_of_linear h2 h3 (hW.casoratian hq hq' m), hz⟩

/-- **Four values determine a bilinear form** in the rows of the matrix. -/
theorem eq_zero_of_bilinear (hW : IsFigureEightMatrix W) (hq : q ≠ 0) (hq' : ‖q‖ ≠ 1) (hp : p ≠ 0)
    (hp' : ‖p‖ ≠ 1) {K : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ i ∈ ({(0, 0), (1, 0), (1, -1), (2, -1)} : Set (ℤ × ℤ)),
      ∑ j, ∑ l, K j l * W j q i.1 * W l p i.2 = 0) : K = 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Fin.sum_univ_two] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc0 := hW.casoratian hq hq' 0
  have hc1 := hW.casoratian hq hq' 1
  have hc := hW.casoratian hp hp' (-1)
  rw [zero_add] at hc0
  rw [one_add_one_eq_two] at hc1
  rw [neg_add_cancel] at hc
  obtain ⟨a0, a1⟩ := eq_zero_of_linear (x := K 0 0 * W 0 p 0 + K 0 1 * W 1 p 0)
    (y := K 1 0 * W 0 p 0 + K 1 1 * W 1 p 0) (by linear_combination h1)
    (by linear_combination h2) hc0
  obtain ⟨b0, b1⟩ := eq_zero_of_linear (x := K 0 0 * W 0 p (-1) + K 0 1 * W 1 p (-1))
    (y := K 1 0 * W 0 p (-1) + K 1 1 * W 1 p (-1)) (by linear_combination h3)
    (by linear_combination h4) hc1
  obtain ⟨c0, c1⟩ := eq_zero_of_linear b0 a0 hc
  obtain ⟨d0, d1⟩ := eq_zero_of_linear b1 a1 hc
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- Heights at which a descendant converges absolutely. -/
theorem exists_heights {r w : ℝ} (h : |r| < w) :
    ∃ η : Fin 2 → ℝ, (∀ i, 0 < η i) ∧ r < η 1 ∧ η 0 + η 1 < w ∧ η 0 + η 1 - r < w := by
  have h1 := abs_lt.1 h
  have h2 := le_abs_self r
  have h3 := neg_abs_le r
  refine ⟨![(w - |r|) / 4, (w + r) / 2], fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith
  all_goals simp; linarith

/-- The four descendants converge absolutely for `1 / 3 < |b|² < 1`. -/
theorem abs_re_label_lt (hb : 0 < b.re) (h1 : 1 / 3 < Complex.normSq b) (h2 : Complex.normSq b < 1)
    {i : ℤ × ℤ} (hi : i ∈ ({(0, 0), (1, 0), (1, -1), (2, -1)} : Set (ℤ × ℤ))) :
    |(i.1 * b + i.2 * b⁻¹).re| < (b + b⁻¹).re / 2 := by
  have h3 : b⁻¹.re = b.re / Complex.normSq b := Complex.inv_re b
  have h0 : 0 < Complex.normSq b := by linarith
  have h4 : b.re < b⁻¹.re := by rw [h3, lt_div_iff₀ h0]; nlinarith
  have h5 : b⁻¹.re < 3 * b.re := by rw [h3, div_lt_iff₀ h0]; nlinarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> rw [abs_lt] <;> constructor <;>
    simp <;> linarith

/-- **The bilinear form of the state integral** of the figure-eight knot, for `1 / 3 < |b|² < 1`. -/
theorem eq_of_integral_figureEight (hB : D.B = !![1, 1; 1, 0]) (hW : IsFigureEightMatrix W)
    (hb : 0 < b.re) (him : b.im ≠ 0) (h1 : 1 / 3 < Complex.normSq b) (h2 : Complex.normSq b < 1)
    {F : ℤ → ℤ → (Fin 2 → ℂ) → ℂ} (hF : ∀ m n z, F m n z =
      Complex.exp (-(π * Complex.I * (centre b ^ 2 * (D.f 0 + D.f 1)))) *
        pairIntegrand b (m * b + n * b⁻¹) (z 0) (z 1)) {K : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ (m n : ℤ) (η : Fin 2 → ℝ), (∀ i, 0 < η i) →
      (Integrable fun t : Fin 2 → ℝ => F m n fun i => t i + η i * Complex.I) →
        (b ^ 3 * (√|(D.B.det : ℝ)| : ℂ))⁻¹ *
            ∫ t : Fin 2 → ℝ, F m n (fun i => t i + η i * Complex.I) =
          ∑ j, ∑ l, K j l * W j (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
            W l (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n) :
    K = (-(Complex.I / 2) * Complex.exp (π * Complex.I * (2 * (D.f 0 + D.f 1) - 3) / 4) *
      Complex.exp (π * Complex.I * ((D.f 0 + D.f 1 - 1) / 4) * (b ^ 2 + b⁻¹ ^ 2))) •
        !![0, b⁻¹ ^ 4; b⁻¹ ^ 2, 0] := by
  have hn : ‖Complex.exp (2 * π * Complex.I * b ^ 2)‖ ≠ 1 ∧
      ‖Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)‖ ≠ 1 := by
    rcases lt_or_gt_of_ne him with h3 | h3
    · have him' : 0 < b⁻¹.im := by
        rw [Complex.inv_im]
        exact div_pos (neg_pos.2 h3) (Complex.normSq_pos.2 (ne_zero_of_re_pos hb))
      have h4 := norm_nomes (inv_re_pos hb) him'
      rw [inv_inv] at h4
      exact ⟨h4.2.ne', h4.1.ne⟩
    · exact ⟨(norm_nomes hb h3).1.ne, (norm_nomes hb h3).2.ne'⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_bilinear hW (Complex.exp_ne_zero _) hn.1 (Complex.exp_ne_zero _) hn.2
    fun i hi => ?_
  obtain ⟨η, hη, h3, h4, h5⟩ := exists_heights (abs_re_label_lt hb h1 h2 hi)
  have h6 := integrable_figureEight (hF i.1 i.2) hb hη h3 h4 h5
  have h7 := h i.1 i.2 η hη h6
  rw [integral_figureEight hB hW hb him i.1 i.2 hη (hF i.1 i.2) h6] at h7
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h7 ⊢
  linear_combination -h7

end StatementNotions.StateIntegral

end
