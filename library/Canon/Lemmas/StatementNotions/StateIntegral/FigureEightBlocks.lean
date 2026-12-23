/-
The state integral of the figure-eight knot in two variables, in terms of its descendant series.
-/
import Canon.Lemmas.StatementNotions.HolomorphicBlocks.FigureEight
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightDatum

/-!
# The two-variable state integral of the figure-eight knot

Garoufalidis, Gu and Mariño's matrix of the figure-eight knot consists of the series `G⁰` and `G¹`
inside the unit circle and of their values at `q⁻¹` outside.  In terms of it the state integral is
given by one formula on both sides of the positive real line.

## Main results

* `StatementNotions.StateIntegral.integral_lineIntegrand`: the integral in one variable.
* `StatementNotions.StateIntegral.integral_pairIntegrand_eq`: the integral in two variables.
-/

open MeasureTheory AndersenKashaev FigureEightDescendant
open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

variable {b : ℂ}

/-- `W` is the matrix of Garoufalidis, Gu and Mariño for the figure-eight knot. -/
def IsFigureEightMatrix (W : Fin 2 → ℂ → ℤ → ℂ) : Prop :=
  ∀ (q : ℂ) (m : ℤ),
    (‖q‖ < 1 → W 0 q m = gZero q m ∧ W 1 q m = gOne q m) ∧
      (1 < ‖q‖ → W 0 q m = gZero q⁻¹ (-m) ∧ W 1 q m = -gOne q⁻¹ (-m))

/-- There is such a matrix. -/
theorem exists_isFigureEightMatrix : ∃ W, IsFigureEightMatrix W :=
  ⟨fun j q m => if ‖q‖ < 1 then ![gZero q m, gOne q m] j else ![gZero q⁻¹ (-m), -gOne q⁻¹ (-m)] j,
    fun _ _ => ⟨fun h => by simp [h], fun h => by simp [h.not_gt]⟩⟩

variable {W : Fin 2 → ℂ → ℤ → ℂ}

/-- For a parameter in the first quadrant one nome lies inside and one outside the unit circle. -/
theorem norm_nomes {a : ℂ} (ha : 0 < a.re) (him : 0 < a.im) :
    ‖Complex.exp (2 * π * Complex.I * a ^ 2)‖ < 1 ∧
      1 < ‖Complex.exp (2 * π * Complex.I * a⁻¹ ^ 2)‖ := by
  have h1 : ∀ z : ℂ, ‖Complex.exp (2 * π * Complex.I * z ^ 2)‖ =
      Real.exp (-(4 * π * (z.re * z.im))) := fun z => by
    rw [Complex.norm_exp]
    congr 1
    simp [sq]
    ring
  have h2 : a⁻¹.im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 him)
      (Complex.normSq_pos.2 (ne_zero_of_re_pos ha))
  rw [h1, h1, Real.exp_lt_one_iff, Real.one_lt_exp_iff]
  have := Real.pi_pos
  have h3 := inv_re_pos ha
  exact ⟨by have := mul_pos ha him; nlinarith, by have := mul_neg_of_pos_of_neg h3 h2; nlinarith⟩

/-- The integral in one variable, on both sides of the positive real line. -/
theorem integral_lineIntegrand (hW : IsFigureEightMatrix W) (hb : 0 < b.re) (him : b.im ≠ 0)
    (m n : ℤ) {y : ℝ} (hy : |(m * b + n * b⁻¹).re| < y) (hy' : y < width b / 2) :
    ∫ t : ℝ, lineIntegrand b (m * b + n * b⁻¹) (t + y * Complex.I) =
      -(Complex.I / 2) * Complex.exp (π * Complex.I * (b ^ 2 + b⁻¹ ^ 2) / 12) *
        Complex.exp (π * Complex.I * (m * b + n * b⁻¹) * (b + b⁻¹)) *
        (b * W 1 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
            W 0 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n +
          b⁻¹ * W 0 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
            W 1 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n) := by
  have hw : ∀ a : ℂ, width a / 2 = (a + a⁻¹).re / 2 := fun a => by rw [width, Complex.add_re]
  have hneg : ∀ z : ℂ, Complex.exp (-2 * π * Complex.I * z) =
      (Complex.exp (2 * π * Complex.I * z))⁻¹ := fun z => by
    rw [← Complex.exp_neg]; ring_nf
  have hfun : ∀ a l x : ℂ, Complex.faddeevPhiC a x ^ 2 *
      Complex.exp (-π * Complex.I * x ^ 2 + 2 * π * l * x) = lineIntegrand a l x := fun a l x => by
    rw [lineIntegrand]; ring_nf
  rcases lt_or_gt_of_ne him with h | h
  · have hi := inv_re_pos hb
    have him' : 0 < b⁻¹.im := by
      rw [Complex.inv_im]
      exact div_pos (neg_pos.2 h) (Complex.normSq_pos.2 (ne_zero_of_re_pos hb))
    have key := HolomorphicBlocks.integral_faddeevPhiC_sq hi him' n m (h := y)
      (by rwa [inv_inv, add_comm]) (by rwa [← hw, width, inv_inv, add_comm, ← width])
    simp only [inv_inv, hneg, hfun] at key
    obtain ⟨h1, h2⟩ := norm_nomes hi him'
    rw [inv_inv] at h2
    obtain ⟨e1, e2⟩ := (hW _ n).1 h1
    obtain ⟨e3, e4⟩ := (hW _ m).2 h2
    rw [e1, e2, e3, e4]
    have hint : ∀ x, lineIntegrand b (m * b + n * b⁻¹) x =
        lineIntegrand b⁻¹ (n * b⁻¹ + m * b) x := fun x => by
      rw [lineIntegrand, lineIntegrand, faddeevPhiC_inv_of_re_pos hb, add_comm (m * b)]
    simp only [hint, key]
    rw [add_comm (b⁻¹ ^ 2), add_comm b⁻¹, add_comm (n * b⁻¹)]
    ring
  · have key := HolomorphicBlocks.integral_faddeevPhiC_sq hb h m n (h := y) hy (by rwa [← hw])
    simp only [hneg, hfun] at key
    obtain ⟨h1, h2⟩ := norm_nomes hb h
    obtain ⟨e1, e2⟩ := (hW _ m).1 h1
    obtain ⟨e3, e4⟩ := (hW _ n).2 h2
    rw [key, e1, e2, e3, e4]
    ring

/-- **The state integral in two variables** is bilinear in the series of Garoufalidis, Gu and
Mariño, wherever it converges absolutely. -/
theorem integral_pairIntegrand_eq (hW : IsFigureEightMatrix W) (hb : 0 < b.re) (him : b.im ≠ 0)
    (m n : ℤ) {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (h : Integrable fun p : ℝ × ℝ => pairIntegrand b (m * b + n * b⁻¹) (p.1 + η * Complex.I)
      (p.2 + θ * Complex.I)) :
    ∫ p : ℝ × ℝ, pairIntegrand b (m * b + n * b⁻¹) (p.1 + η * Complex.I) (p.2 + θ * Complex.I) =
      -(Complex.I / 2) * Complex.exp (-(3 * π * Complex.I / 4)) *
        Complex.exp (-(π * Complex.I * (b ^ 2 + b⁻¹ ^ 2) / 4)) *
        (b * W 1 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
            W 0 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n +
          b⁻¹ * W 0 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
            W 1 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n) := by
  obtain ⟨h3, h4⟩ := integral_pairIntegrand hb hη hθ h
  have hlt := add_lt_of_integrable hb.ne' hη hθ h
  have h5 := abs_re_lt_of_integrable hb (by linarith) (by linarith) h3
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ (ne_zero_of_re_pos hb)
  have hc : centre b = Complex.I * (b + b⁻¹) / 2 := rfl
  have hc2 : centre b ^ 2 = -(b ^ 2 + b⁻¹ ^ 2 + 2) / 4 := by
    rw [hc]
    linear_combination ((b + b⁻¹) ^ 2 / 4) * Complex.I_sq - hbb / 2
  have hexp : pairFactor b (m * b + n * b⁻¹) *
      Complex.exp (π * Complex.I * (b ^ 2 + b⁻¹ ^ 2) / 12) *
        Complex.exp (π * Complex.I * (m * b + n * b⁻¹) * (b + b⁻¹)) =
      Complex.exp (-(3 * π * Complex.I / 4)) *
        Complex.exp (-(π * Complex.I * (b ^ 2 + b⁻¹ ^ 2) / 4)) := by
    simp only [pairFactor, ← Complex.exp_add]
    congr 1
    rw [← inv_pow]
    linear_combination (2 * π * Complex.I) * hc2 - (2 * π * (m * b + n * b⁻¹)) * hc
  rw [h4, integral_lineIntegrand hW hb him m n h5 (by linarith)]
  linear_combination (-(Complex.I / 2) * (b * W 1 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
    W 0 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n +
      b⁻¹ * W 0 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
        W 1 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n)) * hexp

end StatementNotions.StateIntegral

end
