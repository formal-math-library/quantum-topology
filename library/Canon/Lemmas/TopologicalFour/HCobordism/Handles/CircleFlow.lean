/-
A flow of the circle with one source and one sink, in rational coordinates.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Circle

/-!
# The flow of the circle with one source and one sink

On the unit circle of points `x + i y` the field `(-y², x y)` has a source at `1` and a sink at
`-1`.  Its time map of exponential `e` is rational: with `D = (1 + x) + e² (1 - x)` it takes the
point to `((1 + x) - e² (1 - x)) / D + i (2 e y) / D`.

## Main results

* `TopologicalFour.HCobordism.turn`, `turn_turn`, `turn_one`: the flow.
* `TopologicalFour.HCobordism.hasDerivAt_turn`: its field.
* `TopologicalFour.HCobordism.tendsto_turn`: backwards all but `-1` tend to `1`.
-/

open Complex Filter Topology

noncomputable section

namespace TopologicalFour.HCobordism

/-- The denominator of the turn. -/
def turnDen (e : ℝ) (ω : ℂ) : ℝ :=
  (1 + ω.re) + e ^ 2 * (1 - ω.re)

/-- The time map of exponential `e` of the flow of the circle from `1` to `-1`. -/
def turn (e : ℝ) (ω : ℂ) : ℂ :=
  ⟨((1 + ω.re) - e ^ 2 * (1 - ω.re)) / turnDen e ω, 2 * e * ω.im / turnDen e ω⟩

theorem sq_re_add_sq_im {ω : ℂ} (hω : ‖ω‖ = 1) : ω.re ^ 2 + ω.im ^ 2 = 1 := by
  have h := congrArg (· ^ 2) hω
  simp only [Complex.sq_norm, normSq_apply, one_pow] at h
  linarith

theorem abs_re_le_one {ω : ℂ} (hω : ‖ω‖ = 1) : -1 ≤ ω.re ∧ ω.re ≤ 1 :=
  abs_le.1 ((abs_re_le_norm ω).trans hω.le)

theorem turnDen_pos {e : ℝ} (he : e ≠ 0) {ω : ℂ} (hω : ‖ω‖ = 1) : 0 < turnDen e ω := by
  obtain ⟨h1, h2⟩ := abs_re_le_one hω
  have := pow_pos (abs_pos.2 he) 2
  rw [sq_abs] at this
  unfold turnDen
  rcases lt_or_eq_of_le h1 with h | h
  · nlinarith [mul_nonneg this.le (sub_nonneg.2 h2)]
  · rw [← h]; linarith

theorem norm_turn {e : ℝ} (he : e ≠ 0) {ω : ℂ} (hω : ‖ω‖ = 1) : ‖turn e ω‖ = 1 := by
  have hD := (turnDen_pos he hω).ne'
  have h := sq_re_add_sq_im hω
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, Complex.sq_norm, normSq_apply,
    one_pow, turn]
  field_simp
  unfold turnDen
  linear_combination (4 * e ^ 2) * h

theorem turn_one {ω : ℂ} : turn 1 ω = ω := by
  refine Complex.ext ?_ ?_ <;> simp only [turn, turnDen] <;> ring

theorem turn_turn {e e' : ℝ} (he' : e' ≠ 0) {ω : ℂ} (hω : ‖ω‖ = 1) :
    turn e (turn e' ω) = turn (e * e') ω := by
  have hD := (turnDen_pos he' hω).ne'
  have hp : 1 + (turn e' ω).re = 2 * (1 + ω.re) / turnDen e' ω := by
    simp only [turn]
    rw [eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD]
    simp only [turnDen]
    ring
  have hm : 1 - (turn e' ω).re = 2 * e' ^ 2 * (1 - ω.re) / turnDen e' ω := by
    simp only [turn]
    rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [turnDen]
    ring
  have hden : turnDen e (turn e' ω) = 2 * turnDen (e * e') ω / turnDen e' ω := by
    rw [show turnDen e (turn e' ω) =
      (1 + (turn e' ω).re) + e ^ 2 * (1 - (turn e' ω).re) from rfl, hp, hm, ← mul_div_assoc,
      ← add_div]
    congr 1
    simp only [turnDen]
    ring
  refine Complex.ext ?_ ?_
  · show ((1 + (turn e' ω).re) - e ^ 2 * (1 - (turn e' ω).re)) / turnDen e (turn e' ω) = _
    rw [hden, hp, hm, ← mul_div_assoc, ← sub_div, div_div_div_cancel_right₀ hD]
    simp only [turn]
    rw [show 2 * (1 + ω.re) - e ^ 2 * (2 * e' ^ 2 * (1 - ω.re)) =
      2 * ((1 + ω.re) - (e * e') ^ 2 * (1 - ω.re)) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  · show 2 * e * (turn e' ω).im / turnDen e (turn e' ω) = _
    rw [hden]
    simp only [turn]
    rw [← mul_div_assoc, div_div_div_cancel_right₀ hD,
      show 2 * e * (2 * e' * ω.im) = 2 * (2 * (e * e') * ω.im) by ring,
      mul_div_mul_left _ _ two_ne_zero]

/-- The sink is fixed. -/
theorem turn_neg_one {e : ℝ} (he : e ≠ 0) : turn e (-1) = -1 := by
  refine Complex.ext ?_ ?_ <;> simp [turn, turnDen, he]

/-- The velocity of the flow at time zero. -/
theorem hasDerivAt_turn {ω : ℂ} (hω : ‖ω‖ = 1) :
    HasDerivAt (fun t => turn (Real.exp t) ω) (I * (ω.im : ℂ) * ω) 0 := by
  have h := sq_re_add_sq_im hω
  have he : HasDerivAt (fun t => Real.exp t) 1 0 := by simpa using Real.hasDerivAt_exp 0
  have he2 : HasDerivAt (fun t => Real.exp t ^ 2 * (1 - ω.re)) (2 * (1 - ω.re)) 0 :=
    ((he.pow 2).mul_const (1 - ω.re)).congr_deriv (by simp)
  have hD : HasDerivAt (fun t => turnDen (Real.exp t) ω) (2 * (1 - ω.re)) 0 :=
    he2.const_add (1 + ω.re)
  have h0 : turnDen (Real.exp 0) ω = 2 := by rw [Real.exp_zero, turnDen]; ring
  have hx : HasDerivAt (fun t => (turn (Real.exp t) ω).re) (-ω.im ^ 2) 0 := by
    refine ((he2.const_sub (1 + ω.re)).div hD (by rw [h0]; norm_num)).congr_deriv ?_
    rw [h0, Real.exp_zero]
    linear_combination h
  have hy : HasDerivAt (fun t => (turn (Real.exp t) ω).im) (ω.re * ω.im) 0 := by
    refine (((he.const_mul 2).mul_const ω.im).div hD (by rw [h0]; norm_num)).congr_deriv ?_
    rw [h0, Real.exp_zero]
    ring
  have hc := equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (hx.prodMk hy)
  refine (hc.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · exact Complex.ext (by simp) (by simp)
  · refine Complex.ext ?_ ?_ <;> simp <;> ring

/-- Backwards every point but the sink tends to the source. -/
theorem tendsto_turn {ω : ℂ} (hω : ‖ω‖ = 1) (hne : ω ≠ -1) :
    Tendsto (fun t => turn (Real.exp t) ω) atBot (𝓝 1) := by
  have hre : ω.re ≠ -1 := fun h => hne (Complex.ext (by simpa using h) (by
    simpa [h] using sq_re_add_sq_im hω))
  have h1 : (1 : ℝ) + ω.re ≠ 0 := fun h => hre (by linarith)
  have hc : ContinuousAt (fun e => turn e ω) 0 := by
    have hD : ContinuousAt (fun e => turnDen e ω) 0 := by unfold turnDen; fun_prop
    have h0 : turnDen 0 ω ≠ 0 := by simpa [turnDen] using h1
    exact equivRealProdCLM.symm.continuous.continuousAt.comp
      (((show ContinuousAt (fun e : ℝ => (1 + ω.re) - e ^ 2 * (1 - ω.re)) 0 by fun_prop).div
        hD h0).prodMk ((show ContinuousAt (fun e : ℝ => 2 * e * ω.im) 0 by fun_prop).div hD h0))
  have h0 : turn 0 ω = 1 := by
    refine Complex.ext ?_ ?_ <;> simp [turn, turnDen, h1]
  exact h0 ▸ hc.tendsto.comp Real.tendsto_exp_atBot

end TopologicalFour.HCobordism

end
