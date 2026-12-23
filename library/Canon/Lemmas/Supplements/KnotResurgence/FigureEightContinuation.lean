/-
The state integral of the figure-eight knot as a function of its parameters.
-/
import Canon.Lemmas.Supplements.KnotResurgence.Continuation
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightTurned
import Canon.Lemmas.FurtherTheorems.StateIntegral.PlaneIntegral
import Canon.Lemmas.FurtherTheorems.StateIntegral.TurnedHolomorphy

/-!
# The state integral of the figure-eight knot for all parameters

The state integral of the figure-eight knot over the plane converges for small parameters only.  As
a function of them it continues to an analytic function: the one-dimensional state integral of
Garoufalidis, Gu and Mariño, which converges for all parameters.

## Main results

* `Supplements.StateIntegral.exists_differentiable_value`: for `0 < A < B` the state integral in
  one variable is an entire function of the coefficient of its linear form.
* `Supplements.FigureEight.isContinued_pair_iff`
-/

noncomputable section

open Complex MeasureTheory Set

open AndersenKashaev (width)

open FurtherTheorems.StateIntegral (HasStateIntegral)

open scoped Real Topology

namespace Supplements.StateIntegral

variable {A : ℝ} {B : ℕ} {b : ℂ}

/-- **For `0 < A < B` the state integral in one variable is an entire function** of the coefficient
of its linear form. -/
theorem exists_differentiable_value (hA : 0 < A) (hAB : A < B) (hb : 0 < b.re) :
    ∃ V : ℂ → ℂ, Differentiable ℂ V ∧ ∀ l m : ℂ, HasStateIntegral (fun _ _ : Unit => (A : ℂ))
      (fun _ => B) (fun _ => l) (fun _ => m) b (V (l * b - m / b)) := by
  obtain ⟨ε, δ, h₁, -, h₂, h₃, h₄⟩ := exists_turned_line hb one_pos
  refine ⟨fun ω => ∫ t, turnedIntegrand A B b ω ε δ t, fun ω₀ => ?_, fun l m =>
    (hasStateIntegral_unit_iff rfl).2 ⟨hb, ε, δ, ⟨h₁, h₂.le, h₃, h₄⟩,
      (integrable_turnedIntegrand_iff hb h₁.le h₂.le h₃ h₄).2
        ⟨.inl (mul_neg_of_neg_of_pos (sub_neg.2 hAB) h₂), .inl (mul_pos hA h₂)⟩, rfl⟩⟩
  obtain ⟨C, hC⟩ := exists_norm_turnedIntegrand hb h₁.le h₂.le h₃ h₄ A B
  replace hC := hC.self_of_nhds
  obtain ⟨c, D, hc, hD⟩ := exists_exponent_le hA hAB h₁.le h₂ (‖ω₀‖ + 1)
  refine AndersenKashaev.differentiableAt_integral_of_dominated one_pos (bound := fun t =>
    Real.exp C * (Real.exp (2 * π * D) * Real.exp (-(2 * π * c) * t ^ 2)))
    (fun ω _ => aestronglyMeasurable_turnedIntegrand hb h₂.le h₃ h₄)
    (((integrable_exp_neg_mul_sq (by positivity)).const_mul _).const_mul _) fun t ω hω => ⟨?_, ?_⟩
  · unfold turnedIntegrand
    fun_prop
  · refine ((hC ω t).2).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hω : ‖ω‖ ≤ ‖ω₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' ω ω₀
      rw [Metric.mem_ball, dist_eq_norm] at hω
      linarith
    linarith [mul_le_mul_of_nonneg_left (hD ω hω t) Real.two_pi_pos.le]

end Supplements.StateIntegral

namespace Supplements.FigureEight

open Supplements.StateIntegral

open FurtherTheorems.StateIntegral.FigureEight (integral_plane pair planeKernel)

variable {b s : ℂ}

/-- The integrand over a horizontal plane. -/
theorem contourIntegrand_eq_planeKernel (hb : b ≠ 0) (l m : Bool → ℂ) (ε t : Bool → ℝ) :
    contourIntegrand (Matrix.of fun _ _ : Bool => 1) 1 (fun j => l j - 1 / 2)
        (fun j => m j + 1 / 2) b ε 0 t =
      planeKernel b (l false * b - m false / b) (l true * b - m true / b)
        (t false + ε false * I) (t true + ε true * I) := by
  rw [contourIntegrand, planeKernel, mul_comm]
  simp only [Pi.one_apply, pow_one, Fintype.prod_bool, Fintype.sum_bool, Pi.zero_apply, ofReal_zero,
    zero_mul, add_zero, mul_one, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
  rw [mul_comm (faddeevPhiC b (t true + _))]
  congr 2
  field_simp
  ring

/-- **The state integral of the figure-eight knot for small parameters** that are zero in the second
variable is a multiple of the one-dimensional one for `(A, B) = (1, 2)`. -/
theorem hasStateIntegral_of_abs_re_lt {l m : Bool → ℂ} (hl : l true = 0) (hm : m true = 0)
    (h : |(l false * b - m false / b).re| < width b / 2)
    (hs : HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 2) (fun _ => l false)
      (fun _ => m false) b s) :
    HasStateIntegral (Matrix.of fun _ _ : Bool => 1) 1 (fun j => l j - 1 / 2)
      (fun j => m j + 1 / 2) b (exp (-(π * I * (4 * (b ^ 2 + (b ^ 2)⁻¹) + 9) / 12)) * s) := by
  have hb := hs.1
  have hb₀ : b ≠ 0 := ne_zero_of_re_pos hb
  set ω := l false * b - m false / b with hω
  obtain ⟨y, h₁, h₂⟩ := exists_between h
  obtain ⟨h₃, h₄⟩ := abs_lt.1 h₁
  have h₅ := (abs_nonneg _).trans_lt h₁
  obtain ⟨d, h₆, h₇⟩ := exists_between (max_lt (lt_min h₅ (by linarith : 0 < y + ω.re))
    (lt_min h₄ (by linarith : ω.re < y + ω.re)))
  obtain ⟨h₈, h₉⟩ := max_lt_iff.1 h₆
  obtain ⟨h₁₀, h₁₁⟩ := lt_min_iff.1 h₇
  let ε : Bool → ℝ := fun j => if j then width b / 2 - d else y
  have hε (j : Bool) : ε j ∈ Ioo 0 (width b / 2) := by
    cases j <;> constructor <;> simp only [ε, Bool.false_eq_true, if_false, if_true] <;> linarith
  have hp := integral_plane (u := ω) (v := 0) hb hε
  have hi := hp.1.2 (by constructor <;> constructor <;>
    simp only [ε, Bool.false_eq_true, if_false, if_true, zero_re] <;> linarith)
  have hy : y ∈ FurtherTheorems.StateIntegral.lineHeights 1 2 b ω :=
    ⟨⟨h₅, h₂⟩, by constructor <;> push_cast <;> linarith⟩
  have h₁₂ := eq_of_hasStateIntegral hs (by
    simpa using FurtherTheorems.StateIntegral.hasStateIntegral_of_mem_lineHeights hb hy)
  have hA : (Matrix.of fun _ _ : Bool => (1 : ℝ)).map ofReal = Matrix.of fun _ _ => 1 := by
    ext; simp
  have e₀ := contourIntegrand_eq_planeKernel hb₀ l m ε
  simp only [hl, hm, zero_mul, zero_div, sub_zero] at e₀
  have h₁₃ := hasStateIntegral_of_integrable (A := Matrix.of fun _ _ : Bool => 1) (B := 1)
    (l := fun j => l j - 1 / 2) (m := fun j => m j + 1 / 2) (ε := ε) (δ := 0) hb (fun j => by
      simpa [hb, width] using hε j) (by
      rw [hA]
      exact hi.congr (.of_forall fun t => (e₀ t).symm))
  rw [hA] at h₁₃
  simp only [e₀] at h₁₃
  rw [← hω, hp.2 hi] at h₁₃
  convert h₁₃ using 1
  have e (x : ℂ) : exp (2 * π * (ω - 0) * x) * (faddeevPhiC b x / faddeevPhiC b (-x - I * 0)) =
      exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12)) *
        (faddeevPhiC b x ^ 2 * exp (-(π * I * x ^ 2) + 2 * π * ω * x)) := by
    rw [mul_zero, sub_zero, sub_zero, div_eq_mul_inv, FurtherTheorems.StateIntegral.inv_faddeevPhiC hb,
      neg_neg, neg_sq, exp_add, exp_neg, exp_neg]
    field_simp
  simp only [h₁₂, e, integral_const_mul]
  rw [← mul_assoc, ← exp_add]
  congr 2
  field_simp
  ring

/-- **The continuation of the state integral of the figure-eight knot** to the parameters `(k, 0)`
and `(k', 0)` is the one-dimensional state integral of Garoufalidis, Gu and Mariño for
`(A, B) = (1, 2)`, up to a factor. -/
theorem isContinued_pair_iff {k k' : ℤ} :
    IsContinued (Matrix.of fun _ _ : Bool => 1) (fun t j => t * pair k 0 j - 1 / 2)
        (fun t j => t * pair k' 0 j + 1 / 2) b
        (exp (-(π * I * (4 * (b ^ 2 + (b ^ 2)⁻¹) + 9) / 12)) * s) ↔
      HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 2) (fun _ => k) (fun _ => k') b s := by
  set c := exp (-(π * I * (4 * (b ^ 2 + (b ^ 2)⁻¹) + 9) / 12)) with hc
  have key (hb : 0 < b.re) : ∃ G : ℝ → ℂ, AnalyticOnNhd ℝ G (Icc 0 1) ∧
      (∀ᶠ t : ℝ in 𝓝 0, HasStateIntegral (Matrix.of fun _ _ : Bool => 1) 1
        (fun j => t * pair k 0 j - 1 / 2) (fun j => t * pair k' 0 j + 1 / 2) b (c * G t)) ∧
      HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 2) (fun _ => k) (fun _ => k') b (G 1) := by
    obtain ⟨V, hV, h⟩ := exists_differentiable_value (A := 1) (B := 2) one_pos
      (by norm_num) hb
    rw [ofReal_one] at h
    set ω := k * b - k' / b with hω
    refine ⟨fun t => V (t * ω), fun t _ => ?_, ?_, ?_⟩
    · exact AnalyticAt.fun_comp (g := V) (f := fun t : ℝ => (t : ℂ) * ω)
        (hV.analyticAt _).restrictScalars ((ofRealCLM.analyticAt t).mul analyticAt_const)
    · have hc : ContinuousAt (fun t : ℝ => |(t * ω).re|) 0 := by fun_prop
      filter_upwards [hc.eventually_lt (continuousAt_const (y := width b / 2))
        (by simpa using half_pos (AndersenKashaev.width_pos hb))] with t ht
      have e : (t * k : ℂ) * b - t * k' / b = t * ω := by rw [hω]; ring
      have h₁ := h (t * k) (t * k')
      rw [e] at h₁
      exact hasStateIntegral_of_abs_re_lt (l := fun j => t * pair k 0 j)
        (m := fun j => t * pair k' 0 j) (by simp) (by simp)
        (by simpa only [FurtherTheorems.StateIntegral.FigureEight.pair_false, e] using ht)
        (by simpa only [FurtherTheorems.StateIntegral.FigureEight.pair_false] using h₁)
    · simpa using h k k'
  constructor
  · intro h
    obtain ⟨s', h₁⟩ := h.exists_hasStateIntegral
    obtain ⟨G, hG, h₃, h₄⟩ := key h₁.1
    rwa [mul_left_cancel₀ (exp_ne_zero _) (h.eq (analyticOnNhd_const.mul hG) h₃)]
  · intro h
    obtain ⟨G, hG, h₃, h₄⟩ := key h.1
    exact ⟨_, analyticOnNhd_const.mul hG, by simp [eq_of_hasStateIntegral h h₄], h₃⟩

end Supplements.FigureEight

end
