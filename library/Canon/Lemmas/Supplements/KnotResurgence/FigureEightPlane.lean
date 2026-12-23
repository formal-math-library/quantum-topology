/-
The state integral of the figure-eight knot for all integer parameters.
-/
import Canon.Lemmas.Supplements.KnotResurgence.DilogarithmBound
import Canon.Lemmas.KnotResurgence.StateIntegral.FigureEightValue

/-!
# The state integral of the figure-eight knot in the plane of its parameters

One integration turns the two-dimensional state integral of the figure-eight knot into an integral
over a line.  When the line is lowered and its ends are turned up, that integral converges for all
parameters, and it is an entire function of them.

## Main results

* `NeumannZagierDatum.FigureEight.exists_hasStateIntegral`: the state integral of the figure-eight
  knot has a value for all integer parameters.
-/

noncomputable section

open Complex MeasureTheory Set

open AndersenKashaev (width width_pos)

open scoped Real Topology

namespace Supplements.FigureEight

open Supplements.StateIntegral

open FurtherTheorems.StateIntegral.FigureEight (integral_plane planeKernel)

variable {b ω ζ : ℂ} {ε δ : ℝ}

/-- The integrand that remains after one integration, with the frequencies `ω + ζ` and `ζ`. -/
def lineKernel (b ω ζ x : ℂ) : ℂ :=
  exp (2 * π * ω * x) * (faddeevPhiC b x * (faddeevPhiC b (x + I * ζ) *
    exp (-(π * I * (x + I * ζ) ^ 2))))

/-- The points between a horizontal line and a line with turned up ends. -/
def belowLine (ε δ M : ℝ) : Set ℂ := {x | -M ≤ x.im ∧ x.im ≤ ε + δ * |x.re|}

/-- The growth of the integrand. -/
theorem exists_norm_lineKernel_le (hb : 0 < b.re) (hε : 0 ≤ ε) (hδ : 0 < δ) (h : δ * |b.im| < b.re)
    (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) (M N : ℝ) :
    ∃ C : ℝ, ∀ ω ζ x : ℂ, ‖ζ‖ ≤ N → x ∈ belowLine ε δ M → x + I * ζ ∈ belowLine ε δ M →
      ‖lineKernel b ω ζ x‖ ≤ Real.exp (2 * π * (C - |x.re| * x.im +
        (‖ω‖ + ‖ζ‖) * (|x.re| + |x.im|))) := by
  obtain ⟨C, hC⟩ := exists_norm_faddeevPhiC_le_exp hb hε hδ h h' M
  refine ⟨C / π + N ^ 2, fun ω ζ x hζ hx hy => ?_⟩
  have h1 := hC x hx.1 hx.2
  have h2 := hC (x + I * ζ) hy.1 hy.2
  have h3 : (2 * π * ω * x).re ≤ 2 * π * (‖ω‖ * (|x.re| + |x.im|)) := by
    rw [mul_assoc, ← ofReal_ofNat, ← ofReal_mul, re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ((re_le_norm _).trans ?_) Real.two_pi_pos.le
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_abs_re_add_abs_im x) (norm_nonneg _)
  set y := x + I * ζ with hy'
  have hyr : y.re = x.re - ζ.im := by simp [hy']; ring
  have hyi : y.im = x.im + ζ.re := by simp [hy']
  have h4 : (-(π * I * y ^ 2)).re = 2 * π * (y.re * y.im) := by
    simp [sq]
    ring
  have h5 : |min y.re 0 - min x.re 0| ≤ ‖ζ‖ := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [hyr, sub_sub_cancel_left, sub_zero, abs_neg, abs_zero, max_eq_left (abs_nonneg _)]
    exact abs_im_le_norm ζ
  have h6 : |min x.re 0| ≤ |x.re| := by
    rw [abs_of_nonpos (min_le_right _ _)]
    rcases le_total x.re 0 with h | h
    · rw [min_eq_left h]
      exact neg_le_abs _
    · rw [min_eq_right h, neg_zero]
      exact abs_nonneg _
  have h7 : |y.im| ≤ |x.im| + ‖ζ‖ := by
    rw [hyi]
    exact (abs_add_le _ _).trans (by gcongr; exact abs_re_le_norm ζ)
  have h8 : min y.re 0 * y.im ≤ min x.re 0 * x.im + ‖ζ‖ * (|x.im| + ‖ζ‖) + |x.re| * ‖ζ‖ := by
    have h9 : (min y.re 0 - min x.re 0) * y.im ≤ ‖ζ‖ * (|x.im| + ‖ζ‖) :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul h5 h7 (abs_nonneg _) (norm_nonneg _)))
    have h10 : min x.re 0 * ζ.re ≤ |x.re| * ‖ζ‖ :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul h6 (abs_re_le_norm ζ) (abs_nonneg _) (abs_nonneg _)))
    have h11 : y.im - x.im = ζ.re := by rw [hyi]; ring
    rw [← h11] at h10
    linarith
  have h9 (a : ℝ) : max a 0 = a - min a 0 := by linarith [min_add_max a 0]
  have h10 : |x.re| * x.im = x.re * x.im - 2 * (min x.re 0 * x.im) := by
    rcases le_total x.re 0 with h | h
    · rw [min_eq_left h, abs_of_nonpos h]
      ring
    · rw [min_eq_right h, abs_of_nonneg h]
      ring
  have h11 : ‖ζ‖ ^ 2 ≤ N ^ 2 := by gcongr
  have h12 : -(max x.re 0 * x.im) - max y.re 0 * y.im + y.re * y.im ≤
      N ^ 2 - |x.re| * x.im + ‖ζ‖ * (|x.re| + |x.im|) := by
    rw [h9, h9]
    linarith
  rw [lineKernel, ← hy', norm_mul, norm_mul, norm_mul, norm_exp, norm_exp, h4]
  calc Real.exp (2 * π * ω * x).re * (‖faddeevPhiC b x‖ * (‖faddeevPhiC b y‖ *
        Real.exp (2 * π * (y.re * y.im))))
      ≤ Real.exp (2 * π * (‖ω‖ * (|x.re| + |x.im|))) * (Real.exp (C - 2 * π * max x.re 0 * x.im) *
          (Real.exp (C - 2 * π * max y.re 0 * y.im) * Real.exp (2 * π * (y.re * y.im)))) := by
        gcongr
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h13 := mul_le_mul_of_nonneg_left h12 Real.two_pi_pos.le
        have h14 : 2 * π * (C / π) = 2 * C := by field_simp
        linarith

/-- The integrand is holomorphic below the poles, in its argument and in its frequencies. -/
theorem differentiableAt_lineKernel (hb : 0 < b.re) (hδ : 0 ≤ δ) (h : δ * |b.im| < b.re)
    (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) {f g k : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (hk : DifferentiableAt ℂ k z)
    (h₁ : (k z).im ≤ ε + δ * |(k z).re|)
    (h₂ : (k z + I * g z).im ≤ ε + δ * |(k z + I * g z).re|) :
    DifferentiableAt ℂ (fun z => lineKernel b (f z) (g z) (k z)) z := by
  have h3 {x : ℂ} (hx : x.im ≤ ε + δ * |x.re|) : DifferentiableAt ℂ (faddeevPhiC b) x :=
    FurtherNotions.differentiableAt_faddeevPhiC_right hb (ne_pole hb hδ h h' hx)
  have h4 : DifferentiableAt ℂ (fun z => faddeevPhiC b (k z)) z :=
    DifferentiableAt.comp (g := faddeevPhiC b) z (h3 h₁) hk
  have h5 : DifferentiableAt ℂ (fun z => faddeevPhiC b (k z + I * g z)) z :=
    DifferentiableAt.comp (g := faddeevPhiC b) (f := fun z => k z + I * g z) z (h3 h₂) (by fun_prop)
  unfold lineKernel
  fun_prop

/-- A point of the lowered line with turned up ends. -/
def loweredPoint (κ δ s : ℝ) : ℂ := s + ((-κ : ℝ) + δ * |s|) * I

@[simp] theorem re_loweredPoint (κ δ s : ℝ) : (loweredPoint κ δ s).re = s := by
  simp [loweredPoint]

@[simp] theorem im_loweredPoint (κ δ s : ℝ) : (loweredPoint κ δ s).im = -κ + δ * |s| := by
  simp [loweredPoint]

/-- The lowered line lies below the poles of both quantum dilogarithms. -/
theorem loweredPoint_mem (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {K : ℝ} (hK : 0 ≤ K) (hζ : ‖ζ‖ ≤ K) (s : ℝ) :
    loweredPoint ((1 + δ) * K) δ s ∈ belowLine ε δ ((2 + δ) * K) ∧
      loweredPoint ((1 + δ) * K) δ s + I * ζ ∈ belowLine ε δ ((2 + δ) * K) := by
  have h1 := abs_le.1 ((abs_re_le_norm ζ).trans hζ)
  have h2 := abs_le.1 ((abs_im_le_norm ζ).trans hζ)
  have h3 : |s| ≤ |s - ζ.im| + K := by
    have := abs_sub_abs_le_abs_sub s (s - ζ.im)
    rw [sub_sub_cancel] at this
    linarith [abs_le.2 h2]
  have h4 := mul_le_mul_of_nonneg_left h3 hδ
  have h5 := mul_nonneg hδ (abs_nonneg s)
  have h6 := mul_nonneg hδ hK
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [im_loweredPoint]
    linarith
  · rw [im_loweredPoint, re_loweredPoint]
    linarith
  · rw [add_im, im_loweredPoint, I_mul_im]
    linarith [h1.1]
  · rw [add_im, im_loweredPoint, I_mul_im, add_re, re_loweredPoint, I_mul_re, ← sub_eq_add_neg]
    linarith [h1.2]

/-- The integrand decays like a Gaussian on the lowered line. -/
theorem exists_norm_lineKernel_loweredPoint_le (hb : 0 < b.re) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h : δ * |b.im| < b.re) (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) {K : ℝ}
    (hK : 0 ≤ K) : ∃ D : ℝ, ∀ ω ζ : ℂ, ‖ω‖ ≤ K → ‖ζ‖ ≤ K → ∀ s : ℝ,
      ‖lineKernel b ω ζ (loweredPoint ((1 + δ) * K) δ s)‖ ≤
        Real.exp D * Real.exp (-(π * δ) * s ^ 2) := by
  obtain ⟨C, hC⟩ := exists_norm_lineKernel_le hb hε hδ h h' ((2 + δ) * K) K
  set κ := (1 + δ) * K with hκ
  refine ⟨2 * π * (C + 2 * K * κ + (κ + 2 * K * (1 + δ)) ^ 2 / (2 * δ)), fun ω ζ hω hζ s => ?_⟩
  obtain ⟨h1, h2⟩ := loweredPoint_mem hε hδ.le hK hζ s
  refine (hC ω ζ _ hζ h1 h2).trans ?_
  rw [← Real.exp_add, re_loweredPoint, im_loweredPoint]
  refine Real.exp_le_exp.2 ?_
  have hκ0 : 0 ≤ κ := by positivity
  have h3 : |(-κ + δ * |s|)| ≤ κ + δ * |s| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_neg, abs_of_nonneg hκ0, abs_of_nonneg (by positivity)]
  have h4 : (‖ω‖ + ‖ζ‖) * (|s| + |(-κ + δ * |s|)|) ≤ 2 * K * (|s| + (κ + δ * |s|)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h5 : (κ + 2 * K * (1 + δ)) * |s| - δ / 2 * s ^ 2 ≤
      (κ + 2 * K * (1 + δ)) ^ 2 / (2 * δ) := by
    rw [le_div_iff₀ (by positivity), ← sq_abs s]
    linarith [sq_nonneg (δ * |s| - (κ + 2 * K * (1 + δ)))]
  have h6 : |s| * |s| = s ^ 2 := abs_mul_abs_self s ▸ (sq s).symm
  have h7 : C - |s| * (-κ + δ * |s|) + (‖ω‖ + ‖ζ‖) * (|s| + |(-κ + δ * |s|)|) ≤
      C + 2 * K * κ + (κ + 2 * K * (1 + δ)) ^ 2 / (2 * δ) - δ / 2 * s ^ 2 := by
    have h8 : |s| * (-κ + δ * |s|) = δ * s ^ 2 - κ * |s| := by rw [← h6]; ring
    rw [h8]
    linarith
  linarith [mul_le_mul_of_nonneg_left h7 Real.two_pi_pos.le]

/-- The factor of the measure on the lowered line. -/
theorem norm_one_add_sign_le (hδ : 0 ≤ δ) (s : ℝ) : ‖1 + δ * (s.sign : ℂ) * I‖ ≤ 1 + δ := by
  have h : |s.sign| ≤ 1 := by rcases Real.sign_apply_eq s with h | h | h <;> rw [h] <;> norm_num
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hδ]
  exact add_le_add_right (mul_le_of_le_one_right hδ h) 1

/-- The integral over the lowered line. -/
def loweredIntegral (b : ℂ) (κ δ : ℝ) (ω ζ : ℂ) : ℂ :=
  ∫ s : ℝ, lineKernel b ω ζ (loweredPoint κ δ s) * (1 + δ * s.sign * I)

/-- The integrand on the lowered line is measurable. -/
theorem aestronglyMeasurable_lineKernel (hb : 0 < b.re) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h : δ * |b.im| < b.re) (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) {K : ℝ}
    (hζ : ‖ζ‖ ≤ K) : AEStronglyMeasurable fun s : ℝ =>
      lineKernel b ω ζ (loweredPoint ((1 + δ) * K) δ s) * (1 + δ * s.sign * I) := by
  have hK := (norm_nonneg ζ).trans hζ
  have h1 : Continuous fun s : ℝ => lineKernel b ω ζ (loweredPoint ((1 + δ) * K) δ s) := by
    refine continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (g := lineKernel b ω ζ) ?_
      (by unfold loweredPoint; fun_prop)
    obtain ⟨h1, h2⟩ := loweredPoint_mem hε hδ.le hK hζ s
    exact (differentiableAt_lineKernel hb hδ.le h h' (differentiableAt_const ω)
      (differentiableAt_const ζ) differentiableAt_id h1.2 h2.2).continuousAt
  have h2 : Measurable fun s : ℝ => 1 + δ * (s.sign : ℂ) * I := measurable_const.add
    ((measurable_const.mul (measurable_ofReal.comp measurable_sign)).mul_const I)
  exact h1.aestronglyMeasurable.mul h2.aestronglyMeasurable

/-- **The integral over the lowered line is a holomorphic function of the frequencies.** -/
theorem differentiableAt_loweredIntegral (hb : 0 < b.re) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h : δ * |b.im| < b.re) (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) {K : ℝ} {z : ℂ}
    (hω : ‖z * ω‖ < K) (hζ : ‖z * ζ‖ < K) :
    DifferentiableAt ℂ (fun z => loweredIntegral b ((1 + δ) * K) δ (z * ω) (z * ζ)) z := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hω.le
  obtain ⟨D, hD⟩ := exists_norm_lineKernel_loweredPoint_le hb hε hδ h h' hK
  have hc (w : ℂ) : ContinuousAt (fun z => ‖z * w‖) z := by fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hc ω).eventually_lt continuousAt_const hω).and ((hc ζ).eventually_lt continuousAt_const hζ))
  refine AndersenKashaev.differentiableAt_integral_of_dominated hr (bound := fun s =>
    Real.exp D * Real.exp (-(π * δ) * s ^ 2) * (1 + δ)) (fun w hw =>
      aestronglyMeasurable_lineKernel hb hε hδ h h' (hball w hw).2.le)
    (((integrable_exp_neg_mul_sq (by positivity)).const_mul _).mul_const _) fun s w hw => ⟨?_, ?_⟩
  · obtain ⟨h1, h2⟩ := loweredPoint_mem hε hδ.le hK (hball w hw).2.le s
    exact (differentiableAt_lineKernel (f := fun z => z * ω) (g := fun z => z * ζ) hb hδ.le h h'
      (by fun_prop) (by fun_prop) (differentiableAt_const _) h1.2 h2.2).mul_const _
  · rw [norm_mul]
    exact mul_le_mul (hD _ _ (hball w hw).1.le (hball w hw).2.le s) (norm_one_add_sign_le hδ.le s)
      (norm_nonneg _) (by positivity)

/-- Between the lines the integrand decays exponentially, if the frequencies are small. -/
theorem exists_norm_between_le (hb : 0 < b.re) (hδ : 0 < δ) (h : δ * |b.im| < b.re)
    (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) {η K : ℝ} (hη : 0 < η)
    (hω : ‖ω‖ ≤ K) (hζ : ‖ζ‖ ≤ K) (h₁ : (‖ω‖ + ‖ζ‖) * (1 + δ) ≤ η / 2)
    (h₂ : η + ‖ζ‖ * (1 + δ) ≤ ε) : ∃ C : ℝ, ∀ (R θ : ℝ) (x : ℂ), 0 ≤ R → 0 ≤ θ → θ ≤ 1 →
      |x.re| = R → x.im = η - θ * (η + (1 + δ) * K) + θ * (δ * R) →
        ‖lineKernel b ω ζ x‖ ≤ C * Real.exp (-(π * η) * R) := by
  have hK := (norm_nonneg ω).trans hω
  have hε : 0 ≤ ε := by
    have : 0 ≤ ‖ζ‖ * (1 + δ) := by positivity
    linarith
  obtain ⟨C, hC⟩ := exists_norm_lineKernel_le hb hε hδ h h' ((2 + δ) * K) K
  set κ := (1 + δ) * K with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨Real.exp (2 * π * (C + (η + κ) ^ 2 / (4 * δ) + 2 * K * (η + κ))),
    fun R θ x hR h0 h1 hx hx' => ?_⟩
  have h3 : θ * (δ * R) ≤ δ * R := mul_le_of_le_one_left (by positivity) h1
  have h4 : 0 ≤ θ * (δ * R) := by positivity
  have h5 : θ * (η + κ) ≤ η + κ := mul_le_of_le_one_left (by positivity) h1
  have h6 : 0 ≤ θ * (η + κ) := by positivity
  have h7 := abs_le.1 (abs_re_le_norm ζ)
  have h8 : R ≤ |x.re - ζ.im| + ‖ζ‖ := by
    have := abs_sub_abs_le_abs_sub x.re (x.re - ζ.im)
    rw [sub_sub_cancel, hx] at this
    linarith [abs_im_le_norm ζ]
  have hκ2 : (2 + δ) * K = κ + K := by rw [hκ]; ring
  have hmem : x ∈ belowLine ε δ ((2 + δ) * K) := by
    rw [hκ2]
    have : 0 ≤ ‖ζ‖ * (1 + δ) := by positivity
    exact ⟨by linarith, by rw [hx]; linarith⟩
  have hmem' : x + I * ζ ∈ belowLine ε δ ((2 + δ) * K) := by
    rw [hκ2]
    have h9 := mul_le_mul_of_nonneg_left h8 hδ.le
    refine ⟨?_, ?_⟩
    · rw [add_im, I_mul_im]
      linarith [h7.1]
    · rw [add_im, I_mul_im, add_re, I_mul_re, ← sub_eq_add_neg]
      linarith [h7.2]
  refine (hC ω ζ x hζ hmem hmem').trans ?_
  rw [← Real.exp_add, hx]
  refine Real.exp_le_exp.2 ?_
  have h9 : |x.im| ≤ η + κ + δ * R := by
    rw [abs_le]
    constructor <;> linarith
  have h10 : (‖ω‖ + ‖ζ‖) * (R + |x.im|) ≤ η / 2 * R + 2 * K * (η + κ) := by
    have h11 : (‖ω‖ + ‖ζ‖) * (R + |x.im|) ≤ (‖ω‖ + ‖ζ‖) * (R + (η + κ + δ * R)) := by gcongr
    have h12 := mul_le_mul_of_nonneg_right h₁ hR
    have h13 : (‖ω‖ + ‖ζ‖) * (η + κ) ≤ 2 * K * (η + κ) := by gcongr; linarith
    linarith
  have h11 : R * x.im ≥ R * η - (η + κ) ^ 2 / (4 * δ) := by
    have h12 : R * (η + κ) - δ * R ^ 2 ≤ (η + κ) ^ 2 / (4 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (2 * δ * R - (η + κ))]
    have h13 : θ * (R * (η + κ) - δ * R ^ 2) ≤ (η + κ) ^ 2 / (4 * δ) := by
      rcases le_total 0 (R * (η + κ) - δ * R ^ 2) with h | h
      · exact (mul_le_of_le_one_left h h1).trans h12
      · exact (mul_nonpos_of_nonneg_of_nonpos h0 h).trans (by positivity)
    rw [hx']
    linarith
  have h12 : C - R * x.im + (‖ω‖ + ‖ζ‖) * (R + |x.im|) ≤
      C + (η + κ) ^ 2 / (4 * δ) + 2 * K * (η + κ) - η / 2 * R := by linarith
  linarith [mul_le_mul_of_nonneg_left h12 Real.two_pi_pos.le]

/-- **The line may be lowered and its ends turned up**, if the frequencies are small. -/
theorem integral_line_eq_loweredIntegral (hb : 0 < b.re) (hδ : 0 < δ) (h : δ * |b.im| < b.re)
    (h' : ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) {η K : ℝ} (hη : 0 < η)
    (hω : ‖ω‖ ≤ K) (hζ : ‖ζ‖ ≤ K) (h₁ : (‖ω‖ + ‖ζ‖) * (1 + δ) ≤ η / 2)
    (h₂ : η + ‖ζ‖ * (1 + δ) ≤ ε) :
    ∫ s : ℝ, lineKernel b ω ζ (s + η * I) = loweredIntegral b ((1 + δ) * K) δ ω ζ := by
  have hK := (norm_nonneg ω).trans hω
  have hε : 0 ≤ ε := by
    have : 0 ≤ ‖ζ‖ * (1 + δ) := by positivity
    linarith
  obtain ⟨C, hC⟩ := exists_norm_between_le hb hδ h h' hη hω hζ h₁ h₂
  set κ := (1 + δ) * K with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hd (x : ℂ) (hx : x.im ≤ η + δ * |x.re|) : DifferentiableAt ℂ (lineKernel b ω ζ) x := by
    have h3 : |x.re| ≤ |x.re - ζ.im| + ‖ζ‖ := by
      have := abs_sub_abs_le_abs_sub x.re (x.re - ζ.im)
      rw [sub_sub_cancel] at this
      linarith [abs_im_le_norm ζ]
    have h4 := mul_le_mul_of_nonneg_left h3 hδ.le
    have h5 : 0 ≤ ‖ζ‖ * (1 + δ) := by positivity
    refine differentiableAt_lineKernel hb hδ.le h h' (differentiableAt_const ω)
      (differentiableAt_const ζ) differentiableAt_id (by linarith) ?_
    rw [add_im, I_mul_im, add_re, I_mul_re, ← sub_eq_add_neg]
    linarith [(abs_le.1 (abs_re_le_norm ζ)).2]
  have hline : Integrable fun s : ℝ =>
      lineKernel b ω ζ (s + (η + (0 : ℝ) * |s|) * I) * (1 + (0 : ℝ) * s.sign * I) := by
    simp only [ofReal_zero, zero_mul, add_zero, mul_one]
    refine Integrable.mono' ((_root_.StateIntegral.integrable_exp_neg_mul_abs
      (mul_pos Real.pi_pos hη)).const_mul C) ?_ (.of_forall fun s => hC |s| 0 _ (abs_nonneg s)
        le_rfl zero_le_one (by simp) (by simp))
    exact (continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (g := lineKernel b ω ζ)
      (f := fun s : ℝ => (s : ℂ) + η * I) (hd _ (by simp; positivity)).continuousAt
        (by fun_prop)).aestronglyMeasurable
  have hbent : Integrable fun s : ℝ =>
      lineKernel b ω ζ (s + ((-κ : ℝ) + δ * |s|) * I) * (1 + δ * s.sign * I) := by
    obtain ⟨D, hD⟩ := exists_norm_lineKernel_loweredPoint_le hb hε hδ h h' hK
    refine Integrable.mono' (((integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hδ)).const_mul
      (Real.exp D)).mul_const (1 + δ)) (aestronglyMeasurable_lineKernel hb hε hδ h h' hζ)
        (.of_forall fun s => ?_)
    rw [norm_mul]
    exact mul_le_mul (hD _ _ hω hζ s) (norm_one_add_sign_le hδ.le s) (norm_nonneg _) (by positivity)
  have e₁ := integral_bent_line hline
  have e₂ := integral_bent_line hbent
  have e₃ := integral_two_rays_eq (f := lineKernel b ω ζ) (p := η * I) (q := (-κ : ℝ) * I)
    (u := -1 + (0 : ℝ) * I) (v := 1 + (0 : ℝ) * I) (u' := -1 + δ * I) (v' := 1 + δ * I)
    (s₁ := {x | x.im + δ * x.re ≤ η}) (s₂ := {x | x.im - δ * x.re ≤ η}) (C := C) (C' := C)
    (c := π * η) (c' := π * η) (convex_halfSpace_le ⟨fun x y => by simp; ring, fun a x => by
      simp; ring⟩ η) (fun x hx => ?_) (convex_halfSpace_le ⟨fun x y => by simp; ring, fun a x => by
        simp; ring⟩ η) (fun x hx => ?_) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [loweredIntegral]
    simp only [loweredPoint]
    rw [e₂, ← e₃, ← e₁]
    simp
  · have h3 : x.im + δ * x.re ≤ η := hx
    have h4 := mul_le_mul_of_nonneg_left (neg_abs_le x.re) hδ.le
    exact (hd x (by linarith)).differentiableWithinAt
  · have h3 : x.im - δ * x.re ≤ η := hx
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self x.re) hδ.le
    exact (hd x (by linarith)).differentiableWithinAt
  · intro R hR
    have : 0 ≤ δ * R := by positivity
    simp
    linarith
  · intro R hR
    simp
    linarith
  · intro R hR
    have : 0 ≤ δ * R := by positivity
    simp
    linarith
  · intro R hR
    simp
    linarith
  · intro R θ hR h0 h1
    exact hC R θ _ hR h0 h1 (by simp [abs_of_nonneg hR]) (by simp; ring)
  · intro R θ hR h0 h1
    exact hC R θ _ hR h0 h1 (by simp [abs_of_nonneg hR]) (by simp; ring)

/-- The integrand that remains after one integration, in terms of two quantum dilogarithms. -/
theorem mul_div_eq_lineKernel (hb : 0 < b.re) (ω ζ x : ℂ) :
    exp (2 * π * ω * x) * (faddeevPhiC b x / faddeevPhiC b (-x - I * ζ)) =
      exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12)) * lineKernel b ω ζ x := by
  rw [lineKernel, div_eq_mul_inv, FurtherTheorems.StateIntegral.inv_faddeevPhiC hb, exp_neg, exp_neg,
    neg_sub, sub_neg_eq_add, add_comm (I * ζ), ← neg_add', neg_sq]
  field_simp

/-- **The state integral of the figure-eight knot continues to all integer parameters.** -/
theorem exists_isContinued (hb : 0 < b.re) (l m : Bool → ℤ) :
    ∃ s, IsContinued (Matrix.of fun _ _ : Bool => 1) (fun t j => t * l j - 1 / 2)
      (fun t j => t * m j + 1 / 2) b s := by
  have hw := width_pos hb
  have hb₀ : b ≠ 0 := ne_zero_of_re_pos hb
  set u := l false * b - m false / b with hu
  set v := l true * b - m true / b with hv
  set η := 3 / 8 * width b with hη
  set ε := 7 / 16 * width b with hε
  obtain ⟨δ, ⟨h, h'⟩, hδ⟩ : ∃ δ : ℝ, (δ * |b.im| < b.re ∧
      ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) ∧ δ ∈ Ioi 0 := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝 0, δ * |b.im| < b.re ∧
        ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2 := by
      refine (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)).and
        (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
      rw [zero_mul, add_zero, hε]
      change _ < width b / 2
      linarith
    exact ((h1.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hδ0 : 0 < δ := hδ
  set K := 2 * (‖u - v‖ + ‖v‖) + 1 with hK
  set G : ℂ → ℂ := fun z => exp (-(π * I * (((b + b⁻¹) / 2 - z * v) ^ 2 + 1 / 4))) *
    (exp (-(π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12)) *
      loweredIntegral b ((1 + δ) * K) δ (z * (u - v)) (z * v)) with hG
  have hG' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AnalyticAt ℂ G t := by
    have h1 : (t : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht.1]
      linarith [ht.2]
    refine DifferentiableOn.analyticAt (s := Metric.ball 0 2) (fun z hz => ?_)
      (Metric.isOpen_ball.mem_nhds h1)
    have h2 := (mem_ball_zero_iff.1 hz).le
    have h3 : ‖z * (u - v)‖ < K := by
      rw [norm_mul, hK]
      linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (u - v)), norm_nonneg v]
    have h4 : ‖z * v‖ < K := by
      rw [norm_mul, hK]
      linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg v), norm_nonneg (u - v)]
    have h5 := differentiableAt_loweredIntegral hb (by positivity : 0 ≤ ε) hδ0 h h' h3 h4
    exact (DifferentiableAt.mul (by fun_prop) (h5.const_mul _)).differentiableWithinAt
  refine ⟨G (1 : ℝ), fun t => G t, fun t ht => AnalyticAt.fun_comp (g := G)
    (f := fun t : ℝ => (t : ℂ)) (hG' t ht).restrictScalars (ofRealCLM.analyticAt t), rfl, ?_⟩
  have h0 {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f 0) (hc : f 0 < c) : ∀ᶠ t in 𝓝 0, f t < c :=
    hf.eventually_lt continuousAt_const hc
  have hK0 : 0 < K := by positivity
  filter_upwards [h0 (f := fun t => (‖t * (u - v)‖ + ‖t * v‖) * (1 + δ)) (c := η / 2)
      (by fun_prop) (by simp; positivity),
    h0 (f := fun t => η + ‖t * v‖ * (1 + δ)) (c := ε) (by fun_prop) (by simp; linarith),
    h0 (f := fun t => ‖t * (u - v)‖) (c := K) (by fun_prop) (by simpa),
    h0 (f := fun t => ‖t * v‖) (c := K) (by fun_prop) (by simpa),
    h0 (f := fun t => |(t * u).re|) (c := width b / 8) (by fun_prop) (by simpa),
    h0 (f := fun t => |(t * v).re|) (c := width b / 8) (by fun_prop) (by simpa)]
    with t h1 h2 h3 h4 h5 h6
  have hp := integral_plane (u := t * u) (v := t * v) (ε := fun _ => η) hb fun _ =>
    ⟨by positivity, by linarith⟩
  have hi := hp.1.2 (by
    rw [abs_lt] at h5 h6
    constructor <;> constructor <;> linarith)
  have hA : (Matrix.of fun _ _ : Bool => (1 : ℝ)).map ofReal = Matrix.of fun _ _ => 1 := by
    ext; simp
  have e (s : Bool → ℝ) : contourIntegrand (Matrix.of fun _ _ : Bool => 1) 1
      (fun j => t * l j - 1 / 2) (fun j => t * m j + 1 / 2) b (fun _ => η) 0 s =
        planeKernel b (t * u) (t * v) (s false + η * I) (s true + η * I) := by
    rw [contourIntegrand_eq_planeKernel hb₀ (fun j => t * l j) (fun j => t * m j), hu, hv]
    congr 1 <;> ring
  have h7 := hasStateIntegral_of_integrable (A := Matrix.of fun _ _ : Bool => 1) (B := 1)
    (l := fun j => t * l j - 1 / 2) (m := fun j => t * m j + 1 / 2) (ε := fun _ => η) (δ := 0) hb
    (fun j => ⟨by positivity, le_rfl, by simpa, by
      change η + (0 : ℝ) * _ < width b / 2
      linarith⟩) (by
      rw [hA]
      exact hi.congr (.of_forall fun s => (e s).symm))
  rw [hA] at h7
  simp only [e] at h7
  rw [hp.2 hi] at h7
  convert h7 using 1
  simp only [hG, ← mul_sub (t : ℂ), mul_div_eq_lineKernel hb, integral_const_mul]
  rw [integral_line_eq_loweredIntegral hb hδ0 h h' (by positivity) h3.le h4.le h1.le h2.le]

end Supplements.FigureEight

namespace NeumannZagierDatum.FigureEight

/-- **The state integral of the figure-eight knot has a value for all integer parameters.** -/
theorem exists_hasStateIntegral {D : NeumannZagierDatum Bool}
    (hD : FurtherTheorems.StateIntegral.FigureEight.HasMatrices D) {b : ℂ} (hb : 0 < b.re)
    (l m : Bool → ℤ) : ∃ s, D.HasStateIntegral b l m s :=
  (Supplements.FigureEight.exists_isContinued hb l m).imp fun _ => (hasStateIntegral_iff hD).2

end NeumannZagierDatum.FigureEight

end
