/-
State integrals at a strict angle structure as functions of their parameters.
-/
import Canon.Lemmas.Supplements.KnotResurgence.Continuation
import Canon.Lemmas.FurtherTheorems.StateIntegral.ShapeComparison

/-!
# State integrals at a strict angle structure

The state integral of a triangulation over the lines at the angles of a strict angle structure
converges for small parameters.  If it converges for some other parameters, then it is an analytic
function on the segment between these and zero.

## Main results

* `Supplements.StateIntegral.analyticAt_integral_mul_exp`: integrals of functions that decay
  exponentially are analytic in the coefficient of a linear form.
* `Supplements.StateIntegral.isContinued_iff`: the analytic continuation of the state integral is
  the state integral itself.
-/

noncomputable section

open Complex MeasureTheory Set

open AndersenKashaev (width width_pos)

open FurtherTheorems.StateIntegral

open scoped Real Topology

namespace Supplements.StateIntegral

variable {ι : Type*} [Fintype ι]

/-- An exponentially decaying function of several variables is integrable. -/
theorem integrable_exp_neg_mul_sum {c : ℝ} (hc : 0 < c) :
    Integrable fun u : ι → ℝ => Real.exp (-(c * ∑ j, |u j|)) := by
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
  exact Integrable.fintype_prod (f := fun _ : ι => fun t : ℝ => Real.exp (-c * |t|)) fun _ =>
    _root_.StateIntegral.integrable_exp_neg_mul_abs hc

/-- **Integrals of functions that decay exponentially** are analytic in the coefficient `z` of a
function of linear growth, on the segment between two coefficients for which they decay. -/
theorem analyticAt_integral_mul_exp {f g : (ι → ℝ) → ℂ} (hf : AEStronglyMeasurable f)
    (hg : AEStronglyMeasurable g) {c K M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (h₀ : ∀ u, ‖f u‖ ≤ K * Real.exp (-(c * ∑ j, |u j|)))
    (h₁ : ∀ u, ‖f u * exp (g u)‖ ≤ K * Real.exp (-(c * ∑ j, |u j|)))
    (h : ∀ u, ‖g u‖ ≤ M * (1 + ∑ j, |u j|)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ᶠ z : ℂ in 𝓝 t, Integrable fun u => f u * exp (z * g u)) ∧
      AnalyticAt ℂ (fun z => ∫ u, f u * exp (z * g u)) t := by
  set r := c / (2 * (M + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hrM : r * M ≤ c / 2 := by
    rw [hr, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have key (u : ι → ℝ) (z : ℂ) (hz : z ∈ Metric.ball (t : ℂ) r) : ‖f u * exp (z * g u)‖ ≤
      K * Real.exp (c / 2) * Real.exp (-(c / 2 * ∑ j, |u j|)) := by
    set N := ∑ j, |u j|
    have hN : 0 ≤ N := Finset.sum_nonneg fun j _ => abs_nonneg _
    have h2 : (z * g u).re ≤ t * (g u).re + c / 2 * (1 + N) := by
      have h3 : (z * g u).re = t * (g u).re + ((z - t) * g u).re := by
        rw [sub_mul, sub_re, re_ofReal_mul]
        ring
      have h4 : ‖(z - t) * g u‖ ≤ r * (M * (1 + N)) := by
        rw [norm_mul]
        exact mul_le_mul (mem_ball_iff_norm.1 hz).le (h u) (norm_nonneg _) hr0.le
      have h5 := mul_le_mul_of_nonneg_right hrM (by linarith : 0 ≤ 1 + N)
      linarith [re_le_norm ((z - t) * g u)]
    have h3 : Real.exp (t * (g u).re) ≤ 1 - t + t * Real.exp (g u).re := by
      simpa using convexOn_exp.2 (mem_univ 0) (mem_univ (g u).re) (sub_nonneg.2 ht.2) ht.1 (by ring)
    have h4 : ‖f u‖ * Real.exp (t * (g u).re) ≤ K * Real.exp (-(c * N)) := by
      have h5 := h₁ u
      rw [norm_mul, norm_exp] at h5
      have h6 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (f u))
      have h7 := mul_le_mul_of_nonneg_left (h₀ u) (sub_nonneg.2 ht.2)
      have h8 := mul_le_mul_of_nonneg_left h5 ht.1
      linarith
    rw [norm_mul, norm_exp]
    calc ‖f u‖ * Real.exp (z * g u).re
        ≤ ‖f u‖ * (Real.exp (t * (g u).re) * Real.exp (c / 2 * (1 + N))) := by
          rw [← Real.exp_add]
          gcongr
      _ ≤ K * Real.exp (-(c * N)) * Real.exp (c / 2 * (1 + N)) := by
          rw [← mul_assoc]
          gcongr
      _ = _ := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          ring_nf
  have hm (z : ℂ) : AEStronglyMeasurable fun u => f u * exp (z * g u) :=
    hf.mul (continuous_exp.comp_aestronglyMeasurable (hg.const_mul z))
  have hi := (integrable_exp_neg_mul_sum (ι := ι) (half_pos hc)).const_mul (K * Real.exp (c / 2))
  refine ⟨Filter.eventually_of_mem (Metric.ball_mem_nhds _ hr0) fun z hz =>
    hi.mono' (hm z) (.of_forall fun u => key u z hz), ?_⟩
  refine DifferentiableOn.analyticAt (s := Metric.ball (t : ℂ) r) (fun z hz => ?_)
    (Metric.ball_mem_nhds _ hr0)
  obtain ⟨ρ, hρ, hz⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball z hz
  exact (AndersenKashaev.differentiableAt_integral_of_dominated hρ (fun w _ => hm w) hi
    fun u w hw => ⟨by fun_prop, key u w (hz hw)⟩).differentiableWithinAt

variable [DecidableEq ι] {D : NeumannZagierDatum ι} {b s : ℂ} {l m : ι → ℤ}
  {p : (ι → ℝ) × (ι → ℝ)}

omit [Fintype ι] [DecidableEq ι] in
/-- The parameters zero satisfy the inequalities at all strict angle structures. -/
theorem margin_zero_pos (hb : 0 < b.re) {j : ι}
    (h : 0 < p.1 j ∧ 0 < p.2 j ∧ p.1 j + p.2 j < π) : 0 < margin b 0 0 p j := by
  have hw := width_pos hb
  have h1 : decayRate b (0 : ι → ℤ) 0 p.2 j = width b * p.2 j / (2 * π) := by
    simp [decayRate, FigureEight.frequency]
  rw [margin, h1, ← sub_div, ← mul_sub]
  have h2 : 0 < π - p.1 j - p.2 j := by linarith
  exact lt_min h.1 (lt_min (by have := h.2.1; positivity) (by positivity))

/-- The heights of the lines at the angles `θ`. -/
def heights (b : ℂ) (θ : ι → ℝ) (j : ι) : ℝ := width b * (π - θ j) / (2 * π)

/-- The integrands of the two forms of the state integral over the lines at the angles `θ`. -/
theorem contourIntegrand_eq_integrand (hb : 0 < b.re) (hB : D.B.det ≠ 0) (θ u : ι → ℝ) :
    contourIntegrand D.quadraticMatrix 1 (fun j => l j + shift D j / 2)
        (fun j => m j - shift D j / 2) b (heights b θ) 0 u =
      (shapeFactor D b l m)⁻¹ * integrand D b l m (shapes b θ
        (-(2 * π) • u + fun j => -((b + b⁻¹).im * (π - θ j)))) := by
  have hw := (width_pos hb).ne'
  have h1 := sub_eq_shapes hb (heights b θ) u
  have h2 (j : ι) : 2 * π * heights b θ j / width b = π - θ j := by
    rw [heights]
    field_simp
  simp only [h2, sub_sub_cancel] at h1
  rw [← h1, integrand_eq (ne_zero_of_re_pos hb) hB, inv_mul_cancel_left₀ shapeFactor_ne_zero]
  simp [contourIntegrand]

/-- The integrand decays exponentially over the lines at the angles `θ`, if these satisfy the strict
inequalities for the parameters. -/
theorem exists_norm_contourIntegrand_le (hb : 0 < b.re) (hB : D.B.det ≠ 0) (hp : IsGlued D p)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ j, δ ≤ margin b l m p j) : ∃ K : ℝ, ∀ u,
      ‖contourIntegrand D.quadraticMatrix 1 (fun j => l j + shift D j / 2)
        (fun j => m j - shift D j / 2) b (heights b p.1) 0 u‖ ≤
          K * Real.exp (-(δ * ∑ j, |u j|)) := by
  obtain ⟨C, hC⟩ := exists_norm_integrand_le (D := D) (l := l) (m := m) hb hB hδ
  set v : ι → ℝ := fun j => -((b + b⁻¹).im * (π - p.1 j)) with hv
  refine ⟨‖(shapeFactor D b l m)⁻¹‖ * ‖gaussianFactor D b l m (shapes b p.1 0)‖ *
    Real.exp (∑ j, (C + δ * |v j|)), fun u => ?_⟩
  rw [contourIntegrand_eq_integrand hb hB, norm_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC p hp h _).trans ?_) (norm_nonneg _)
  rw [← Real.exp_sum, ← Real.exp_add, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  gcongr with j
  have h1 : |u j| ≤ |-(2 * π) * u j + v j| + |v j| := by
    have h2 := abs_sub_abs_le_abs_sub (-(2 * π) * u j) (-v j)
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_neg, abs_of_pos Real.two_pi_pos] at h2
    nlinarith [abs_nonneg (u j), Real.two_le_pi]
  have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
  change C - δ * |-(2 * π) * u j + v j| ≤ _
  linarith

/-- **One contour suffices**: if the integral over the lines at the angles `θ` converges absolutely,
then it is the value of the state integral. -/
theorem hasStateIntegral_heights (hb : 0 < b.re) {θ : ι → ℝ} (hθ : ∀ j, θ j ∈ Ioo 0 π)
    {l m : ι → ℂ} (hi : Integrable (contourIntegrand D.quadraticMatrix 1 l m b (heights b θ) 0)) :
    HasStateIntegral D.quadraticMatrix 1 l m b
      (∫ u, contourIntegrand D.quadraticMatrix 1 l m b (heights b θ) 0 u) := by
  choose q hq using ConjectureProofs.Resurgence.exists_rat_quadraticMatrix D
  have hQ : D.quadraticMatrix = (Matrix.of fun i j => (q i j : ℝ)).map ofReal := by
    ext i j
    simp [hq]
  have hw := width_pos hb
  rw [hQ] at hi ⊢
  refine hasStateIntegral_of_integrable hb (fun j => ?_) hi
  have h1 : 0 < π - θ j := sub_pos.2 (hθ j).2
  have h2 : heights b θ j < width b / 2 := by
    rw [heights, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [(hθ j).1]
  exact ⟨by rw [heights]; positivity, le_rfl, by simpa, by simpa [width] using h2⟩

/-- The integrand for a multiple of the parameters. -/
theorem contourIntegrand_mul (l m : ι → ℤ) (z : ℂ) (ε u : ι → ℝ) :
    contourIntegrand D.quadraticMatrix 1 (fun j => z * l j + shift D j / 2)
        (fun j => z * m j - shift D j / 2) b ε 0 u =
      contourIntegrand D.quadraticMatrix 1 (fun j => (0 : ι → ℤ) j + shift D j / 2)
        (fun j => (0 : ι → ℤ) j - shift D j / 2) b ε 0 u *
          exp (z * (2 * π * ∑ j, (l j * b - m j / b) * (u j + ε j * I))) := by
  rw [contourIntegrand, contourIntegrand, mul_assoc (Finset.prod _ _), ← exp_add]
  congr 2
  rw [add_assoc, mul_left_comm z, ← mul_add]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.zero_apply, Int.cast_zero, ofReal_zero]
  ring

/-- **The state integral at a strict angle structure** that satisfies the inequalities for the
parameters `l` and `m`: the analytic continuation from the parameters zero is the integral
itself. -/
theorem isContinued_iff (hb : 0 < b.re) (hB : D.B.det ≠ 0) (hp : IsGlued D p)
    (h₀ : ∀ j, 0 < margin b 0 0 p j) (h₁ : ∀ j, 0 < margin b l m p j) :
    IsContinued D.quadraticMatrix (fun t j => t * l j + shift D j / 2)
        (fun t j => t * m j - shift D j / 2) b s ↔
      HasStateIntegral D.quadraticMatrix 1 (fun j => l j + shift D j / 2)
        (fun j => m j - shift D j / 2) b s := by
  obtain ⟨δ, hδ', hδ⟩ : ∃ δ : ℝ, (∀ j, δ < margin b 0 0 p j ∧ δ < margin b l m p j) ∧ δ ∈ Ioi 0 :=
    ((Filter.eventually_all.2 fun j => ((eventually_lt_nhds (h₀ j)).and
      (eventually_lt_nhds (h₁ j))).filter_mono nhdsWithin_le_nhds).and
        eventually_mem_nhdsWithin).exists
  obtain ⟨K₀, hK₀⟩ := exists_norm_contourIntegrand_le hb hB hp hδ fun j => (hδ' j).1.le
  obtain ⟨K₁, hK₁⟩ := exists_norm_contourIntegrand_le hb hB hp hδ fun j => (hδ' j).2.le
  set ε := heights b p.1 with hε
  set f := contourIntegrand D.quadraticMatrix 1 (fun j => (0 : ι → ℤ) j + shift D j / 2)
    (fun j => (0 : ι → ℤ) j - shift D j / 2) b ε 0 with hf
  set g : (ι → ℝ) → ℂ := fun u => 2 * π * ∑ j, (l j * b - m j / b) * (u j + ε j * I) with hg
  have hθ (j : ι) := mem_Ioo_of_margin_pos hb (h₀ j)
  have hfm : AEStronglyMeasurable f := by
    rw [hf, funext (contourIntegrand_eq_integrand hb hB p.1)]
    exact (((continuous_integrand hb hθ).comp (by fun_prop)).const_mul _).aestronglyMeasurable
  have hgM (u : ι → ℝ) :
      ‖g u‖ ≤ 2 * π * (∑ j, ‖l j * b - m j / b‖ * (1 + |ε j|)) * (1 + ∑ j, |u j|) := by
    rw [hg, norm_mul, mul_assoc, Finset.sum_mul, norm_mul, norm_ofNat, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
      Real.two_pi_pos.le
    have h1 : |u j| ≤ ∑ j, |u j| := Finset.single_le_sum (fun j _ => abs_nonneg (u j)) hj
    have h2 : ‖u j + ε j * I‖ ≤ |u j| + |ε j| := by simpa using norm_add_le (u j : ℂ) (ε j * I)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [abs_nonneg (ε j), abs_nonneg (u j)]
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := analyticAt_integral_mul_exp (K := max K₀ K₁) hfm
    (by fun_prop : AEStronglyMeasurable g) hδ (by positivity) (fun u => (hK₀ u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) (fun u => by
        rw [← one_mul (g u), ← contourIntegrand_mul]
        simp only [one_mul]
        exact (hK₁ u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    hgM ht
  set F : ℝ → ℂ := fun t => ∫ u, f u * exp (t * g u)
  have hF₁ : AnalyticOnNhd ℝ F (Icc 0 1) := fun t ht =>
    AnalyticAt.fun_comp (g := fun z : ℂ => ∫ u, f u * exp (z * g u)) (f := fun t : ℝ => (t : ℂ))
      (hF t ht).2.restrictScalars (ofRealCLM.analyticAt t)
  have hF₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᶠ t : ℝ in 𝓝 t, HasStateIntegral D.quadraticMatrix 1
      (fun j => t * l j + shift D j / 2) (fun j => t * m j - shift D j / 2) b (F t) := by
    filter_upwards [continuous_ofReal.continuousAt.eventually (hF t ht).1] with t ht
    have h1 := funext (contourIntegrand_mul (D := D) (b := b) l m t ε)
    change Integrable (fun u => f u * exp (t * g u)) at ht
    change HasStateIntegral _ _ _ _ _ (∫ u, f u * exp (t * g u))
    rw [← h1] at ht ⊢
    exact hasStateIntegral_heights hb hθ ht
  have h1 := (hF₂ 1 (right_mem_Icc.2 zero_le_one)).self_of_nhds
  simp only [ofReal_one, one_mul] at h1
  constructor
  · intro h
    rwa [h.eq hF₁ (hF₂ 0 (left_mem_Icc.2 zero_le_one))]
  · intro h
    exact ⟨F, hF₁, eq_of_hasStateIntegral h1 h, hF₂ 0 (left_mem_Icc.2 zero_le_one)⟩

end Supplements.StateIntegral

end
