/-
Functions on a strip whose imaginary part is nearly harmonic, from an edge into the strip.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.FloerAnalysis.NearbyStrips.StripSize
import Canon.Lemmas.FloerAnalysis.REG.PlaneCalculus
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Functions on a strip near an edge

We consider bounded complex functions on a strip whose imaginary part is nearly harmonic and
determines the derivatives. Near an edge of a narrow strip their mean squares are controlled by the
imaginary part on a line near the edge and by the mean square farther inside. We use a weight that
decays slowly, so that the integrals are finite.

## Main results

* `SeibergWitten.HeegaardPlug.IsNearlyHarmonicAt`: the conditions.
* `SeibergWitten.HeegaardPlug.exists_forall_le_of_isNearlyHarmonicAt`: the estimate.
-/

open Complex Filter FloerAnalysis FloerAnalysis.NearbyStrips MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The square of the length of the derivative of the imaginary part. -/
def imSlope (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (dirDeriv (1, 0) u p).im ^ 2 + (dirDeriv (0, 1) u p).im ^ 2

theorem imSlope_nonneg (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : 0 ≤ imSlope u p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Up to multiples of the function `u`, its derivative is at most as large as the one of its
imaginary part, and the latter is harmonic up to small terms. -/
structure IsNearlyHarmonicAt (C : ℝ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Prop where
  norm_sq_le : ‖dirDeriv (0, 1) u p‖ ^ 2 ≤ C * (imSlope u p + ‖u p‖ ^ 2)
  neg_le_mul : -(imSlope u p / 2 + C * ‖u p‖ ^ 2) ≤ (u p).im * (planeLaplacian u p).im

/-- Integrals over lines are differentiated under the integral sign. -/
private theorem hasDerivAt_integral {O : Set ℝ} (hO : IsOpen O) {b h' : ℝ → ℝ} (hb : ContDiff ℝ 1 b)
    {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (univ ×ˢ O)) {t : ℝ} (ht : t ∈ O)
    (hd : ∀ s, HasDerivAt (fun t => h (s, t)) (h' s) t) (a c : ℝ) :
    HasDerivAt (fun t => ∫ s in a..c, b s * h (s, t)) (∫ s in a..c, b s * h' s) t := by
  have h1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => b q.2 * h (q.2, q.1)) (O ×ˢ univ) :=
    (hb.comp contDiff_snd).contDiffOn.mul
      (hh.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq => ⟨mem_univ _, hq.1⟩)
  refine (ParametricInterval.hasFDerivAt_integral hO h1 ht (a := a)
    (b := c)).hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => b q.2 * h (q.2, q.1)) (t, s) :=
      (h1.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨ht, mem_univ s⟩)).differentiableAt (by simp)
    exact (h2.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk
      (hasDerivAt_const t s)) rfl).unique ((hd s).const_mul (b s))
  · have h2 : ContinuousOn (fun y => (fderiv ℝ (fun q : ℝ × ℝ => b q.2 * h (q.2, q.1)) y).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) (O ×ˢ univ) :=
      (h1.continuousOn_fderiv_of_isOpen (hO.prod isOpen_univ) le_rfl).clm_comp continuousOn_const
    exact (h2.comp_continuous (Continuous.prodMk_right t)
      fun s => ⟨ht, mem_univ s⟩).intervalIntegrable _ _

section Slices

variable {O : Set ℝ} {u : ℝ × ℝ → ℂ} {B C L W : ℝ} {χ w : ℝ → ℝ}

/-- The mean squares of the two parts over the lines, with a weight that vanishes far away. -/
private theorem exists_isNearlyConvexAt (hO : IsOpen O) (hu : ContDiffOn ℝ ∞ u (univ ×ˢ O))
    (hC : 0 ≤ C) (hB : ∀ p ∈ univ ×ˢ O, ‖u p‖ ≤ B)
    (h : ∀ p ∈ univ ×ˢ O, IsNearlyHarmonicAt C u p) (hL : 0 ≤ L) (hχ : ContDiff ℝ 1 χ)
    (hχL : χ L = 0) (hχL' : χ (-L) = 0) (hw : Continuous w)
    (hχw : ∀ s ∈ Icc (-L) L, deriv χ s ^ 2 ≤ 2 * χ s ^ 2 + w s) (hw0 : ∀ s, 0 ≤ w s)
    (hW : ∫ s in -L..L, w s ≤ W) :
    ∃ m₁ m₂ x₁ k : ℝ → ℝ, ∀ t ∈ O, IsNearlyConvexAt (4 * C + 16) (8 * B ^ 2 * W)
      (fun t => ∫ s in -L..L, χ s ^ 2 * (u (s, t)).im ^ 2) m₁ m₂
      (fun t => ∫ s in -L..L, χ s ^ 2 * (u (s, t)).re ^ 2) x₁ k t := by
  have hΩ : IsOpen (univ ×ˢ O : Set (ℝ × ℝ)) := isOpen_univ.prod hO
  have hu1 {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ O)) (v : ℝ × ℝ) :
      ContDiffOn ℝ ∞ (dirDeriv v f) (univ ×ˢ O) :=
    (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hb : ContDiff ℝ 1 fun s => χ s ^ 2 := hχ.pow 2
  have hLL : -L ≤ L := by linarith
  -- derivatives along the lines
  have hd {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ O)) (s : ℝ) {t : ℝ} (ht : t ∈ O) :
      HasDerivAt (fun s => f (s, t)) (dirDeriv (1, 0) f (s, t)) s ∧
        HasDerivAt (fun t => f (s, t)) (dirDeriv (0, 1) f (s, t)) t := by
    have h3 : DifferentiableAt ℝ f (s, t) :=
      (hf.contDiffAt (hΩ.mem_nhds ⟨mem_univ s, ht⟩)).differentiableAt (by simp)
    exact ⟨h3.hasFDerivAt.comp_hasDerivAt_of_eq s ((hasDerivAt_id' s).prodMk
      (hasDerivAt_const s t)) rfl, h3.hasFDerivAt.comp_hasDerivAt_of_eq t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t)) rfl⟩
  have him {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
      HasDerivAt (fun t => (f t).im) f'.im t := imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hre {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
      HasDerivAt (fun t => (f t).re) f'.re t := reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hcim {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ O)) :
      ContDiffOn ℝ 1 (fun p => (f p).im) (univ ×ˢ O) :=
    (imCLM.contDiff.comp_contDiffOn hf).of_le (by simp)
  have hcre : ContDiffOn ℝ 1 (fun p => (u p).re) (univ ×ˢ O) :=
    (reCLM.contDiff.comp_contDiffOn hu).of_le (by simp)
  have hc {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ O)) {t : ℝ} (ht : t ∈ O) :
      (Continuous fun s => (f (s, t)).re) ∧ Continuous fun s => (f (s, t)).im := by
    have h1 : Continuous fun s => f (s, t) :=
      hf.continuousOn.comp_continuous (by fun_prop) fun s => ⟨mem_univ s, ht⟩
    exact ⟨continuous_re.comp h1, continuous_im.comp h1⟩
  have hn (p : ℝ × ℝ) : ‖u p‖ ^ 2 = (u p).im ^ 2 + (u p).re ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  refine ⟨fun t => ∫ s in -L..L, χ s ^ 2 * (2 * ((u (s, t)).im * (dirDeriv (0, 1) u (s, t)).im)),
    fun t => ∫ s in -L..L, χ s ^ 2 * (2 * ((dirDeriv (0, 1) u (s, t)).im ^ 2 +
      (u (s, t)).im * (dirDeriv (0, 1) (dirDeriv (0, 1) u) (s, t)).im)),
    fun t => ∫ s in -L..L, χ s ^ 2 * (2 * ((u (s, t)).re * (dirDeriv (0, 1) u (s, t)).re)),
    fun t => ∫ s in -L..L, χ s ^ 2 * (imSlope u (s, t) / 2), fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hc hu ht
  obtain ⟨h3, h4⟩ := hc (hu1 hu (0, 1)) ht
  have h5 := (hc (hu1 hu (1, 0)) ht).2
  have h6 : Continuous fun s => imSlope u (s, t) := (h5.pow 2).add (h4.pow 2)
  have hχc := hχ.continuous
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun τ => ?_⟩
  · refine hasDerivAt_integral hO hb (h := fun p => (u p).im ^ 2) ((hcim hu).pow 2) ht
      (fun s => ?_) _ _
    refine ((him (hd hu s ht).2).pow 2).congr_deriv ?_
    simp
    ring
  · refine hasDerivAt_integral hO hb (h := fun p => 2 * ((u p).im * (dirDeriv (0, 1) u p).im))
      (contDiffOn_const.mul ((hcim hu).mul (hcim (hu1 hu _)))) ht (fun s => ?_) _ _
    refine (((him (hd hu s ht).2).fun_mul (him (hd (hu1 hu (0, 1)) s ht).2)).const_mul
      2).congr_deriv ?_
    ring
  · refine hasDerivAt_integral hO hb (h := fun p => (u p).re ^ 2) (hcre.pow 2) ht (fun s => ?_) _ _
    refine ((hre (hd hu s ht).2).pow 2).congr_deriv ?_
    simp
    ring
  · exact intervalIntegral.integral_nonneg hLL fun s _ => by positivity
  · exact intervalIntegral.integral_nonneg hLL fun s _ => by positivity
  · exact intervalIntegral.integral_nonneg hLL fun s _ =>
      mul_nonneg (sq_nonneg _) (div_nonneg (imSlope_nonneg u _) two_pos.le)
  · -- the second derivative along the lines is integrated by parts
    have h7 := (hc (hu1 (hu1 hu (0, 1)) (0, 1)) ht).2
    have h8 := (hc (hu1 (hu1 hu (1, 0)) (1, 0)) ht).2
    have hχc' := hχ.continuous_deriv le_rfl
    have h9 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -L) (b := L)
      (u := fun s => χ s ^ 2) (u' := fun s => 2 * χ s * deriv χ s)
      (v := fun s => 2 * ((u (s, t)).im * (dirDeriv (1, 0) u (s, t)).im))
      (v' := fun s => 2 * ((dirDeriv (1, 0) u (s, t)).im ^ 2 +
        (u (s, t)).im * (dirDeriv (1, 0) (dirDeriv (1, 0) u) (s, t)).im))
      (fun s _ => ((hχ.differentiable (by simp) s).hasDerivAt.pow 2).congr_deriv (by simp))
      (fun s _ => (((him (hd hu s ht).1).fun_mul (him (hd (hu1 hu (1, 0)) s ht).1)).const_mul
        2).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hχL, hχL'] at h9
    have h10 := intervalIntegral.integral_mono_on (μ := volume) hLL
      (f := fun s => χ s ^ 2 * (imSlope u (s, t) / 2))
      (g := fun s => χ s ^ 2 * (2 * ((dirDeriv (0, 1) u (s, t)).im ^ 2 +
        (u (s, t)).im * (dirDeriv (0, 1) (dirDeriv (0, 1) u) (s, t)).im)) +
        (χ s ^ 2 * (2 * ((dirDeriv (1, 0) u (s, t)).im ^ 2 +
          (u (s, t)).im * (dirDeriv (1, 0) (dirDeriv (1, 0) u) (s, t)).im)) +
        2 * χ s * deriv χ s * (2 * ((u (s, t)).im * (dirDeriv (1, 0) u (s, t)).im))) +
        (4 * C + 16) * (χ s ^ 2 * (u (s, t)).im ^ 2 + χ s ^ 2 * (u (s, t)).re ^ 2) +
        8 * B ^ 2 * w s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    · rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add] at h10
      · have h11 : 8 * B ^ 2 * ∫ s in -L..L, w s ≤ 8 * B ^ 2 * W := by gcongr
        linarith
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    · have h11 := (h (s, t) ⟨mem_univ s, ht⟩).neg_le_mul
      have h12 : (u (s, t)).im ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_im_le_norm _).trans (hB (s, t) ⟨mem_univ s, ht⟩)) 2
      rw [hn, planeLaplacian, add_im] at h11
      have h13 := hχw s hs
      have h14 := hw0 s
      unfold imSlope at h11 ⊢
      clear h1 h2 h3 h4 h5 h6 h7 h8 h9
      generalize (dirDeriv (0, 1) (dirDeriv (0, 1) u) (s, t)).im = dtt at *
      generalize (dirDeriv (1, 0) (dirDeriv (1, 0) u) (s, t)).im = dss at *
      generalize (u (s, t)).re = U at *
      generalize (u (s, t)).im = V at *
      generalize (dirDeriv (0, 1) u (s, t)).im = dt at *
      generalize (dirDeriv (1, 0) u (s, t)).im = ds at *
      generalize deriv χ s = χ' at *
      generalize χ s = c at *
      generalize w s = w₀ at *
      have h15 : χ' ^ 2 * V ^ 2 ≤ (2 * c ^ 2 + w₀) * V ^ 2 := by gcongr
      have h16 : w₀ * V ^ 2 ≤ w₀ * B ^ 2 := by gcongr
      have h17 := sq_nonneg (c * ds + 4 * (χ' * V))
      have h18 := mul_le_mul_of_nonneg_left h11 (sq_nonneg c)
      have h19 : 0 ≤ c ^ 2 * dt ^ 2 := by positivity
      have h20 : 0 ≤ c ^ 2 * C * (V ^ 2 + U ^ 2) := by positivity
      have h21 : 0 ≤ c ^ 2 * U ^ 2 := by positivity
      have h22 : 0 ≤ c ^ 2 * V ^ 2 := by positivity
      linarith
  · have h7 := intervalIntegral.integral_mono_on (μ := volume) hLL
      (f := fun s => -(τ * (χ s ^ 2 * (2 * ((u (s, t)).re * (dirDeriv (0, 1) u (s, t)).re)))))
      (g := fun s => χ s ^ 2 * (u (s, t)).re ^ 2 / 2 + (4 * C + 16) * τ ^ 2 *
        (χ s ^ 2 * (imSlope u (s, t) / 2) +
          (χ s ^ 2 * (u (s, t)).im ^ 2 + χ s ^ 2 * (u (s, t)).re ^ 2)))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => ?_
    · rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add, intervalIntegral.integral_div,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
        intervalIntegral.integral_add] at h7
      · exact h7
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    · have h8 := (h (s, t) ⟨mem_univ s, ht⟩).norm_sq_le
      have h9 : (dirDeriv (0, 1) u (s, t)).re ^ 2 ≤ ‖dirDeriv (0, 1) u (s, t)‖ ^ 2 :=
        sq_le_sq.2 ((abs_re_le_norm _).trans (le_abs_self _))
      rw [hn] at h8
      have h10 := imSlope_nonneg u (s, t)
      clear h1 h2 h3 h4 h5 h6
      generalize imSlope u (s, t) = a at *
      generalize (u (s, t)).re = U at *
      generalize (u (s, t)).im = V at *
      generalize (dirDeriv (0, 1) u (s, t)).re = d at *
      have h11 := sq_nonneg (U + 2 * (τ * d))
      have h12 : 2 * τ ^ 2 * d ^ 2 ≤ 2 * τ ^ 2 * (C * (a + (V ^ 2 + U ^ 2))) := by
        gcongr
        exact h9.trans h8
      have h13 : 0 ≤ τ ^ 2 * C * (V ^ 2 + U ^ 2) := by positivity
      have h14 : 0 ≤ τ ^ 2 * (a / 2 + (V ^ 2 + U ^ 2)) := by positivity
      have h15 : -(τ * (2 * (U * d))) ≤
          U ^ 2 / 2 + (4 * C + 16) * τ ^ 2 * (a / 2 + (V ^ 2 + U ^ 2)) := by
        linarith
      have h16 := mul_le_mul_of_nonneg_left h15 (sq_nonneg (χ s))
      linarith

end Slices

/-- A weight that vanishes at the ends of an interval. -/
private def endWeight (γ L s : ℝ) : ℝ := (1 - (s / L) ^ 2) / Real.cosh (γ * s)

private theorem contDiff_endWeight (γ L : ℝ) : ContDiff ℝ 1 (endWeight γ L) :=
  (by fun_prop : ContDiff ℝ 1 fun s : ℝ => 1 - (s / L) ^ 2).div
    (Real.contDiff_cosh.comp (by fun_prop)) fun _ => (Real.cosh_pos _).ne'

private theorem div_sq_le_one {L s : ℝ} (hL : 0 < L) (hs : s ∈ Icc (-L) L) : (s / L) ^ 2 ≤ 1 := by
  rw [div_pow, div_le_one (by positivity)]
  exact sq_le_sq' hs.1 hs.2

private theorem deriv_endWeight_sq_le {γ L s : ℝ} (hγ : γ ∈ Ioc 0 1) (hL : 0 < L)
    (hs : s ∈ Icc (-L) L) : deriv (endWeight γ L) s ^ 2 ≤
      2 * endWeight γ L s ^ 2 + 8 / L ^ 2 * (Real.cosh (γ * s) ^ 2)⁻¹ := by
  have h0 := Real.cosh_pos (γ * s)
  have h1 : HasDerivAt (fun s : ℝ => 1 - (s / L) ^ 2) (-(2 * (s / L) / L)) s := by
    refine ((((hasDerivAt_id' s).div_const L).pow 2).const_sub 1).congr_deriv ?_
    simp
    ring
  have h2 : HasDerivAt (fun s : ℝ => Real.cosh (γ * s)) (Real.sinh (γ * s) * γ) s := by
    refine ((Real.hasDerivAt_cosh (γ * s)).comp s ((hasDerivAt_id' s).const_mul γ)).congr_deriv ?_
    ring
  have h3 : deriv (endWeight γ L) s = -(2 * (s / L) / L / Real.cosh (γ * s)) -
      endWeight γ L s * (γ * Real.sinh (γ * s) / Real.cosh (γ * s)) := by
    have h3 : HasDerivAt (endWeight γ L) _ s := h1.fun_div h2 h0.ne'
    rw [h3.deriv, endWeight]
    field_simp
  have h4 : (γ * Real.sinh (γ * s) / Real.cosh (γ * s)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity), mul_pow]
    have h4 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ.1.le hγ.2
    have h5 := mul_le_of_le_one_left (sq_nonneg (Real.sinh (γ * s))) h4
    linarith [Real.cosh_sq (γ * s)]
  have h5 : (2 * (s / L) / L / Real.cosh (γ * s)) ^ 2 ≤
      4 / L ^ 2 * (Real.cosh (γ * s) ^ 2)⁻¹ := by
    rw [div_pow, div_pow, mul_pow, div_eq_mul_inv _ (Real.cosh (γ * s) ^ 2)]
    gcongr
    linarith [div_sq_le_one hL hs]
  have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (endWeight γ L s))
  rw [← mul_pow, mul_one] at h6
  have h7 : 8 / L ^ 2 * (Real.cosh (γ * s) ^ 2)⁻¹ =
      2 * (4 / L ^ 2 * (Real.cosh (γ * s) ^ 2)⁻¹) := by ring
  rw [h3, h7]
  linarith [sq_nonneg (2 * (s / L) / L / Real.cosh (γ * s) -
    endWeight γ L s * (γ * Real.sinh (γ * s) / Real.cosh (γ * s)))]

/-- The weights are nearly one on smaller intervals. -/
private theorem le_integral_mul_le {Φ : ℝ → ℝ} (hΦ : Integrable Φ) (h0 : ∀ s, 0 ≤ Φ s) {T : ℝ}
    (hT : 1 ≤ T) : (1 - 1 / T ^ 2) ^ 2 * (∫ s in -T..T, Φ s) ≤
      ∫ s in -T ^ 2..T ^ 2, (1 - (s / T ^ 2) ^ 2) ^ 2 * Φ s ∧
    ∫ s in -T ^ 2..T ^ 2, (1 - (s / T ^ 2) ^ 2) ^ 2 * Φ s ≤ ∫ s, Φ s := by
  have hL : 0 < T ^ 2 := by positivity
  have hTL : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
  have h1 (a b : ℝ) : IntervalIntegrable (fun s => (1 - (s / T ^ 2) ^ 2) ^ 2 * Φ s) volume a b :=
    hΦ.intervalIntegrable.continuousOn_mul (by fun_prop)
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_mono_on (by linarith) (hΦ.intervalIntegrable.const_mul _)
      (h1 _ _) fun s hs => ?_).trans (intervalIntegral.integral_mono_interval (neg_le_neg hTL)
        (by linarith) hTL (.of_forall fun s => mul_nonneg (sq_nonneg _) (h0 s)) (h1 _ _))
    have h2 : (s / T ^ 2) ^ 2 ≤ 1 / T ^ 2 := by
      have h2 := div_sq_le_one (by linarith) hs
      rw [sq T, ← div_div, div_pow, ← sq T]
      gcongr
    have h3 : 1 / T ^ 2 ≤ 1 := (div_le_one hL).2 (one_le_pow₀ hT)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) (h0 s)
  · refine (intervalIntegral.integral_mono_on (by linarith) (h1 _ _) hΦ.intervalIntegrable
      fun s hs => ?_).trans ?_
    · have h2 := div_sq_le_one hL hs
      exact mul_le_of_le_one_left (h0 s)
        (pow_le_one₀ (by linarith) (by linarith [sq_nonneg (s / T ^ 2)]))
    · rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hΦ (.of_forall h0)

/-- Bounded functions are square integrable on strips, with the weight. -/
private theorem integrable_sq {u : ℝ × ℝ → ℂ} {B γ μ' R a b : ℝ} (hγ : 0 < γ)
    (hu : ContinuousOn u (univ ×ˢ Ioo μ' R)) (hB : ∀ p ∈ univ ×ˢ Ioo μ' R, ‖u p‖ ≤ B)
    (ha : μ' ≤ a) (hb : b ≤ R) : Integrable (fun p : ℝ × ℝ => (‖u p‖ / Real.cosh (γ * p.1)) ^ 2)
      ((volume : Measure ℝ).prod (volume.restrict (Ioc a b))) := by
  have h1 := (integrable_inv_cosh_sq hγ.ne').comp_fst (volume.restrict (Ioc a b))
  have h2 : (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ioo μ' R :=
    prod_mono_right (Ioo_subset_Ioo ha hb)
  have h3 : (volume : Measure ℝ).prod (volume.restrict (Ioc a b)) =
      (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioo a b) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ]
  have h4 : MeasurableSet (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioo
  rw [h3] at h1 ⊢
  refine (h1.const_mul (B ^ 2)).mono' (ContinuousOn.aestronglyMeasurable ?_ h4)
    ((ae_restrict_mem h4).mono fun p hp => ?_)
  · exact ((hu.mono h2).norm.div (by fun_prop) fun p _ => (Real.cosh_pos _).ne').pow 2
  · rw [norm_pow, norm_div, norm_norm, Real.norm_of_nonneg (Real.cosh_pos _).le, div_pow,
      div_eq_mul_inv]
    have := hB p (h2 hp)
    gcongr

/-- **Functions on a strip near an edge**: at the small distance `r` from the edge the imaginary
part is controlled by that near the edge and by a small part of the whole function. -/
theorem exists_forall_le_of_isNearlyHarmonicAt {C : ℝ} (hC : 0 ≤ C) : ∃ ε > 0, ∀ R ∈ Ioc 0 ε,
    ∃ K : ℝ, ∀ (μ' μ r γ : ℝ) (u : ℝ × ℝ → ℂ), 0 ≤ μ → μ' < μ → μ ≤ r → r ≤ R / 8 → γ ∈ Ioc 0 1 →
    ContDiffOn ℝ ∞ u (univ ×ˢ Ioo μ' R) → (∃ B, ∀ p ∈ univ ×ˢ Ioo μ' R, ‖u p‖ ≤ B) →
    (∀ p ∈ univ ×ˢ Ioo μ' R, IsNearlyHarmonicAt C u p) →
    let D (s t : ℝ) : ℝ := (‖u (s, t)‖ / Real.cosh (γ * s)) ^ 2
    let E (t : ℝ) : ℝ := ∫ s, ((u (s, t)).im / Real.cosh (γ * s)) ^ 2
    E r ≤ K * (r * (∫ s, ∫ t in r..R, D s t) + E μ) ∧
      ∫ s, ∫ t in μ..R, D s t ≤ K * ((∫ s, ∫ t in r..R, D s t) + E μ) := by
  refine ⟨1 / (8 * (4 * C + 16)), by positivity, fun R hR => ?_⟩
  have hR0 := hR.1
  have hR8 : 8 * ((4 * C + 16) * R) ≤ 1 := by
    have h1 := hR.2
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hR1 : R ≤ 1 := by linarith [mul_nonneg hC hR0.le]
  obtain ⟨K, hK, key⟩ := exists_forall_le_of_isNearlyConvexAt (by linarith) hR0 hR8
  refine ⟨K + 1, ?_⟩
  intro μ' μ r γ u hμ hμμ hμr hrR hγ hu ⟨B, hB⟩ H D E
  set N := ∫ s, ∫ t in r..R, D s t
  set I := ∫ s, (Real.cosh (γ * s) ^ 2)⁻¹
  have hγ0 := hγ.1
  have hμR : μ ≤ R / 8 := hμr.trans hrR
  have hD0 (s t : ℝ) : 0 ≤ D s t := sq_nonneg _
  have hΦ0 {a b : ℝ} (hab : a ≤ b) (s : ℝ) : 0 ≤ ∫ t in a..b, D s t :=
    intervalIntegral.integral_nonneg hab fun t _ => hD0 s t
  have hN : 0 ≤ N := integral_nonneg (hΦ0 (by linarith))
  have hE0 : 0 ≤ E μ := integral_nonneg fun s => sq_nonneg _
  -- the integrals are finite
  have hcu {t : ℝ} (ht : t ∈ Ioo μ' R) : Continuous fun s => u (s, t) :=
    hu.continuousOn.comp_continuous (by fun_prop) fun s => ⟨mem_univ s, ht⟩
  have hE {t : ℝ} (ht : t ∈ Ioo μ' R) :
      Integrable fun s => ((u (s, t)).im / Real.cosh (γ * s)) ^ 2 := by
    refine ((integrable_inv_cosh_sq hγ0.ne').const_mul (B ^ 2)).mono'
      (((continuous_im.comp (hcu ht)).div (by fun_prop)
        fun s => (Real.cosh_pos _).ne').pow 2).aestronglyMeasurable (.of_forall fun s => ?_)
    rw [norm_pow, norm_div, Real.norm_of_nonneg (Real.cosh_pos _).le, div_pow, div_eq_mul_inv,
      Real.norm_eq_abs]
    have := (abs_im_le_norm (u (s, t))).trans (hB (s, t) ⟨mem_univ s, ht⟩)
    gcongr
  have hD {a b : ℝ} (ha : μ ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
      Integrable fun s => ∫ t in a..b, D s t := by
    simp only [intervalIntegral.integral_of_le hab]
    exact (integrable_sq hγ0 hu.continuousOn hB (hμμ.le.trans ha) hb).integral_prod_left
  have hDi (s : ℝ) {a b : ℝ} (ha : μ ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
      IntervalIntegrable (fun t => D s t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    have h1 : Ioo a b ⊆ Ioo μ' R := Ioo_subset_Ioo (hμμ.le.trans ha) hb
    have h2 : ContinuousOn (fun t => u (s, t)) (Ioo a b) :=
      hu.continuousOn.comp (by fun_prop) fun t ht => ⟨mem_univ s, h1 ht⟩
    have h3 : ContinuousOn (fun t => D s t) (Ioo a b) := (h2.norm.div_const _).pow 2
    refine Integrable.mono' (g := fun _ => (B / Real.cosh (γ * s)) ^ 2) (integrable_const _)
      (h3.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
    rw [Real.norm_of_nonneg (hD0 s t)]
    have := hB (s, t) ⟨mem_univ s, h1 ht⟩
    have := Real.cosh_pos (γ * s)
    simp only [D]
    gcongr
  -- the estimate with weights that vanish far away
  have main (T : ℝ) (hT : 1 ≤ T) :
      (1 - 1 / T ^ 2) ^ 2 * (∫ s in -T..T, ((u (s, r)).im / Real.cosh (γ * s)) ^ 2) ≤
        E μ + r * (K * (N + E μ + 8 * B ^ 2 * (8 / (T ^ 2) ^ 2 * I))) ∧
      (1 - 1 / T ^ 2) ^ 2 * (∫ s in -T..T, ∫ t in μ..R / 8, D s t) ≤
        K * (N + E μ + 8 * B ^ 2 * (8 / (T ^ 2) ^ 2 * I)) := by
    set L : ℝ := T ^ 2
    have hL : 0 < L := by positivity
    have hLL : -L ≤ L := by linarith
    have hcosh : ∀ s : ℝ, Real.cosh (γ * s) ^ 2 ≠ 0 := fun s =>
      pow_ne_zero 2 (Real.cosh_pos (γ * s)).ne'
    obtain ⟨m₁, m₂, x₁, k, hmx⟩ := exists_isNearlyConvexAt isOpen_Ioo hu hC hB H
      (χ := endWeight γ L) (w := fun s => 8 / L ^ 2 * (Real.cosh (γ * s) ^ 2)⁻¹)
      (W := 8 / L ^ 2 * I) hL.le (contDiff_endWeight γ L) (by simp [endWeight, hL.ne'])
      (by simp [endWeight, hL.ne']) (by fun_prop (disch := assumption))
      (fun s hs => deriv_endWeight_sq_le hγ hL hs) (fun s => by positivity) (by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hLL]
        gcongr
        exact setIntegral_le_integral (integrable_inv_cosh_sq hγ0.ne')
          (.of_forall fun s => by positivity))
    have hμ₀ : μ ∈ Ioo μ' R := ⟨hμμ, by linarith⟩
    -- the numbers in the estimate
    have e1 (t : ℝ) : ∫ s in -L..L, endWeight γ L s ^ 2 * (u (s, t)).im ^ 2 =
        ∫ s in -L..L, (1 - (s / L) ^ 2) ^ 2 * ((u (s, t)).im / Real.cosh (γ * s)) ^ 2 := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [endWeight]
      ring
    have e2 {a b : ℝ} (ha : μ ≤ a) (hab : a ≤ b) (hb : b < R) :
        ∫ t in a..b, ((∫ s in -L..L, endWeight γ L s ^ 2 * (u (s, t)).im ^ 2) +
          ∫ s in -L..L, endWeight γ L s ^ 2 * (u (s, t)).re ^ 2) =
        ∫ s in -L..L, (1 - (s / L) ^ 2) ^ 2 * ∫ t in a..b, D s t := by
      simp only [← intervalIntegral.integral_const_mul]
      rw [intervalIntegral_intervalIntegral_swap]
      · refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hab] at ht
        have h1 := hcu ⟨hμμ.trans_le (ha.trans ht.1), ht.2.trans_lt hb⟩
        have h2 := (contDiff_endWeight γ L).continuous.pow 2
        rw [← intervalIntegral.integral_add]
        · refine intervalIntegral.integral_congr fun s _ => ?_
          simp only [endWeight, D, div_pow, Complex.sq_norm, normSq_apply]
          ring
        · exact (h2.mul ((continuous_im.comp h1).pow 2)).intervalIntegrable _ _
        · exact (h2.mul ((continuous_re.comp h1).pow 2)).intervalIntegrable _ _
      · rw [uIoc_of_le hLL, uIoc_of_le hab]
        refine IntegrableOn.mono_set (t := Icc (-L) L ×ˢ Icc a b) (ContinuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc) ?_) (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        refine ContinuousOn.mul (by fun_prop) (ContinuousOn.pow (ContinuousOn.div ?_ (by fun_prop)
          fun p _ => (Real.cosh_pos _).ne') 2)
        exact (hu.continuousOn.mono fun p hp => ⟨mem_univ p.1, hμμ.trans_le (ha.trans hp.2.1),
          hp.2.2.trans_lt hb⟩).norm
    obtain ⟨h1, h2⟩ := key μ N (8 * B ^ 2 * (8 / L ^ 2 * I)) _ m₁ m₂ _ x₁ k hμ hμR (by positivity)
      (fun t ht => hmx t ⟨hμμ.trans_le ht.1, by linarith [ht.2]⟩) (by
        rw [e2 hμR (by linarith) (by linarith)]
        refine (le_integral_mul_le (hD hμR (by linarith) (by linarith)) (hΦ0 (by linarith))
          hT).2.trans (integral_mono (hD hμR (by linarith) (by linarith))
            (hD hμr (by linarith) le_rfl) fun s => ?_)
        exact intervalIntegral.integral_mono_interval hrR (by linarith) (by linarith)
          (.of_forall fun t => hD0 s t) (hDi s hμr (by linarith) le_rfl))
    have h3 := h1 r ⟨hμr, hrR⟩
    rw [e1, e1] at h3
    rw [e2 le_rfl hμR (by linarith), e1] at h2
    have h4 := le_integral_mul_le (hE hμ₀) (fun s => sq_nonneg _) hT
    have h5 := le_integral_mul_le (hE ⟨hμμ.trans_le hμr, by linarith⟩) (fun s => sq_nonneg _) hT
    have h6 := le_integral_mul_le (hD le_rfl hμR (by linarith)) (hΦ0 hμR) hT
    have h7 : _ ≤ E μ := h4.2
    have h8 : 0 ≤ ∫ s in -L..L, (1 - (s / L) ^ 2) ^ 2 *
        ((u (s, μ)).im / Real.cosh (γ * s)) ^ 2 :=
      intervalIntegral.integral_nonneg hLL fun s _ => by positivity
    refine ⟨h5.1.trans (h3.trans (add_le_add h7 ?_)), h6.1.trans (h2.trans (by gcongr))⟩
    exact mul_le_mul (by linarith) (by gcongr) (by positivity) (hμ.trans hμr)
  -- the limit of large intervals
  have h1 : Tendsto (fun T : ℝ => (1 - 1 / T ^ 2) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℝ => 1 / T ^ 2) atTop (𝓝 0) :=
      (tendsto_pow_atTop two_ne_zero).const_div_atTop 1
    simpa using (h1.const_sub 1).pow 2
  have h2 : Tendsto (fun T : ℝ => 8 * B ^ 2 * (8 / (T ^ 2) ^ 2 * I)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T : ℝ => (T ^ 2) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_pow_atTop two_ne_zero)
    simpa using ((h2.const_div_atTop 8).mul_const I).const_mul (8 * B ^ 2)
  have h3 {Φ : ℝ → ℝ} (hΦ : Integrable Φ) : Tendsto
      (fun T => (1 - 1 / T ^ 2) ^ 2 * ∫ s in -T..T, Φ s) atTop (𝓝 (∫ s, Φ s)) := by
    simpa using h1.mul (intervalIntegral_tendsto_integral hΦ tendsto_neg_atTop_atBot tendsto_id)
  have h4 : E r ≤ E μ + r * (K * (N + E μ + 0)) :=
    le_of_tendsto_of_tendsto (h3 (hE ⟨hμμ.trans_le hμr, by linarith⟩))
      ((((h2.const_add (N + E μ)).const_mul K).const_mul r).const_add (E μ))
      ((eventually_ge_atTop 1).mono fun T hT => (main T hT).1)
  have h5 : ∫ s, ∫ t in μ..R / 8, D s t ≤ K * (N + E μ + 0) :=
    le_of_tendsto_of_tendsto (h3 (hD le_rfl hμR (by linarith)))
      ((h2.const_add (N + E μ)).const_mul K)
      ((eventually_ge_atTop 1).mono fun T hT => (main T hT).2)
  have h6 : ∫ s, ∫ t in μ..R, D s t ≤ (∫ s, ∫ t in μ..R / 8, D s t) + N := by
    rw [← integral_add (hD le_rfl hμR (by linarith)) (hD hμr (by linarith) le_rfl)]
    refine integral_mono (hD le_rfl (by linarith) le_rfl) ((hD le_rfl hμR (by linarith)).add
      (hD hμr (by linarith) le_rfl)) fun s => ?_
    have h7 := intervalIntegral.integral_add_adjacent_intervals (hDi s le_rfl hμR (by linarith))
      (hDi s hμR (by linarith) le_rfl)
    have h8 := intervalIntegral.integral_mono_interval (μ := volume) hrR (by linarith) le_rfl
      (.of_forall fun t => hD0 s t) (hDi s hμr (by linarith) le_rfl)
    simp only
    linarith
  rw [add_zero] at h4 h5
  have h7 : r * (K * (N + E μ)) ≤ K * (r * N + E μ) := by
    have h8 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hE0 (by linarith : r ≤ 1)) hK
    linarith
  have h8 : 0 ≤ r * N := mul_nonneg (hμ.trans hμr) hN
  constructor <;> linarith

end SeibergWitten.HeegaardPlug
