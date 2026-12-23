/-
The area between a circle of a surface and a point near it.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Edges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Bend
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The area function of a circle

A one-form on an annulus whose differential is an area form, without a period along the unit circle,
is the sum of an exact form and a multiple of the angle form that vanishes on the circle.

## Main results

* `SeibergWitten.HeegaardPlug.exists_area`: the statement in the plane.
* `SeibergWitten.HeegaardPlug.exists_annulus_area`: the statement on a surface.
-/

open Complex Filter HeegaardFloer Manifold Metric Module Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A smooth function of the angle is a smooth function on the plane without zero. -/
theorem hasFDerivAt_comp_arg {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hp : Function.Periodic G (2 * π))
    {ζ : ℂ} (hζ : ζ ≠ 0) : ContDiffAt ℝ ∞ (fun z => G (arg z)) ζ ∧
      ∀ v : ℂ, fderiv ℝ (fun z => G (arg z)) ζ v = deriv G (arg ζ) * (v / ζ).im := by
  have h1 : (fun z => G (arg z)) =ᶠ[𝓝 ζ] fun z => G ((log (z / ζ)).im + arg ζ) := by
    filter_upwards [isOpen_ne.mem_nhds hζ] with z hz
    rw [log_im]
    have h2 : (arg z : Real.Angle) = ((arg (z / ζ) + arg ζ : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, ← arg_mul_coe_angle (div_ne_zero hz hζ) hζ, div_mul_cancel₀ _ hζ]
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2
    rw [show arg z = arg (z / ζ) + arg ζ + n * (2 * π) by linarith]
    exact hp.int_mul n _
  have h3 : HasDerivAt (fun z => log (z / ζ)) (1 / ζ) ζ := by
    have h4 := ((hasDerivAt_id ζ).div_const ζ).clog (by simp [hζ])
    simpa [hζ] using h4
  have h5 : ContDiffAt ℝ ∞ (fun z => (log (z / ζ)).im + arg ζ) ζ := by
    have h6 : ContDiffAt ℂ ∞ (fun z => log (z / ζ)) ζ :=
      (contDiffAt_log (by simp [hζ])).comp ζ (contDiffAt_id.div_const ζ)
    exact (imCLM.contDiff.contDiffAt.comp ζ (h6.restrict_scalars ℝ)).add contDiffAt_const
  refine ⟨(hG.contDiffAt.comp ζ h5).congr_of_eventuallyEq h1, fun v => ?_⟩
  have h6 : HasFDerivAt (fun z => (log (z / ζ)).im + arg ζ) _ ζ :=
    (imCLM.hasFDerivAt.comp ζ (h3.hasFDerivAt.restrictScalars ℝ)).add_const (arg ζ)
  have h7 : HasDerivAt G (deriv G (arg ζ)) ((log (ζ / ζ)).im + arg ζ) := by
    rw [div_self hζ, log_one, zero_im, zero_add]
    exact (hG.differentiable (by simp) _).hasDerivAt
  have h8 : HasFDerivAt (fun z => G ((log (z / ζ)).im + arg ζ)) _ ζ := h7.comp_hasFDerivAt ζ h6
  rw [h1.fderiv_eq, h8.fderiv]
  simp [div_eq_mul_inv]

/-- The derivative of the logarithm of the norm. -/
theorem hasFDerivAt_log_norm {ζ : ℂ} (hζ : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ => Real.log ‖z‖) ζ ∧
      ∀ v : ℂ, fderiv ℝ (fun z : ℂ => Real.log ‖z‖) ζ v = (v / ζ).re := by
  refine ⟨(contDiffAt_id.norm ℝ hζ).log (norm_ne_zero_iff.2 hζ), fun v => ?_⟩
  have h1 : (fun z : ℂ => Real.log ‖z‖) =ᶠ[𝓝 ζ] fun z => (log (z / ζ)).re + Real.log ‖ζ‖ := by
    filter_upwards [isOpen_ne.mem_nhds hζ] with z hz
    rw [log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 hζ),
      sub_add_cancel]
  have h3 : HasDerivAt (fun z => log (z / ζ)) (1 / ζ) ζ := by
    have h4 := ((hasDerivAt_id ζ).div_const ζ).clog (by simp [hζ])
    simpa [hζ] using h4
  have h6 : HasFDerivAt (fun z => (log (z / ζ)).re + Real.log ‖ζ‖) _ ζ :=
    (reCLM.hasFDerivAt.comp ζ (h3.hasFDerivAt.restrictScalars ℝ)).add_const (Real.log ‖ζ‖)
  rw [h1.fderiv_eq, h6.fderiv]
  simp [div_eq_mul_inv]

/-- A function on the annulus has a primitive along the rays that vanishes on the circle. -/
theorem exists_radial_primitive {a : ℂ → ℝ} (ha : ContDiffOn ℝ ∞ a circleDomain) :
    ∃ f : ℂ → ℝ, ContDiffOn ℝ ∞ f circleDomain ∧ (∀ ζ ∈ circleDomain, fderiv ℝ f ζ ζ = a ζ) ∧
      ∀ ζ : ℂ, ‖ζ‖ = 1 → fderiv ℝ f ζ (I * ζ) = 0 := by
  have hmem : ∀ ζ ∈ circleDomain, ∀ u ∈ Icc (0 : ℝ) 1,
      Real.exp ((u - 1) * Real.log ‖ζ‖) • ζ ∈ circleDomain := fun ζ hζ u hu =>
    mem_circleDomain_smul hζ.1 (by
      rw [show (u - 1) * Real.log ‖ζ‖ + Real.log ‖ζ‖ = u * Real.log ‖ζ‖ by ring, abs_mul,
        abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt hζ.2)
  have hA : ∀ ζ ∈ circleDomain, ContDiffAt ℝ ∞ (fun z : ℂ => ∫ u in (0 : ℝ)..1,
      a (Real.exp ((u - 1) * Real.log ‖z‖) • z)) ζ := fun ζ hζ =>
    FurtherTheory.Faithful.contDiffAt_integral
      (f := fun p : ℂ × ℝ => a (Real.exp ((p.2 - 1) * Real.log ‖p.1‖) • p.1)) fun u hu =>
        (ha.contDiffAt (isOpen_circleDomain.mem_nhds (hmem ζ hζ u hu))).comp (ζ, u)
          (((contDiffAt_snd.sub contDiffAt_const).mul
            ((hasFDerivAt_log_norm hζ.1).1.comp (ζ, u) contDiffAt_fst)).exp.smul contDiffAt_fst)
  have hf : ∀ ζ ∈ circleDomain, ContDiffAt ℝ ∞ (fun z : ℂ => Real.log ‖z‖ *
      ∫ u in (0 : ℝ)..1, a (Real.exp ((u - 1) * Real.log ‖z‖) • z)) ζ := fun ζ hζ =>
    (hasFDerivAt_log_norm hζ.1).1.mul (hA ζ hζ)
  refine ⟨_, fun ζ hζ => (hf ζ hζ).contDiffWithinAt, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ => Real.exp x • ζ) ζ 0 := by
      simpa using (Real.hasDerivAt_exp 0).smul_const ζ
    have h2 := ((hf ζ hζ).differentiableAt (by simp)).hasFDerivAt
    have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 h1 (by simp)
    have h4 : ∀ y ∈ uIcc (-Real.log ‖ζ‖) 0, Real.exp y • ζ ∈ circleDomain := fun y hy =>
      mem_circleDomain_smul hζ.1 (by
        have h5 := abs_lt.1 hζ.2
        rw [abs_lt]
        rcases mem_uIcc.1 hy with h | h <;> constructor <;> linarith [h.1, h.2])
    have h5 : ∀ y ∈ uIcc (-Real.log ‖ζ‖) 0, ContinuousAt (fun y : ℝ => a (Real.exp y • ζ)) y :=
      fun y hy => (ha.continuousOn.continuousAt (isOpen_circleDomain.mem_nhds (h4 y hy))).comp
        (f := fun y : ℝ => Real.exp y • ζ) (by fun_prop)
    have h6 := intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable fun y hy => (h5 y hy).continuousWithinAt)
      (ContinuousOn.stronglyMeasurableAtFilter (s := (fun y : ℝ => Real.exp y • ζ) ⁻¹' circleDomain)
        (isOpen_circleDomain.preimage (by fun_prop))
        (ha.continuousOn.comp (by fun_prop) fun y hy => hy) 0 (h4 0 right_mem_uIcc))
      (h5 0 right_mem_uIcc)
    have h7 := h3.unique (h6.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_))
    · simpa using h7
    · simp only [Function.comp_apply]
      rw [log_norm_exp_smul hζ.1]
      have h8 := intervalIntegral.smul_integral_comp_mul_sub (a := 0) (b := 1)
        (fun y : ℝ => a (Real.exp y • ζ)) (x + Real.log ‖ζ‖) (Real.log ‖ζ‖)
      simp only [mul_zero, zero_sub, mul_one, add_sub_cancel_right, smul_eq_mul] at h8
      rw [← h8]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [smul_smul, ← Real.exp_add]
      ring_nf
  · have h1 : ζ ∈ circleDomain := ⟨by rintro rfl; simp at hζ, by simp [hζ]⟩
    have h2 := hasFDerivAt_log_norm h1.1
    rw [fderiv_fun_mul (h2.1.differentiableAt (by simp)) ((hA ζ h1).differentiableAt (by simp)),
      add_apply, smul_apply, smul_apply, h2.2, hζ, Real.log_one,
      mul_div_cancel_right₀ _ h1.1]
    simp

/-- **A one-form near a circle in polar form.** A one-form whose differential has one sign and whose
integral over the circle is zero is the area from the circle times the angular form, up to a
differential. -/
theorem exists_area {ν : ℂ → ℂ →L[ℝ] ℝ} (hν : ContDiffOn ℝ ∞ ν circleDomain)
    (hneg : ∀ ζ ∈ circleDomain, fderiv ℝ ν ζ ζ (I * ζ) - fderiv ℝ ν ζ (I * ζ) ζ < 0)
    (hper : ∫ θ in (0 : ℝ)..2 * π, ν (exp (θ * I)) (I * exp (θ * I)) = 0) :
    ∃ f k : ℂ → ℝ, ContDiffOn ℝ ∞ f circleDomain ∧ ContDiffOn ℝ ∞ k circleDomain ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → k ζ = 0) ∧ (∀ ζ ∈ circleDomain, 0 < fderiv ℝ k ζ ζ) ∧
      ∀ ζ ∈ circleDomain, ∀ v, ν ζ v + fderiv ℝ f ζ v = -(k ζ * (v / ζ).im) := by
  have hcirc : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ ∈ circleDomain := fun ζ hζ =>
    ⟨by rintro rfl; simp at hζ, by simp [hζ]⟩
  obtain ⟨f₁, hf₁, hr, ht⟩ := exists_radial_primitive (a := fun ζ => ν ζ ζ)
    (hν.clm_apply contDiffOn_id)
  set g : ℝ → ℝ := fun θ => ν (exp (θ * I)) (I * exp (θ * I)) with hg
  have hgs : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ fun θ : ℝ => exp (θ * I) :=
      (ofRealCLM.contDiff.mul contDiff_const).cexp
    exact contDiff_iff_contDiffAt.2 fun θ =>
      ((hν.contDiffAt (isOpen_circleDomain.mem_nhds (hcirc _ (norm_exp_ofReal_mul_I θ)))).comp θ
        h1.contDiffAt).clm_apply (contDiff_const.mul h1).contDiffAt
  have hgp : Function.Periodic g (2 * π) := fun θ => by
    have h1 : exp ((θ + 2 * π : ℝ) * I) = exp (θ * I) := by
      push_cast
      rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
    simp only [hg, h1]
  set G : ℝ → ℝ := fun θ => ∫ x in (0 : ℝ)..θ, g x with hG
  have hGd : ∀ θ, HasDerivAt G (g θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hgs.continuous.intervalIntegrable _ _)
      (hgs.continuous.stronglyMeasurableAtFilter _ _) hgs.continuous.continuousAt
  have hGs : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.2
    ⟨fun θ => (hGd θ).differentiableAt, by
      rwa [show deriv G = g from funext fun θ => (hGd θ).deriv]⟩
  have hGp : Function.Periodic G (2 * π) := fun θ => by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hgs.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 θ)
      (hgs.continuous.intervalIntegrable θ (θ + 2 * π))
    rw [hgp.intervalIntegral_add_eq θ 0, zero_add, hper, add_zero] at h1
    exact h1.symm
  set f : ℂ → ℝ := fun ζ => -f₁ ζ - G (arg ζ) with hf
  have hfs : ContDiffOn ℝ ∞ f circleDomain := fun ζ hζ =>
    ((hf₁ ζ hζ).neg).sub (hasFDerivAt_comp_arg hGs hGp hζ.1).1.contDiffWithinAt
  have hfd : ∀ ζ ∈ circleDomain, ∀ v, fderiv ℝ f ζ v =
      -fderiv ℝ f₁ ζ v - g (arg ζ) * (v / ζ).im := fun ζ hζ v => by
    have h1 := (hf₁.contDiffAt (isOpen_circleDomain.mem_nhds hζ)).differentiableAt (by simp)
    have h2 := hasFDerivAt_comp_arg hGs hGp hζ.1
    have h3 : HasFDerivAt f _ ζ :=
      h1.hasFDerivAt.neg.sub (h2.1.differentiableAt (by simp)).hasFDerivAt
    rw [h3.fderiv, sub_apply, neg_apply, h2.2, (hGd _).deriv]
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) circleDomain :=
    hfs.fderiv_of_isOpen isOpen_circleDomain (by simp)
  let l : ℂ → ℂ →L[ℝ] ℝ := fun ζ => ν ζ + fderiv ℝ f ζ
  have hl : ∀ ζ v, l ζ v = ν ζ v + fderiv ℝ f ζ v := fun _ _ => rfl
  have hls : ContDiffOn ℝ ∞ l circleDomain := hν.add hdf
  have hl0 : ∀ ζ ∈ circleDomain, l ζ ζ = 0 := fun ζ hζ => by
    rw [hl, hfd ζ hζ, hr ζ hζ, div_self hζ.1]
    simp
  refine ⟨f, fun ζ => -l ζ (I * ζ), hfs,
    (hls.clm_apply (contDiffOn_const.mul contDiffOn_id)).neg, fun ζ hζ => ?_, fun ζ hζ => ?_,
    fun ζ hζ v => ?_⟩
  · change -l ζ (I * ζ) = 0
    rw [hl, hfd ζ (hcirc ζ hζ), ht ζ hζ, mul_div_cancel_right₀ _ (hcirc ζ hζ).1]
    have h1 : exp (arg ζ * I) = ζ := by
      have := norm_mul_exp_arg_mul_I ζ
      rwa [hζ, ofReal_one, one_mul] at this
    simp [hg, h1]
  · have h1 := ((hls.contDiffAt (isOpen_circleDomain.mem_nhds hζ)).differentiableAt
      (by simp)).hasFDerivAt
    have h2 : fderiv ℝ l ζ (I * ζ) ζ + l ζ (I * ζ) = 0 := by
      have h3 := h1.clm_apply (hasFDerivAt_id ζ)
      have h4 := h3.unique ((hasFDerivAt_const (0 : ℝ) ζ).congr_of_eventuallyEq (by
        filter_upwards [isOpen_circleDomain.mem_nhds hζ] with z hz using hl0 z hz))
      have h5 := congrArg (fun L : ℂ →L[ℝ] ℝ => L (I * ζ)) h4
      simpa [add_comm] using h5
    have h3 : HasFDerivAt (fun ζ => -l ζ (I * ζ)) _ ζ :=
      (h1.clm_apply ((hasFDerivAt_id ζ).const_mul I)).neg
    rw [h3.fderiv]
    have h4 : fderiv ℝ l ζ = fderiv ℝ ν ζ + fderiv ℝ (fderiv ℝ f) ζ :=
      fderiv_fun_add ((hν.contDiffAt (isOpen_circleDomain.mem_nhds hζ)).differentiableAt (by simp))
        ((hdf.contDiffAt (isOpen_circleDomain.mem_nhds hζ)).differentiableAt (by simp))
    have h5 : fderiv ℝ (fderiv ℝ f) ζ ζ (I * ζ) = fderiv ℝ (fderiv ℝ f) ζ (I * ζ) ζ :=
      ((hfs.contDiffAt (isOpen_circleDomain.mem_nhds hζ)).isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 le_top)) ζ (I * ζ)
    have h6 := hneg ζ hζ
    rw [h4] at h2
    simp only [add_apply] at h2
    simp [h4]
    linarith
  · have h1 : v = (v / ζ).re • ζ + (v / ζ).im • (I * ζ) := by
      rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ hζ.1]
    have h2 : l ζ v = (v / ζ).im * l ζ (I * ζ) := by
      conv_lhs => rw [h1]
      rw [map_add, map_smul, map_smul, hl0 ζ hζ]
      simp
    rw [neg_mul, neg_neg, mul_comm, ← h2]
    rfl

/-- A lift of a smooth curve in the unit circle to the angles is smooth. -/
theorem hasDerivAt_lift {γ : ℝ → ℂ} {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (h : ∀ θ, γ θ = exp (Φ θ * I)) {θ : ℝ} {v : ℂ} (hv : HasDerivAt γ v θ) :
    HasDerivAt Φ (v / γ θ).im θ := by
  have hne : γ θ ≠ 0 := by
    rw [h]
    exact exp_ne_zero _
  have h1 : ∀ᶠ x in 𝓝 θ, Φ x = (log (γ x / γ θ)).im + Φ θ := by
    filter_upwards [(hΦ.tendsto θ).eventually (Ioo_mem_nhds (sub_lt_self _ Real.pi_pos)
      (lt_add_of_pos_right _ Real.pi_pos))] with x hx
    rw [h, h, ← exp_sub, ← sub_mul, ← ofReal_sub, log_exp]
    · simp
    · simp
      linarith [hx.1]
    · simp
      linarith [hx.2]
  have h2 : HasDerivAt (fun x => log (γ x / γ θ)) (v / γ θ) θ := by
    simpa [hne] using (hv.div_const (γ θ)).clog_real (by simp [hne])
  exact ((imCLM.hasFDerivAt.comp_hasDerivAt θ h2).add_const (Φ θ)).congr_of_eventuallyEq h1

/-- The integral of a one-form over the unit circle vanishes if it does in one parametrisation. -/
theorem integral_circle_eq_zero {ν : ℂ → ℂ →L[ℝ] ℝ} (hν : ContinuousOn ν (sphere 0 1))
    {K : C(Circle, Circle)} (hK : Function.Injective K) {v : ℝ → ℂ}
    (hv : ∀ θ : ℝ, HasDerivAt (fun θ => (K (Circle.exp θ) : ℂ)) (v θ) θ)
    (hc : Continuous fun θ : ℝ => ν (K (Circle.exp θ)) (v θ))
    (h0 : ∫ θ in (0 : ℝ)..2 * π, ν (K (Circle.exp θ)) (v θ) = 0) :
    ∫ θ in (0 : ℝ)..2 * π, ν (exp (θ * I)) (I * exp (θ * I)) = 0 := by
  obtain ⟨Φ, hΦ⟩ := Circle.exists_lift K
  have hΦ' : ∀ θ : ℝ, (K (Circle.exp θ) : ℂ) = exp (Φ θ * I) := fun θ => by
    rw [← hΦ, Circle.coe_exp]
  set g : ℝ → ℝ := fun θ => ν (exp (θ * I)) (I * exp (θ * I)) with hg
  have hgc : Continuous g := by
    have h1 : Continuous fun θ : ℝ => exp (θ * I) := by fun_prop
    exact (hν.comp_continuous h1 fun θ => by simp).clm_apply (continuous_const.mul h1)
  have hgp : Function.Periodic g (2 * π) := fun θ => by
    have h1 : exp ((θ + 2 * π : ℝ) * I) = exp (θ * I) := by
      push_cast
      rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
    simp only [hg, h1]
  have hG : ∀ θ : ℝ, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, g y) (g θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have h1 : ∀ θ : ℝ, HasDerivAt (fun θ => ∫ y in (0 : ℝ)..Φ θ, g y)
      (ν (K (Circle.exp θ)) (v θ)) θ := fun θ => by
    have h2 := hasDerivAt_lift Φ.continuous hΦ' (hv θ)
    refine ((hG (Φ θ)).comp θ h2).congr_deriv ?_
    have h3 : v θ = ((v θ / K (Circle.exp θ)).im : ℝ) • (I * exp (Φ θ * I)) := by
      refine (hv θ).unique ((((h2.ofReal_comp.mul_const I).cexp).congr_of_eventuallyEq
        (Eventually.of_forall hΦ')).congr_deriv ?_)
      rw [real_smul]
      ring
    conv_rhs => rw [h3, map_smul, hΦ']
    rw [smul_eq_mul, mul_comm, hg]
    simp only [hΦ']
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h1 θ)
    (hc.intervalIntegrable 0 (2 * π))
  have h3 := Circle.lift_add_two_pi Φ.continuous hΦ 0
  rw [zero_add] at h3
  rw [h0, h3, intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable _ _)
    (hgc.intervalIntegrable _ _)] at h2
  rcases Circle.degree_eq_one_or_neg_one_of_injective K hK with h | h
  · rw [h, Int.cast_one, one_mul, hgp.intervalIntegral_add_eq (Φ 0) 0, zero_add] at h2
    exact h2.symm
  · rw [h, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg,
      intervalIntegral.integral_symm] at h2
    have h4 := hgp.intervalIntegral_add_eq (Φ 0 - 2 * π) 0
    rw [sub_add_cancel, zero_add] at h4
    rw [← h4]
    linarith

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {α : OpenPartialHomeomorph ℂ S}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}

/-- A two-form of the plane under a linear map. -/
theorem apply_map_eq_det_mul (β : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (A : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    β ![A u, A v] = A.det * β ![u, v] := by
  have h1 := AlternatingMap.eq_smul_basis_det (e := Complex.basisOneI) β.toAlternatingMap
  have h2 : ∀ w : Fin 2 → ℂ, β w = β Complex.basisOneI * Complex.basisOneI.det w := fun w =>
    congrArg (fun f : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ => f w) h1
  have h3 : (![A u, A v] : Fin 2 → ℂ) = (A : ℂ →ₗ[ℝ] ℂ) ∘ ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [h2, h2 ![u, v], h3, Basis.det_comp]
  change _ * (A.det * _) = _
  ring

/-- **The area function of a circle**: near a circle without period a one-form of positive area is,
up to an exact one, a multiple of the angle form that vanishes on the circle. -/
theorem exists_annulus_area (hα : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α) (hαs : α.source = circleDomain)
    (hdet : ∀ ζ ∈ circleDomain,
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α ζ).det < 0) {c : Circle → S}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hinj : Function.Injective c)
    (himg : α '' sphere 0 1 = range c) (hμ : IsSmoothForm 𝓘(ℝ, ℂ) μ)
    (hpos : ∀ p ∈ α.target, ∀ v : ℂ, v ≠ 0 → 0 < extDeriv 𝓘(ℝ, ℂ) μ p ![v, I * v])
    (hper : FurtherProofs.TautFoliation.arcIntegral c μ 0 (2 * π) = 0) :
    ∃ f k : ℂ → ℝ, ContDiffOn ℝ ∞ f circleDomain ∧ ContDiffOn ℝ ∞ k circleDomain ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → k ζ = 0) ∧ (∀ ζ ∈ circleDomain, 0 < fderiv ℝ k ζ ζ) ∧
      ∀ ζ ∈ circleDomain, ∀ v : ℂ, μ (α ζ) (fun _ => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α ζ v) +
        fderiv ℝ f ζ v = -(k ζ * (v / ζ).im) := by
  have hat : ∀ ζ ∈ circleDomain, ∀ᶠ z in 𝓝 ζ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ α z := by
    intro ζ hζ
    filter_upwards [isOpen_circleDomain.mem_nhds hζ] with z hz
    exact hα.contMDiffOn.contMDiffAt (hαs ▸ isOpen_circleDomain.mem_nhds hz)
  set η : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := pullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α μ with hη
  have hηs : ContDiffOn ℝ ∞ η circleDomain := by
    intro ζ hζ
    have h1 := contDiffWithinAt_formInChart_pullback (hat ζ hζ) (hμ.contDiffWithinAt (α ζ))
    rw [formInChart_modelSpace] at h1
    simp only [chartAt_self_eq, mfld_simps] at h1
    exact h1.mono (subset_univ _)
  let e : (ℂ →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)
  let ν : ℂ → ℂ →L[ℝ] ℝ := fun ζ => e.symm (η ζ)
  have hν : ContDiffOn ℝ ∞ ν circleDomain := e.symm.contDiff.comp_contDiffOn hηs
  refine exists_area hν (fun ζ hζ => ?_) ?_
  · have h1 : DifferentiableAt ℝ ν ζ :=
      (hν.contDiffAt (isOpen_circleDomain.mem_nhds hζ)).differentiableAt (by simp)
    have h2 : ∀ v, (fun z => η z ![v]) = fun z => ν z v := fun v => funext fun z =>
      congrArg (η z) (funext fun i => by fin_cases i; rfl)
    have h3 : ∀ u v, fderiv ℝ (fun z => ν z v) ζ u = fderiv ℝ ν ζ u v := fun u v => by
      have h4 : HasFDerivAt (fun z => ν z v) _ ζ := h1.hasFDerivAt.clm_apply (hasFDerivAt_const v ζ)
      rw [h4.fderiv]
      simp
    have h4 := extDeriv_oneForm_apply ((hηs.contDiffAt (isOpen_circleDomain.mem_nhds
      hζ)).differentiableAt (by simp)) ζ (I * ζ)
    rw [h2, h2, h3, h3] at h4
    rw [← h4, hη, extDeriv_pullback_apply (hat ζ hζ)
      ((hμ.contDiffWithinAt (α ζ)).differentiableWithinAt (by simp)), pullback_apply]
    have h5 := apply_map_eq_det_mul (extDeriv 𝓘(ℝ, ℂ) μ (α ζ))
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α ζ) ζ (I * ζ)
    have h6 : (fun i => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α ζ ((![ζ, I * ζ] : Fin 2 → ℂ) i)) =
        ![(show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α ζ) ζ,
          (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α ζ) (I * ζ)] := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg (extDeriv 𝓘(ℝ, ℂ) μ (α ζ)) h6).trans_lt (h5.trans_lt
      (mul_neg_of_neg_of_pos (hdet ζ hζ) (hpos _ (α.map_source (hαs ▸ hζ)) ζ hζ.1)))
  · have hm : ∀ z, α.symm (c z) ∈ sphere (0 : ℂ) 1 ∧ c z ∈ α.target := fun z => by
      obtain ⟨w, hw, h1⟩ := himg.symm.subset (mem_range_self z)
      have h2 : w ∈ α.source := by
        rw [hαs]
        have h3 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
        exact ⟨by rintro rfl; simp at h3, by simp [h3]⟩
      rw [← h1, α.left_inv h2]
      exact ⟨hw, α.map_source h2⟩
    let K : C(Circle, Circle) := ⟨fun z => ⟨α.symm (c z), (hm z).1⟩, Continuous.subtype_mk
      (α.continuousOn_symm.comp_continuous hc.continuous fun z => (hm z).2) _⟩
    have hK : Function.Injective K := fun z z' h => hinj
      (α.symm.injOn (hm z).2 (hm z').2 (congrArg (fun w : Circle => (w : ℂ)) h))
    have hce : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) :=
      hc.comp contMDiff_circleExp
    have hKd : ∀ θ : ℝ, DifferentiableAt ℝ (fun θ => (K (Circle.exp θ) : ℂ)) θ := fun θ =>
      ((hα.contMDiffOn_symm.contMDiffAt (α.open_target.mem_nhds (hm _).2)).comp θ
        (hce θ)).contDiffAt.differentiableAt (by simp)
    have hv : ∀ θ : ℝ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α (K (Circle.exp θ))
        (deriv (fun θ => (K (Circle.exp θ) : ℂ)) θ) = velocity c (Circle.exp θ) := fun θ => by
      have h1 := FloerAnalysis.Stab.mfderiv_apply_velocity (hce.of_le (by simp)) (K := α.symm)
        ((hα.contMDiffOn_symm.contMDiffAt (α.open_target.mem_nhds (hm _).2)).mdifferentiableAt
          (by simp)) (hKd θ).hasDerivAt
      have h2 := OpenPartialHomeomorph.MDifferentiable.comp_symm_deriv
        ⟨hα.contMDiffOn.mdifferentiableOn (by simp), hα.contMDiffOn_symm.mdifferentiableOn
          (by simp)⟩ (hm (Circle.exp θ)).2
      exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α (α.symm (c (Circle.exp θ)))) h1.symm).trans
        (congrArg (fun L : ℂ →L[ℝ] ℂ => L (velocity c (Circle.exp θ))) h2)
    have hval : ∀ θ : ℝ, ν (K (Circle.exp θ)) (deriv (fun θ => (K (Circle.exp θ) : ℂ)) θ) =
        μ (c (Circle.exp θ)) fun _ => velocity c (Circle.exp θ) := fun θ =>
      congrArg₂ (fun (p : S) (v : ℂ) => μ p fun _ => v) (α.right_inv (hm _).2) (hv θ)
    refine integral_circle_eq_zero (hν.continuousOn.mono fun ζ hζ => ?_) hK
      (fun θ => (hKd θ).hasDerivAt) ?_ ?_
    · have h3 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
      exact ⟨by rintro rfl; simp at h3, by simp [h3]⟩
    · simp only [hval]
      exact FurtherProofs.TautFoliation.continuous_velocity (hce.of_le (by simp)) hμ
    · simp only [hval]
      exact hper

end Surface

end SeibergWitten.HeegaardPlug
