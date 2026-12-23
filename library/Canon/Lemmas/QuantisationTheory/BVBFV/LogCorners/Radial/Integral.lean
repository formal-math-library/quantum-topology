/-
Integrals along the hyperbolas of two scales with a given product.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Weighted
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The radial integral of two scales

Two scales with product `r` are `exp u` and `r exp (-u)`.  For a smooth function of a parameter and
two scales, supported in a square of the scales, the integral over `u` against a power of `u` is
the fibre integral of the product of the scales, with a power of a logarithm.  It grows at most as
a power of the logarithm of `r` and is differentiated under the integral sign.

## Main definitions

* `QuantisationTheory.BVBFV.VanishesOffSquare`: the support condition.
* `QuantisationTheory.BVBFV.radialIntegral`: the integral.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Real
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV


variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The function vanishes when one of the two scales exceeds `R` in absolute value. -/
def VanishesOffSquare (R : ℝ) (f : P × ℝ × ℝ → W) : Prop :=
  ∀ z a b, R < |a| ∨ R < |b| → f (z, a, b) = 0

/-- The integral over the pairs of scales `exp u`, `r exp (-u)` against `u ^ q`. -/
def radialIntegral (q : ℕ) (f : P × ℝ × ℝ → W) (y : P × ℝ) : W :=
  ∫ u : ℝ, u ^ q • f (y.1, exp u, y.2 * exp (-u))

variable {R : ℝ} {f : P × ℝ × ℝ → W}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ W] in
theorem VanishesOffSquare.mono {R' : ℝ} (hf : VanishesOffSquare R f) (h : R ≤ R') :
    VanishesOffSquare R' f :=
  fun z a b hab => hf z a b (hab.imp h.trans_lt h.trans_lt)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ W] in
/-- For positive `r` the integrand lives on a bounded interval of `u`. -/
theorem eq_zero_of_notMem_Icc (hR : 0 < R) (hf : VanishesOffSquare R f) {y : P × ℝ} (hy : 0 < y.2)
    {u : ℝ} (hu : u ∉ Icc (log (y.2 / R)) (log R)) : f (y.1, exp u, y.2 * exp (-u)) = 0 := by
  refine hf _ _ _ ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with hu | hu
  · refine Or.inr ?_
    rw [abs_of_pos (mul_pos hy (exp_pos _))]
    have h := exp_lt_exp.2 hu
    rw [exp_log (div_pos hy hR), lt_div_iff₀ hR] at h
    rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)]
    linarith
  · refine Or.inl ?_
    rw [abs_of_pos (exp_pos _)]
    calc R = exp (log R) := (exp_log hR).symm
      _ < exp u := exp_lt_exp.2 hu

omit [NormedSpace ℝ P] in
theorem continuous_radialIntegrand (q : ℕ) (hf : Continuous f) (y : P × ℝ) :
    Continuous fun u : ℝ => u ^ q • f (y.1, exp u, y.2 * exp (-u)) :=
  (continuous_pow q).smul (hf.comp (by fun_prop))

omit [NormedSpace ℝ P] in
/-- The integrand of a positive `r` is integrable. -/
theorem integrable_radialIntegrand (q : ℕ) (hR : 0 < R) (hf : Continuous f)
    (hsup : VanishesOffSquare R f) {y : P × ℝ} (hy : 0 < y.2) :
    Integrable fun u : ℝ => u ^ q • f (y.1, exp u, y.2 * exp (-u)) :=
  (continuous_radialIntegrand q hf y).integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun u hu => by
      rw [eq_zero_of_notMem_Icc hR hsup hy hu, smul_zero])

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The radial integral near a positive `r` as an integral over a fixed interval. -/
theorem radialIntegral_eq_integral_indicator (q : ℕ) (hR : 0 < R) (hsup : VanishesOffSquare R f)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {y : P × ℝ} (hy : r₀ ≤ y.2) :
    radialIntegral q f y = ∫ u : ℝ, (Icc (log (r₀ / R)) (log R)).indicator (fun u => u ^ q) u •
      f (y.1, exp u, y.2 * exp (-u)) := by
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ Icc (log (r₀ / R)) (log R)
  · simp [indicator_of_mem hu]
  · have : u ∉ Icc (log (y.2 / R)) (log R) := fun h => hu
      ⟨(log_le_log (div_pos hr₀ hR) (div_le_div_of_nonneg_right hy hR.le)).trans h.1, h.2⟩
    simp [indicator_of_notMem hu, eq_zero_of_notMem_Icc hR hsup (hr₀.trans_le hy) this]

variable [FiniteDimensional ℝ P]

omit [NormedSpace ℝ P] [NormedSpace ℝ W] [FiniteDimensional ℝ P] in
/-- A continuous function vanishing off a square is bounded for parameters in a compact set. -/
theorem exists_norm_le_of_vanishesOffSquare (hf : Continuous f) (hsup : VanishesOffSquare R f)
    {K : Set P} (hK : IsCompact K) : ∃ C, 0 ≤ C ∧ ∀ z ∈ K, ∀ a b, ‖f (z, a, b)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
    (s := K ×ˢ Icc (-R) R ×ˢ Icc (-R) R) hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z hz a b => ?_⟩
  by_cases hab : R < |a| ∨ R < |b|
  · simp [hsup z a b hab]
  · push Not at hab
    exact (hC (z, a, b) ⟨hz, abs_le.1 hab.1, abs_le.1 hab.2⟩).trans (le_max_left _ _)

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The radial integral grows at most as a power of the logarithm. -/
theorem exists_norm_radialIntegral_le (q : ℕ) (hf : Continuous f) (hsup : VanishesOffSquare R f)
    {K : Set P} (hK : IsCompact K) : ∃ C, 0 ≤ C ∧ ∀ z ∈ K, ∀ r, 0 < r →
      ‖radialIntegral q f (z, r)‖ ≤ C * (1 + |log r|) ^ (q + 1) := by
  set R' := max R 1
  have hR' : 0 < R' := one_pos.trans_le (le_max_right _ _)
  have hsup' := hsup.mono (le_max_left R 1)
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_vanishesOffSquare hf hsup hK
  set L := 1 + 2 * log R'
  have hL0 : 0 ≤ log R' := log_nonneg (le_max_right _ _)
  refine ⟨C * L ^ (q + 1), by positivity, fun z hz r hr => ?_⟩
  have hlog : log (r / R') = log r - log R' := log_div hr.ne' hR'.ne'
  have hB : ∀ u ∈ Icc (log (r / R')) (log R'), |u| ≤ L * (1 + |log r|) := fun u hu => by
    rw [abs_le]
    have h1 := neg_abs_le (log r)
    have h2 := abs_nonneg (log r)
    constructor <;> nlinarith [hu.1, hu.2]
  calc ‖radialIntegral q f (z, r)‖
      = ‖∫ u in Icc (log (r / R')) (log R'), u ^ q • f (z, exp u, r * exp (-u))‖ := by
        rw [radialIntegral, setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
          rw [eq_zero_of_notMem_Icc hR' hsup' (y := (z, r)) hr hu, smul_zero]]
    _ ≤ (L * (1 + |log r|)) ^ q * C * volume.real (Icc (log (r / R')) (log R')) := by
        refine norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Icc]) fun u hu => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hB u hu) q) (hC z hz _ _)
          (norm_nonneg _) (by positivity)
    _ ≤ (L * (1 + |log r|)) ^ q * C * (L * (1 + |log r|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal']
        refine max_le ?_ (by positivity)
        have h1 := neg_abs_le (log r)
        have h2 := abs_nonneg (log r)
        nlinarith
    _ = C * L ^ (q + 1) * (1 + |log r|) ^ (q + 1) := by rw [mul_pow]; ring

/-- The derivative of the integrand when `r` moves by `s`, times `r`: the second scale
`b = r exp (-u)` moves by `s b / r`, so this is `s b` times the derivative of `f` in `b`. -/
def radialDerivative (f : P × ℝ × ℝ → W) (s : ℝ) (x : P × ℝ × ℝ) : W :=
  s • x.2.2 • fderiv ℝ f x (0, 0, 1)

omit [FiniteDimensional ℝ P] in
theorem contDiff_radialDerivative (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    ContDiff ℝ ∞ (radialDerivative f s) :=
  contDiff_const.smul ((contDiff_snd.snd).smul
    ((hf.fderiv_right (by simp)).clm_apply contDiff_const))

omit [FiniteDimensional ℝ P] in
theorem vanishesOffSquare_fderiv_apply (hsup : VanishesOffSquare R f) (w : P × ℝ × ℝ) :
    VanishesOffSquare R fun x => fderiv ℝ f x w := by
  intro z a b hab
  have h0 : f =ᶠ[𝓝 (z, a, b)] fun _ => 0 := by
    rcases hab with h | h
    · filter_upwards [(isOpen_lt continuous_const
        (continuous_abs.comp continuous_snd.fst)).mem_nhds h] with x hx
      exact hsup x.1 x.2.1 x.2.2 (Or.inl hx)
    · filter_upwards [(isOpen_lt continuous_const
        (continuous_abs.comp continuous_snd.snd)).mem_nhds h] with x hx
      exact hsup x.1 x.2.1 x.2.2 (Or.inr hx)
  simp [h0.fderiv_eq]

omit [FiniteDimensional ℝ P] in
theorem vanishesOffSquare_radialDerivative (hsup : VanishesOffSquare R f) (s : ℝ) :
    VanishesOffSquare R (radialDerivative f s) := fun z a b hab => by
  simp [radialDerivative, vanishesOffSquare_fderiv_apply hsup (0, 0, 1) z a b hab]

/-- **Differentiation of the radial integral** at positive `r`. -/
theorem hasFDerivAt_radialIntegral (q : ℕ) (hR : 0 < R) (hf : ContDiff ℝ ∞ f)
    (hsup : VanishesOffSquare R f) {y₀ : P × ℝ} (hy₀ : 0 < y₀.2) :
    ∃ L : P × ℝ →L[ℝ] W, HasFDerivAt (radialIntegral q f) L y₀ ∧ ∀ v, L v =
      radialIntegral q (fun x => fderiv ℝ f x (v.1, 0, 0)) y₀ +
        y₀.2⁻¹ • radialIntegral q (radialDerivative f v.2) y₀ := by
  set r₀ := y₀.2 / 2
  have hr₀ : 0 < r₀ := half_pos hy₀
  set w : ℝ → ℝ := (Icc (log (r₀ / R)) (log R)).indicator fun u => u ^ q
  set K := Icc (log (r₀ / R)) (log R) with hKdef
  have hw : Integrable w := ((continuous_pow q).integrableOn_Icc).integrable_indicator
    measurableSet_Icc
  have hwK : ∀ u ∉ K, w u = 0 := fun u hu => indicator_of_notMem hu _
  let G : (P × ℝ) × ℝ → W := fun x => f (x.1.1, exp x.2, x.1.2 * exp (-x.2))
  have hG : ContDiff ℝ ∞ G := hf.comp (by fun_prop)
  have hd := hasFDerivAt_integral_weight_smul (μ := volume) hw isCompact_Icc hwK
    (hG.of_le (by simp)) y₀
  refine ⟨_, hd.congr_of_eventuallyEq ?_, fun v => ?_⟩
  · filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds
      (show r₀ < y₀.2 from half_lt_self hy₀)] with y hy
    exact radialIntegral_eq_integral_indicator q hR hsup hr₀ (le_of_lt hy)
  have hint : Integrable fun u => w u • (fderiv ℝ G (y₀, u)).comp
      (ContinuousLinearMap.inl ℝ (P × ℝ) ℝ) := integrable_weight_smul hw isCompact_Icc hwK
    (((hG.continuous_fderiv (by simp)).comp (Continuous.prodMk_right y₀)).clm_comp
      continuous_const)
  rw [ContinuousLinearMap.integral_apply hint]
  have hv : VanishesOffSquare R fun x => fderiv ℝ f x (v.1, 0, 0) :=
    vanishesOffSquare_fderiv_apply hsup _
  rw [radialIntegral_eq_integral_indicator q hR hv hr₀ (half_le_self hy₀.le),
    radialIntegral_eq_integral_indicator q hR (vanishesOffSquare_radialDerivative hsup v.2) hr₀
      (half_le_self hy₀.le), ← integral_smul, ← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, radialDerivative]
    have h1 : HasFDerivAt (fun x : (P × ℝ) × ℝ => (x.1.1, exp x.2, x.1.2 * exp (-x.2)))
        (fderiv ℝ (fun x : (P × ℝ) × ℝ => (x.1.1, exp x.2, x.1.2 * exp (-x.2))) (y₀, u))
        (y₀, u) := (DifferentiableAt.hasFDerivAt (by fun_prop))
    have h2 : (fderiv ℝ (fun x : (P × ℝ) × ℝ => (x.1.1, exp x.2, x.1.2 * exp (-x.2))) (y₀, u))
        (v, 0) = (v.1, (0 : ℝ), v.2 * exp (-u)) := by
      rw [DifferentiableAt.fderiv_prodMk (by fun_prop) (by fun_prop),
        DifferentiableAt.fderiv_prodMk (by fun_prop) (by fun_prop)]
      ext1
      · simp [fderiv.fst, DifferentiableAt.fst]
      · ext1
        · simp [fderiv_exp, fderiv_snd]
        · have h : HasFDerivAt (fun x : (P × ℝ) × ℝ => x.1.2 * exp (-x.2)) _ (y₀, u) :=
            (hasFDerivAt_fst.snd).mul (hasFDerivAt_snd.neg.exp)
          simp [h.fderiv, mul_comm]
    rw [show fderiv ℝ G (y₀, u) = _ from
        (((hf.differentiable (by simp) _).hasFDerivAt).comp (y₀, u) h1).fderiv,
      ContinuousLinearMap.comp_apply, h2,
      show (v.1, (0 : ℝ), v.2 * exp (-u)) = (v.1, 0, 0) + (v.2 * exp (-u)) • ((0 : P), (0 : ℝ),
        (1 : ℝ)) by simp, map_add, map_smul, smul_add]
    simp only [smul_smul]
    field_simp
    simp only [w]
    ring_nf
  · exact integrable_weight_smul hw isCompact_Icc hwK
      ((((hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
        contDiff_const).continuous).comp (by fun_prop))
  · exact (integrable_weight_smul hw isCompact_Icc hwK
      ((contDiff_radialDerivative hf v.2).continuous.comp (by fun_prop))).smul y₀.2⁻¹

end QuantisationTheory.BVBFV

end
