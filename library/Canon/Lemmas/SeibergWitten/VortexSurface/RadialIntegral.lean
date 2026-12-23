/-
Integrals of functions of a distance.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Integrals of functions of a distance

Let `s` be a function such that the sets `s < r` have nearly the measure of discs of radius `r`. The
integrals of decaying functions of `ρ s` are nearly those over the plane, divided by `ρ ^ 2`.

## Main result

* `SeibergWitten.VortexSurface.abs_integral_comp_sub_le`
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → ℝ} {F : ℝ → ℝ}

/-- The integral of a function of `s` in terms of the measures of the sets `s < x`. -/
theorem integral_comp_eq_neg_integral [SFinite μ] (hs : Measurable s) (hs0 : ∀ p, 0 ≤ s p)
    (hμ : ∀ x, μ {p | s p < x} ≠ ⊤) (hF : ContDiff ℝ 1 F) (hF0 : Tendsto F atTop (𝓝 0))
    (hF1 : IntegrableOn (deriv F) (Ioi 0))
    (hi : IntegrableOn (fun x => deriv F x * μ.real {p | s p < x}) (Ioi 0)) :
    ∫ p, F (s p) ∂μ = -∫ x in Ioi 0, deriv F x * μ.real {p | s p < x} := by
  have hm : Measurable (deriv F) := (hF.continuous_deriv le_rfl).measurable
  have hS (x : ℝ) : MeasurableSet {p | s p < x} := measurableSet_lt hs measurable_const
  have h1 (p : X) : F (s p) = -∫ x in Ioi 0, {q : X × ℝ | s q.1 < q.2}.indicator
      (fun q => deriv F q.2) (p, x) := by
    have h2 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s p)
      (fun x _ => (hF.differentiable one_ne_zero x).hasDerivAt)
      (hF1.mono_set (Ioi_subset_Ioi (hs0 p))) hF0
    rw [← inter_eq_right.2 (Ioi_subset_Ioi (hs0 p)), ← setIntegral_indicator measurableSet_Ioi,
      zero_sub] at h2
    exact (neg_eq_iff_eq_neg.2 h2).symm
  have h3 : MeasurableSet {q : X × ℝ | s q.1 < q.2} :=
    measurableSet_lt (hs.comp measurable_fst) measurable_snd
  have h4 (x a : ℝ) : ∫ p, {p | s p < x}.indicator (fun _ => a) p ∂μ =
      a * μ.real {p | s p < x} := by
    rw [integral_indicator_const _ (hS x), smul_eq_mul, mul_comm]
  have h6 : Integrable ({q : X × ℝ | s q.1 < q.2}.indicator fun q => deriv F q.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' ((hm.comp measurable_snd).indicator h3).aestronglyMeasurable).2
      ⟨.of_forall fun x => ?_, ?_⟩
    · exact (integrableOn_const (hμ x) (C := deriv F x) enorm_ne_top).integrable_indicator (hS x)
    · refine hi.norm.congr (.of_forall fun x => ?_)
      simp only [norm_indicator_eq_indicator_norm]
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg, ← h4]
      rfl
  simp only [h1]
  rw [integral_neg, integral_integral_swap (f := fun p x => {q : X × ℝ | s q.1 < q.2}.indicator
    (fun q => deriv F q.2) (p, x)) h6]
  exact congrArg Neg.neg (integral_congr_ae (.of_forall fun x => h4 x (deriv F x)))

/-- **Integrals of functions of a distance** `s` with respect to a measure for which the sets
`s < r` have nearly the measure of discs. -/
theorem abs_integral_comp_sub_le [IsFiniteMeasure μ] (hs : Measurable s) (hs0 : ∀ p, 0 ≤ s p)
    (hF : ContDiff ℝ 1 F) (hF0 : Tendsto F atTop (𝓝 0)) {c C : ℝ} (hc : 0 < c)
    (hC : ∀ x, 0 ≤ x → |deriv F x| ≤ C * Real.exp (-(c * x))) {A K ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ r, 0 < r → |μ.real {p | s p < r} - Real.pi * r ^ 2 * A| ≤ K * r ^ 3 * A) :
    |ρ ^ 2 * ∫ p, F (ρ * s p) ∂μ - A * ∫ z : ℂ, F ‖z‖| ≤
      K * (∫ x in Ioi 0, |deriv F x| * x ^ 3) / ρ * A := by
  have hm : Measurable (deriv F) := (hF.continuous_deriv le_rfl).measurable
  have h1 (n : ℕ) : IntegrableOn (fun x => deriv F x * x ^ n) (Ioi 0) := by
    have h2 := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := n) (p := 1)
      (by linarith [n.cast_nonneg (α := ℝ)]) one_pos hc).const_mul C
    refine Integrable.mono' h2 (hm.mul (measurable_id.pow_const n)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_))
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.rpow_one, Real.rpow_natCast, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (pow_nonneg hx0 n)]
    exact (mul_le_mul_of_nonneg_right (hC x hx0) (pow_nonneg hx0 n)).trans_eq (by ring_nf)
  have h2 : IntegrableOn (deriv F) (Ioi 0) := by simpa using h1 0
  -- the plane
  have h3 : ∫ z : ℂ, F ‖z‖ = -∫ x in Ioi 0, deriv F x * (Real.pi * x ^ 2) := by
    have h4 (x : ℝ) (hx : 0 ≤ x) : volume.real {z : ℂ | ‖z‖ < x} = Real.pi * x ^ 2 := by
      have : {z : ℂ | ‖z‖ < x} = Metric.ball 0 x := by ext; simp
      rw [this, measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hx, mul_comm]
      simp
    have h5 : EqOn (fun x => deriv F x * volume.real {z : ℂ | ‖z‖ < x})
        (fun x => deriv F x * (Real.pi * x ^ 2)) (Ioi 0) := fun x hx => by
      simp only [h4 x (le_of_lt hx)]
    rw [integral_comp_eq_neg_integral measurable_norm (fun _ => norm_nonneg _) (fun x => ?_) hF hF0
      h2 ?_, setIntegral_congr_fun measurableSet_Ioi h5]
    · refine (integrableOn_congr_fun h5 measurableSet_Ioi).2 (((h1 2).const_mul Real.pi).congr
        (.of_forall fun x => ?_))
      simp only
      ring
    · exact ((Metric.isBounded_ball (x := (0 : ℂ)) (r := x)).subset
        fun z hz => by simpa using hz).measure_lt_top.ne
  -- the measure `μ`
  have h6 : IntegrableOn (fun x => deriv F x * μ.real {p | ρ * s p < x}) (Ioi 0) := by
    have h7 : Monotone fun x => μ.real {p | ρ * s p < x} := fun x y hxy =>
      measureReal_mono fun p hp => lt_of_lt_of_le hp hxy
    refine Integrable.mono' (h2.norm.mul_const (μ.real univ))
      (hm.mul h7.measurable).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (norm_nonneg _)
  have h7 (x : ℝ) : {p | ρ * s p < x} = {p | s p < x / ρ} := by
    ext p
    exact (lt_div_iff₀' hρ).symm
  have h8 : ρ ^ 2 * ∫ p, F (ρ * s p) ∂μ - A * ∫ z : ℂ, F ‖z‖ = -∫ x in Ioi 0,
      deriv F x * (ρ ^ 2 * (μ.real {p | s p < x / ρ} - Real.pi * (x / ρ) ^ 2 * A)) := by
    rw [h3, integral_comp_eq_neg_integral (s := fun p => ρ * s p) (hs.const_mul ρ)
      (fun p => mul_nonneg hρ.le (hs0 p)) (fun x => measure_ne_top _ _) hF hF0 h2 h6, mul_neg,
      mul_neg, ← integral_const_mul, ← integral_const_mul, sub_neg_eq_add, neg_add_eq_sub,
      ← neg_sub, ← integral_sub (h6.const_mul _) ((((h1 2).const_mul Real.pi).const_mul A).congr
        (.of_forall fun x => by simp only; ring))]
    refine congrArg Neg.neg (integral_congr_ae (.of_forall fun x => ?_))
    simp only [h7]
    field_simp
  rw [h8, abs_neg, mul_div_assoc, mul_right_comm, mul_div_assoc', ← integral_const_mul,
    ← integral_div, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((h1 3).norm.const_mul (K * A)).div_const ρ |>.congr ?_)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)
    simp only
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (le_of_lt hx) 3)]
  · have hx0 : 0 < x := hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hρ 2)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h (x / ρ) (div_pos hx0 hρ))
      (pow_pos hρ 2).le) (abs_nonneg _)).trans_eq ?_
    field_simp

end SeibergWitten.VortexSurface
