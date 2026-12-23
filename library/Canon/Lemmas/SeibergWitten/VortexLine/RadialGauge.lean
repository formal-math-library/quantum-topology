/-
The radial gauge in the discs of a tube.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.SeibergWitten.VortexLine.TubeSolution
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The radial gauge in a tube

A connection on the discs of a tube becomes radial after subtracting the derivative of its integral
along the rays. In this gauge the connection is given by its curvature.

## Main definition

* `SeibergWitten.VortexLine.rayIntegral`: the integral along the rays.

## Main results

* `SeibergWitten.VortexLine.sub_fderiv_rayIntegral`: the connection in the plane.
* `SeibergWitten.VortexLine.IsTubeSolution.abs_sub_fderiv_rayIntegral_le`: the connection along the
  line, for solutions of the Seiberg-Witten equations.
-/

open Complex Set StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ K ρ d t : ℝ} {ν : ℝ → ℝ} {μ : ℝ → ℂ} {s : ℝ → ℂ → ℝ} {q α b : ℝ → ℂ → ℂ} {z : ℂ}

/-- The integral of a family of connections in the plane along the segments from the origin. -/
def rayIntegral (q : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) : ℝ :=
  ∫ r in (0 : ℝ)..1, (conj (q t (r * z)) * z).re

theorem norm_mul_lt {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ < d) : ‖(r : ℂ) * z‖ < d := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) hr.2).trans_lt hz

/-- The partial derivatives of a function of the time and the plane. -/
theorem fderiv_apply_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → ℂ → V}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℂ => f p.1 p.2) (t, z)) (v : ℂ) :
    fderiv ℝ (fun p : ℝ × ℂ => f p.1 p.2) (t, z) (0, v) = fderiv ℝ (f t) z v ∧
      fderiv ℝ (fun p : ℝ × ℂ => f p.1 p.2) (t, z) (1, v) =
        deriv (fun t' => f t' z) t + fderiv ℝ (f t) z v := by
  have h1 : fderiv ℝ (fun p : ℝ × ℂ => f p.1 p.2) (t, z) (0, v) = fderiv ℝ (f t) z v :=
    (congrArg (· v) (hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)).fderiv).symm
  have h2 : fderiv ℝ (fun p : ℝ × ℂ => f p.1 p.2) (t, z) (1, 0) = deriv (fun t' => f t' z) t :=
    (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))).deriv.symm
  refine ⟨h1, ?_⟩
  rw [← h1, ← h2, ← map_add]
  simp

/-- The derivative of a smooth function is continuous along rays. -/
private theorem continuousOn_fderiv_ray {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℂ → V} (hf : ContDiffOn ℝ ∞ f {p | ‖p.2‖ < d}) (hz : ‖z‖ < d) :
    ContinuousOn (fun r : ℝ => fderiv ℝ f (t, (r : ℂ) * z)) (Icc 0 1) :=
  (hf.continuousOn_fderiv_of_isOpen (isOpen_lt (by fun_prop) continuous_const) (by simp)).comp
    (by fun_prop) fun _ hr => norm_mul_lt hr hz

/-- The derivative along rays. -/
private theorem hasDerivAt_ray {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℂ → V} (hf : ContDiffOn ℝ ∞ f {p | ‖p.2‖ < d}) (hz : ‖z‖ < d) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => f (t, (r : ℂ) * z)) (fderiv ℝ f (t, (r : ℂ) * z) (0, z)) r := by
  have h1 : HasDerivAt (fun r : ℝ => (t, (r : ℂ) * z)) (0, z) r :=
    (hasDerivAt_const r t).prodMk (by simpa using (hasDerivAt_id r).ofReal_comp.mul_const z)
  exact ((hf.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
    (norm_mul_lt hr hz))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r h1

variable (hq : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => q p.1 p.2) {p | ‖p.2‖ < d})
include hq

private theorem contDiffOn_integrand :
    ContDiffOn ℝ ∞ (fun y : (ℝ × ℂ) × ℝ => (conj (q y.1.1 (y.2 * y.1.2)) * y.1.2).re)
      {y | ‖(y.2 : ℂ) * y.1.2‖ < d} := by
  have h1 : ContDiff ℝ ∞ fun y : (ℝ × ℂ) × ℝ => (y.1.1, (y.2 : ℂ) * y.1.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((ofRealCLM.contDiff.comp contDiff_snd).mul (contDiff_snd.comp contDiff_fst))
  have h2 : ContDiffOn ℝ ∞ (fun y : (ℝ × ℂ) × ℝ => q y.1.1 (y.2 * y.1.2))
      {y | ‖(y.2 : ℂ) * y.1.2‖ < d} := hq.comp h1.contDiffOn fun y hy => hy
  exact reCLM.contDiff.comp_contDiffOn
    ((conjCLE.contDiff.comp_contDiffOn h2).mul (contDiff_snd.comp contDiff_fst).contDiffOn)

theorem contDiffOn_rayIntegral :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) {p | ‖p.2‖ < d} :=
  StarConvexPrimitive.contDiffOn_parametric_intervalIntegral
    (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)
      (fun _ hp _ hr => norm_mul_lt hr hp) (contDiffOn_integrand hq)

/-- The derivative under the integral sign. -/
private theorem fderiv_rayIntegral (hz : ‖z‖ < d) (v : ℝ × ℂ) :
    fderiv ℝ (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, z) v =
      ∫ r in (0 : ℝ)..1, (conj (fderiv ℝ (fun p : ℝ × ℂ => q p.1 p.2) (t, r * z)
        (v.1, r * v.2)) * z + conj (q t (r * z)) * v.2).re := by
  have hW : IsOpen {y : (ℝ × ℂ) × ℝ | ‖(y.2 : ℂ) * y.1.2‖ < d} :=
    isOpen_lt (by fun_prop) continuous_const
  have hf := (contDiffOn_integrand hq).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have h1 := StarConvexPrimitive.hasFDerivAt_intervalIntegral (x₀ := (t, z)) hW hf
    fun r hr => norm_mul_lt hr hz
  have h2 : ContinuousOn (fun r : ℝ => (fderiv ℝ (fun y : (ℝ × ℂ) × ℝ =>
      (conj (q y.1.1 (y.2 * y.1.2)) * y.1.2).re) ((t, z), r)).comp
        (ContinuousLinearMap.inl ℝ (ℝ × ℂ) ℝ)) (Icc 0 1) :=
    ((hf.continuousOn_fderiv_of_isOpen hW le_rfl).comp (by fun_prop) fun r hr =>
      norm_mul_lt hr hz).clm_comp continuousOn_const
  have h3 : (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) = fun p : ℝ × ℂ => ∫ r in (0 : ℝ)..1,
    (conj (q p.1 (r * p.2)) * p.2).re := rfl
  rw [h3, h1.fderiv, ContinuousLinearMap.intervalIntegral_apply
    (h2.intervalIntegrable_of_Icc zero_le_one)]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le zero_le_one] at hr
  have h4 : HasFDerivAt (fun p : ℝ × ℂ => q p.1 p.2) _ (t, (r : ℂ) * z) :=
    ((hq.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (norm_mul_lt hr hz))).differentiableAt (by simp)).hasFDerivAt
  have h5 : HasFDerivAt (fun y : (ℝ × ℂ) × ℝ => y.1.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (.fst ℝ (ℝ × ℂ) ℝ)) ((t, z), r) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (.fst ℝ (ℝ × ℂ) ℝ)).hasFDerivAt
  have h6 : HasFDerivAt (fun y : (ℝ × ℂ) × ℝ => (y.2 : ℂ))
      (ofRealCLM.comp (.snd ℝ (ℝ × ℂ) ℝ)) ((t, z), r) :=
    (ofRealCLM.comp (.snd ℝ (ℝ × ℂ) ℝ)).hasFDerivAt
  have h7 : HasFDerivAt (fun y : (ℝ × ℂ) × ℝ => y.1.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (.fst ℝ (ℝ × ℂ) ℝ)) ((t, z), r) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (.fst ℝ (ℝ × ℂ) ℝ)).hasFDerivAt
  have h8 := reCLM.hasFDerivAt.comp ((t, z), r) ((conjCLE.hasFDerivAt.comp ((t, z), r)
    (h4.comp ((t, z), r) (h7.prodMk (h6.mul h5)))).mul h5)
  have h9 := congrArg (fun L => L (v, (0 : ℝ))) h8.fderiv
  refine h9.trans ?_
  simp
  ring

/-- **The radial gauge** in the plane. -/
theorem sub_fderiv_rayIntegral (hz : ‖z‖ < d) (w : ℂ) :
    (conj w * q t z).re - fderiv ℝ (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, z) (0, w) =
      (conj w * (I * z)).re * ∫ r in (0 : ℝ)..1, r * (2 * (wirtinger (q t) (r * z)).im) := by
  have hU : IsOpen {p : ℝ × ℂ | ‖p.2‖ < d} := isOpen_lt (by fun_prop) continuous_const
  have hd {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ (fun p : ℝ × ℂ => q p.1 p.2) (t, (r : ℂ) * z) :=
    (hq.contDiffAt (hU.mem_nhds (norm_mul_lt hr hz))).differentiableAt (by simp)
  have h1 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) := hasDerivAt_ray (t := t) hq hz hr
  have h2 := continuousOn_fderiv_ray (t := t) hq hz
  have h3 : ContinuousOn (fun r : ℝ => q t (r * z)) (Icc 0 1) := fun r hr =>
    (h1 hr).continuousAt.continuousWithinAt
  have h4 : IntervalIntegrable (fun r : ℝ => (conj w * q t (r * z)).re + r * (conj w *
      fderiv ℝ (fun p : ℝ × ℂ => q p.1 p.2) (t, (r : ℂ) * z) (0, z)).re) MeasureTheory.volume 0 1 :=
    ((continuous_re.comp_continuousOn (continuousOn_const.mul h3)).add (continuousOn_id.mul
      (continuous_re.comp_continuousOn (continuousOn_const.mul
        (h2.clm_apply continuousOn_const))))).intervalIntegrable_of_Icc zero_le_one
  have h5 : IntervalIntegrable (fun r : ℝ => (conj (fderiv ℝ (fun p : ℝ × ℂ => q p.1 p.2)
      (t, (r : ℂ) * z) (0, r * w)) * z + conj (q t (r * z)) * w).re) MeasureTheory.volume 0 1 :=
    (continuous_re.comp_continuousOn (((continuous_conj.comp_continuousOn
      (h2.clm_apply (by fun_prop))).mul continuousOn_const).add
        ((continuous_conj.comp_continuousOn h3).mul
          continuousOn_const))).intervalIntegrable_of_Icc zero_le_one
  have h6 : ∫ r in (0 : ℝ)..1, ((conj w * q t (r * z)).re + r * (conj w *
      fderiv ℝ (fun p : ℝ × ℂ => q p.1 p.2) (t, (r : ℂ) * z) (0, z)).re) =
        (conj w * q t z).re := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ => r * (conj w * q t (r * z)).re) (fun r hr => ?_) h4).trans (by simp)
    rw [uIcc_of_le zero_le_one] at hr
    exact ((hasDerivAt_id r).mul (reCLM.hasFDerivAt.comp_hasDerivAt r
      ((h1 hr).const_mul (conj w)))).congr_deriv (by simp)
  rw [← h6, fderiv_rayIntegral hq hz, ← intervalIntegral.integral_sub h4 h5,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le zero_le_one] at hr
  have h7 (v : ℂ) : fderiv ℝ (fun p : ℝ × ℂ => q p.1 p.2) (t, (r : ℂ) * z) (0, v) =
      wirtinger (q t) (r * z) * v + wirtingerBar (q t) (r * z) * conj v := by
    rw [← fderiv_apply_eq]
    exact (congrArg (· v) ((hd hr).hasFDerivAt.comp ((r : ℂ) * z)
      (hasFDerivAt_prodMk_right t _)).fderiv).symm
  simp only [h7]
  simp
  ring

omit hq in
/-- **The radial gauge** along the orbit: the part of the connection along the orbit is a function
of the time up to a bounded function. -/
theorem IsTubeSolution.abs_sub_fderiv_rayIntegral_le (h : IsTubeSolution κ K ρ d ν μ s q α b)
    (hκ : 0 ≤ κ) (hz : ‖z‖ < d) {C : ℝ} (hC : ∀ w, ‖w‖ < d → ‖α t w‖ * ‖b t w‖ ≤ C) :
    |s t z - s t 0 - fderiv ℝ (fun p : ℝ × ℂ => rayIntegral q p.1 p.2) (t, z)
      (1, flow (ν t) (μ t) z)| ≤ 2 * κ * C * ‖z‖ := by
  have hU : IsOpen {p : ℝ × ℂ | ‖p.2‖ < d} := isOpen_lt (by fun_prop) continuous_const
  have hm {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) := hU.mem_nhds
    (show (t, (r : ℂ) * z) ∈ {p : ℝ × ℂ | ‖p.2‖ < d} from norm_mul_lt hr hz)
  have hq := h.contDiffOn_connection
  have hs := h.contDiffOn_line
  have hsd {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :=
    (hs.contDiffAt (hm hr)).differentiableAt (by simp)
  have hqd {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :=
    (hq.contDiffAt (hm hr)).differentiableAt (by simp)
  have h1 : IntervalIntegrable (fun r : ℝ => fderiv ℝ (fun p : ℝ × ℂ => s p.1 p.2)
      (t, (r : ℂ) * z) (0, z)) MeasureTheory.volume 0 1 :=
    ((continuousOn_fderiv_ray hs hz).clm_apply
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have h2 : ∫ r in (0 : ℝ)..1, fderiv ℝ (fun p : ℝ × ℂ => s p.1 p.2) (t, (r : ℂ) * z) (0, z) =
      s t z - s t 0 := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ => s t (r * z)) (fun r hr => ?_) h1).trans (by simp)
    rw [uIcc_of_le zero_le_one] at hr
    exact hasDerivAt_ray hs hz hr
  have h3 : IntervalIntegrable (fun r : ℝ => (conj (fderiv ℝ (fun p : ℝ × ℂ => q p.1 p.2)
      (t, (r : ℂ) * z) (1, r * flow (ν t) (μ t) z)) * z +
        conj (q t (r * z)) * flow (ν t) (μ t) z).re) MeasureTheory.volume 0 1 := by
    have h4 := continuousOn_fderiv_ray (t := t) hq hz
    have h5 : ContinuousOn (fun r : ℝ => q t (r * z)) (Icc 0 1) := fun r hr =>
      (hasDerivAt_ray (t := t) hq hz hr).continuousAt.continuousWithinAt
    exact (continuous_re.comp_continuousOn (((continuous_conj.comp_continuousOn
      (h4.clm_apply (by fun_prop))).mul continuousOn_const).add
        ((continuous_conj.comp_continuousOn h5).mul
          continuousOn_const))).intervalIntegrable_of_Icc zero_le_one
  rw [← h2, fderiv_rayIntegral hq hz, ← intervalIntegral.integral_sub h1 h3, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * κ * C * ‖z‖)
    fun r hr => ?_).trans_eq (by rw [sub_zero, abs_one, mul_one])
  rw [uIoc_of_le zero_le_one] at hr
  have hr' := Ioc_subset_Icc_self hr
  have hw := norm_mul_lt hr' hz
  have h4 : flow (ν t) (μ t) (r * z) = r * flow (ν t) (μ t) z := by
    simp only [flow, map_mul, conj_ofReal]
    ring
  have h5 := h.curvature_line t _ hw
  rw [← (fderiv_apply_pair (hqd hr') _).2, h4] at h5
  have h6 : fderiv ℝ (fun p : ℝ × ℂ => s p.1 p.2) (t, (r : ℂ) * z) (0, z) =
      (conj (2 * wirtingerBar (fun w => (s t w : ℂ)) (r * z)) * z).re := by
    have h7 : DifferentiableAt ℝ (s t) (r * z) :=
      ((hsd hr').hasFDerivAt.comp _ (hasFDerivAt_prodMk_right t _)).differentiableAt
    have h8 (v : ℂ) : fderiv ℝ (fun w => (s t w : ℂ)) (r * z) v = fderiv ℝ (s t) (r * z) v :=
      congrArg (· v) (ofRealCLM.hasFDerivAt.comp _ h7.hasFDerivAt).fderiv
    have h9 (L : ℂ →L[ℝ] ℝ) : L z = z.re * L 1 + z.im * L I := by
      conv_lhs => rw [← re_add_im z, ← mul_one (z.re : ℂ), ← real_smul, ← real_smul, map_add,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [(fderiv_apply_pair (hsd hr') _).1, wirtingerBar, h8, h8, h9, mul_div_cancel₀ _ two_ne_zero]
    simp
    ring
  have h7 : fderiv ℝ (fun p : ℝ × ℂ => s p.1 p.2) (t, (r : ℂ) * z) (0, z) -
      (conj (fderiv ℝ (fun p : ℝ × ℂ => q p.1 p.2) (t, (r : ℂ) * z)
        (1, r * flow (ν t) (μ t) z)) * z + conj (q t (r * z)) * flow (ν t) (μ t) z).re =
          2 * κ * (α t (r * z) * conj (b t (r * z)) * z).re := by
    have h8 : fderiv ℝ (fun p : ℝ × ℂ => q p.1 p.2) (t, (r : ℂ) * z)
        (1, r * flow (ν t) (μ t) z) = I * ν t * q t (r * z) - μ t * conj (q t (r * z)) +
          2 * wirtingerBar (fun w => (s t w : ℂ)) (r * z) -
            2 * κ * conj (α t (r * z)) * b t (r * z) := by
      linear_combination h5
    rw [h6, h8, flow]
    simp
    ring
  rw [h7, norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc (2 * κ)]
  refine mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans ?_) (by positivity)
  rw [norm_mul, norm_mul, norm_conj]
  exact mul_le_mul_of_nonneg_right (hC _ hw) (norm_nonneg z)

end SeibergWitten.VortexLine
