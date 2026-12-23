import Canon.Models.Trefoil.R3.Statement
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilR3.BiLipschitz

open TrefoilR3
open Set Real
open scoped ContDiff

/-- The curve of a parametrized knot read in the angle: `t ↦ f (e^{it})`. -/
def curve (f : Circle → ℝ³) (t : ℝ) : ℝ³ := f (Circle.exp t)

/-- The curve of a parametrized knot is smooth. -/
theorem contDiff_curve (f : Circle → ℝ³) (hf : IsRawKnot f) : ContDiff ℝ ∞ (curve f) := hf.2.1

/-- The derivative of the curve of a parametrized knot never vanishes. -/
theorem deriv_curve_ne_zero (f : Circle → ℝ³) (hf : IsRawKnot f) (t : ℝ) :
    deriv (curve f) t ≠ 0 :=
  hf.2.2 t

/-- The derivative of the curve of a parametrized knot is continuous. -/
theorem continuous_deriv_curve (f : Circle → ℝ³) (hf : IsRawKnot f) :
    Continuous (deriv (curve f)) :=
  (contDiff_curve f hf).continuous_deriv (by simp)

/-- The curve of a parametrized knot is differentiable. -/
theorem differentiable_curve (f : Circle → ℝ³) (hf : IsRawKnot f) : Differentiable ℝ (curve f) :=
  (contDiff_curve f hf).differentiable (by simp)

/-- The averaged derivative of the curve between the angles `s` and `s + h`. -/
def avgDeriv (f : Circle → ℝ³) (s h : ℝ) : ℝ³ :=
  ∫ τ in (0 : ℝ)..1, deriv (curve f) (h * τ + s)

/-- The averaged derivative is continuous in the pair `(s, h)`. -/
theorem continuous_avgDeriv (f : Circle → ℝ³) (hf : IsRawKnot f) :
    Continuous fun p : ℝ × ℝ => avgDeriv f p.1 p.2 := by
  unfold avgDeriv
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (τ : ℝ) => deriv (curve f) (p.2 * τ + p.1)) ?_ 0 1
  exact (continuous_deriv_curve f hf).comp (by fun_prop)

/-- The difference of two values of the curve is the angle difference times the averaged
derivative. -/
theorem curve_sub_eq (f : Circle → ℝ³) (hf : IsRawKnot f) (s h : ℝ) :
    curve f (h + s) - curve f s = h • avgDeriv f s h := by
  unfold avgDeriv
  rw [intervalIntegral.smul_integral_comp_mul_add]
  simp only [mul_zero, zero_add, mul_one]
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => differentiable_curve f hf x)
    ((continuous_deriv_curve f hf).intervalIntegrable _ _)]

/-- Near the diagonal: at `h = 0` the averaged derivative is the derivative, which is not zero. -/
theorem avgDeriv_zero_ne_zero (f : Circle → ℝ³) (hf : IsRawKnot f) (s : ℝ) :
    avgDeriv f s 0 ≠ 0 := by
  unfold avgDeriv
  simp only [zero_mul, zero_add, intervalIntegral.integral_const, sub_zero, one_smul]
  exact deriv_curve_ne_zero f hf s

/-- Far from the diagonal: for `0 < |h| ≤ π` the averaged derivative is not zero, since the knot
is injective. -/
theorem avgDeriv_ne_zero_of_ne (f : Circle → ℝ³) (hf : IsRawKnot f) (s h : ℝ) (hh : h ≠ 0)
    (h1 : -π ≤ h) (h2 : h ≤ π) : avgDeriv f s h ≠ 0 := by
  intro hD
  have hF : curve f (h + s) = curve f s := by
    have := curve_sub_eq f hf s h
    rw [hD, smul_zero, sub_eq_zero] at this
    exact this
  have hE : Circle.exp (h + s) = Circle.exp s := hf.1 hF
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hE
  have hhm : h = m * (2 * π) := by linarith
  rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    nlinarith [pi_pos]
  · exact hh (by rw [hhm, hm0]; simp)
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith [pi_pos]

/-- On the square `[-π, π] × [-π, π]` the averaged derivative never vanishes. -/
theorem avgDeriv_ne_zero (f : Circle → ℝ³) (hf : IsRawKnot f) (s h : ℝ) (h1 : -π ≤ h) (h2 : h ≤ π) :
    avgDeriv f s h ≠ 0 := by
  by_cases hh : h = 0
  · rw [hh]
    exact avgDeriv_zero_ne_zero f hf s
  · exact avgDeriv_ne_zero_of_ne f hf s h hh h1 h2

/-- The averaged derivative has norm at least some `μ > 0` on the square `[-π, π] × [-π, π]`. -/
theorem exists_lower_bound (f : Circle → ℝ³) (hf : IsRawKnot f) :
    ∃ μ > 0, ∀ s h : ℝ, s ∈ Icc (-π) π → h ∈ Icc (-π) π → μ ≤ ‖avgDeriv f s h‖ := by
  have hK : IsCompact (Icc (-π) π ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (-π) π ×ˢ Icc (-π) π).Nonempty :=
    ⟨(0, 0), ⟨⟨by linarith [pi_pos], pi_pos.le⟩, ⟨by linarith [pi_pos], pi_pos.le⟩⟩⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => ‖avgDeriv f p.1 p.2‖) (Icc (-π) π ×ˢ Icc (-π) π) :=
    (continuous_avgDeriv f hf).norm.continuousOn
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hc
  have hp2 : p.2 ∈ Icc (-π) π := (Set.mem_prod.1 hp).2
  refine ⟨‖avgDeriv f p.1 p.2‖, norm_pos_iff.2 (avgDeriv_ne_zero f hf _ _ hp2.1 hp2.2), ?_⟩
  intro s h hs hh
  exact isMinOn_iff.1 hmin (s, h) (Set.mk_mem_prod hs hh)

/-- The chord of the circle is at most the angle: `dist (e^{is}) (e^{i(s+h)}) ≤ |h|`. -/
theorem dist_exp_le (s h : ℝ) : dist (Circle.exp s) (Circle.exp (s + h)) ≤ |h| := by
  show dist (Circle.exp s : ℂ) (Circle.exp (s + h) : ℂ) ≤ |h|
  rw [Circle.coe_exp, Circle.coe_exp, dist_comm, dist_eq_norm]
  have e : Complex.exp (↑(s + h) * Complex.I) - Complex.exp (↑s * Complex.I)
      = Complex.exp (↑s * Complex.I) * (Complex.exp (Complex.I * h) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := h)
  rwa [Real.norm_eq_abs] at this

/-- Lifts: every two points of the circle are `e^{is}` and `e^{i(s+h)}` with `s, h ∈ [-π, π]`. -/
theorem exists_lifts (z w : Circle) :
    ∃ s h : ℝ, s ∈ Icc (-π) π ∧ h ∈ Icc (-π) π ∧ Circle.exp s = z ∧ Circle.exp (s + h) = w := by
  refine ⟨Complex.arg z, toIocMod two_pi_pos (-π) (Complex.arg w - Complex.arg z),
    ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_, Circle.exp_arg z, ?_⟩
  · have := toIocMod_mem_Ioc two_pi_pos (-π) (Complex.arg w - Complex.arg z)
    exact ⟨this.1.le, by linarith [this.2]⟩
  · refine (Circle.exp_eq_exp.2
      ⟨-toIocDiv two_pi_pos (-π) (Complex.arg w - Complex.arg z), ?_⟩).trans (Circle.exp_arg w)
    rw [toIocMod, zsmul_eq_mul]
    push_cast
    ring

/-- (A1) Every parametrized knot is bi-Lipschitz onto its image. -/
theorem biLipschitz : TrefoilR3.owed_biLipschitz := by
  intro f hf
  obtain ⟨μ, hμ, hbound⟩ := exists_lower_bound f hf
  refine ⟨μ, hμ, fun z w => ?_⟩
  obtain ⟨s, h, hs, hh, rfl, rfl⟩ := exists_lifts z w
  have hd : dist (f (Circle.exp s)) (f (Circle.exp (s + h))) = |h| * ‖avgDeriv f s h‖ := by
    rw [dist_comm, dist_eq_norm]
    have := curve_sub_eq f hf s h
    unfold curve at this
    rw [add_comm s h, this, norm_smul, Real.norm_eq_abs]
  rw [hd]
  calc μ * dist (Circle.exp s) (Circle.exp (s + h)) ≤ μ * |h| :=
        mul_le_mul_of_nonneg_left (dist_exp_le s h) hμ.le
    _ ≤ ‖avgDeriv f s h‖ * |h| := mul_le_mul_of_nonneg_right (hbound s h hs hh) (abs_nonneg h)
    _ = |h| * ‖avgDeriv f s h‖ := mul_comm _ _

end TrefoilR3.BiLipschitz
