/-
Fields in a linear tube with exponential decay off the orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Fields with exponential decay in a tube

A field in a linear tube with the bound `exp (-a |z|)` has a square mean of the order of `a⁻²`.

## Main result

* `SeibergWitten.VortexLine.LinearTube.norm_sq_le_of_le_exp`: the estimate.
-/

open Manifold MeasureTheory
open FarTopology.InstantonClosed (FrameFields)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Fields in a tube with exponential decay off the orbit have small square mean. -/
theorem LinearTube.norm_sq_le_of_le_exp {T : LinearTube e} {V : FrameFields he P}
    (hV : ∀ y ∉ T.image T.radius, V y = 0) {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ} (ha : 0 < a)
    (h : ∀ t z, ‖z‖ < T.radius → ‖V (T (t, z))‖ ≤ g t * Real.exp (-(a * ‖z‖))) :
    ‖V‖ ^ 2 ≤ 2 / a ^ 2 * ∫ t in 0..T.period, g t ^ 2 := by
  have h0 : ∫ z : ℂ, Real.exp (-(2 * a) * ‖z‖) = Real.pi / (2 * a ^ 2) := by
    have h := Complex.integral_exp_neg_mul_rpow le_rfl (b := 2 * a) (by positivity)
    simp only [Real.rpow_one, div_one] at h
    rw [h, Real.Gamma_add_one two_ne_zero, Real.Gamma_two, Real.rpow_neg (by positivity),
      Real.rpow_two]
    field_simp
  have h1 : Real.pi / (2 * a ^ 2) ≤ 2 / a ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_le_four, sq_nonneg a]
  have hi : Integrable fun z : ℂ => Real.exp (-(2 * a) * ‖z‖) :=
    not_imp_comm.1 integral_undef (by rw [h0]; positivity)
  have hc : Continuous fun y => ‖V y‖ ^ 2 := V.contMDiff.continuous.norm.pow 2
  rw [FrameFields.norm_eq, FarTopology.InstantonClosed.meanNorm_sq he V.contMDiff.continuous,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T.image T.radius)
      (fun y hy => by rw [hV y hy, norm_zero, zero_pow two_ne_zero]),
    T.integral_image he hc le_rfl, intervalIntegral.integral_of_le T.period_pos.le,
    intervalIntegral.integral_of_le T.period_pos.le, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
    integral_nonneg fun z => by positivity) ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (continuous_const.mul (hg.pow 2)).integrableOn_Ioc
  · have h4 : ∫ z in Metric.ball 0 T.radius, ‖V (T (t, z))‖ ^ 2 ≤
        ∫ z : ℂ in Metric.ball 0 T.radius, g t ^ 2 * Real.exp (-(2 * a) * ‖z‖) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
        (hi.const_mul _).integrableOn ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      refine (pow_le_pow_left₀ (norm_nonneg _) (h t z (mem_ball_zero_iff.1 hz)) 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    refine h4.trans ((setIntegral_le_integral (hi.const_mul _)
      (Filter.Eventually.of_forall fun z => by positivity)).trans ?_)
    rw [integral_const_mul, h0, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

end SeibergWitten.VortexLine
