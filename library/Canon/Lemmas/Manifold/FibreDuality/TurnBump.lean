/-
Bump functions on the circle, and the angular form of a map to the circle.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The angular form and functions on the circle

The angular form of a map `θ` to the circle is cohomologous to its product with a function of `θ`
whose integral over the circle is one.

## Main results

* `Manifold.exists_turnBump`: such a function with support next to `1`.
* `Manifold.exists_differential_eq_sub_smul_angularForm`: the difference is a differential.
-/

open CircleLattice MeasureTheory Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A bump next to the point `1` of the circle, of integral one over the circle. -/
theorem exists_turnBump {r : ℝ} (hr : 0 < r) :
    ∃ B : ℂ → ℝ, ContDiff ℝ ∞ B ∧ (∀ z, r ≤ ‖z - 1‖ → B z = 0) ∧
      ∫ s in (0 : ℝ)..1, B (turn s) = 1 := by
  let f : ContDiffBump (1 : ℂ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hf : Continuous fun s : ℝ => f (turn s) := f.continuous.comp contDiff_turn.continuous
  have h0 : 0 < ∫ s in (0 : ℝ)..1, f (turn s) := by
    refine intervalIntegral.integral_pos zero_lt_one hf.continuousOn (fun s _ => f.nonneg)
      ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [show turn 0 = 1 by simp [turn]]
    exact f.pos_of_mem_ball (Metric.mem_ball_self f.rOut_pos)
  refine ⟨fun z => (∫ s in (0 : ℝ)..1, f (turn s))⁻¹ * f z, contDiff_const.mul f.contDiff,
    fun z hz => ?_, ?_⟩
  · exact mul_eq_zero_of_right _ (f.zero_of_le_dist (by rwa [dist_eq_norm]))
  · rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ h0.ne']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The angular form of a map to the circle differs from its product with a function on the circle
of integral one by the differential of a function. -/
theorem exists_differential_eq_sub_smul_angularForm {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    (h1 : ∀ x, ‖θ x‖ = 1) {B : ℂ → ℝ} (hB : ContDiff ℝ ∞ B)
    (hB1 : ∫ s in (0 : ℝ)..1, B (turn s) = 1) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧
      differential I g = fun x => (1 - B (θ x)) • angularForm I θ x := by
  let f : ℝ → ℝ := fun s => 1 - B (turn s)
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub (hB.comp contDiff_turn)
  have hfp : Periodic f 1 := fun s => by
    simp only [f]
    rw [turn_add, show turn 1 = 1 by simp [turn], mul_one]
  let G : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, f t
  have hG : ∀ s, HasDerivAt G (f s) s := fun s =>
    (hf.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hGs : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.2
    ⟨fun s => (hG s).differentiableAt, by rwa [funext fun s => (hG s).deriv]⟩
  have hGp : Periodic G 1 := fun s => by
    have h2 := hfp.intervalIntegral_add_eq s 0
    have h3 : ∫ t in (0 : ℝ)..1, f t = 0 := by
      have h4 := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := 1)
        (f := fun _ : ℝ => (1 : ℝ)) (g := fun s => B (turn s)) (by simp)
        ((hB.comp contDiff_turn).continuous.intervalIntegrable _ _)
      rw [hB1] at h4
      simpa using h4
    change (∫ t in (0 : ℝ)..s + 1, f t) = ∫ t in (0 : ℝ)..s, f t
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.continuous.intervalIntegrable 0 s) (hf.continuous.intervalIntegrable s (s + 1)), h2,
      zero_add, h3, add_zero]
  choose t ht using fun x => exists_eq_turn (h1 x)
  have he : ∀ g : M → ℝ, (∀ y, θ y = turn (g y)) → (fun x => G (t x)) = G ∘ g := fun g hg =>
    funext fun y => by
      obtain ⟨n, hn⟩ := turn_eq_turn_iff.1 ((ht y).symm.trans (hg y))
      have h := hGp.int_mul n (g y)
      rw [mul_one, show g y + n = t y by linarith] at h
      exact h
  refine ⟨fun x => G (t x), fun x => ?_, funext fun x => ContinuousAlternatingMap.ext_fin_one
    fun v => ?_⟩
  · obtain ⟨g, V, hV, hxV, hg, hgt, hgd⟩ := exists_angle hθ h1 x
    rw [he g hgt]
    exact hGs.comp_contMDiffAt (hg x hxV)
  · obtain ⟨g, V, hV, hxV, hg, hgt, hgd⟩ := exists_angle hθ h1 x
    have hgx : MDifferentiableAt I 𝓘(ℝ) g x := (hg x hxV).mdifferentiableAt (by simp)
    have hc := (hG (g x)).hasFDerivAt.hasMFDerivAt.comp x hgx.hasMFDerivAt
    rw [he g hgt, differential_apply hc.mdifferentiableAt, hc.mfderiv]
    change mvfderiv I g x v * f (g x) = (1 - B (θ x)) * angularForm I θ x ![v]
    rw [hgd x hxV, hgt x, mul_comm]

end Manifold
