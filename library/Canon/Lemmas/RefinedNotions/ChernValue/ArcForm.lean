/-
One-forms of the circle which vanish off a short arc.
-/
import Canon.Lemmas.Manifold.CircleLattice.SphereMap
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.Manifold.Integral.Circle
import Canon.Lemmas.Surface.TorusOrientation

/-!
# One-forms of the circle on a short arc

The angular form of the circle differs by the differential of a function from a form which vanishes
off a given arc round one.

## Main definitions and results

* `RefinedNotions.circleForm`: the angular form of the circle.
* `RefinedNotions.exists_arcForm`
-/

noncomputable section

open Set Manifold MeasureTheory
open scoped Manifold ContDiff Real

namespace RefinedNotions

/-- The angular form `dθ / 2π` of the circle. -/
abbrev circleForm : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] ℝ :=
  angularForm (𝓡 1) fun z : Circle => (z : ℂ)

theorem circleForm_circleTangent (z : Circle) :
    circleForm z (fun _ => Surface.circleTangent z) = (2 * π)⁻¹ := by
  refine (congrArg (fun w : ℂ => (2 * π)⁻¹ * (starRingEnd ℂ (z : ℂ) * w).im)
    (Surface.mfderiv_coe_circleTangent z)).trans ?_
  rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
  simp

/-- The integral of a multiple of the angular form of the circle. -/
theorem integral_smul_circleForm {f : Circle → ℝ} (hf : Continuous f) :
    Manifold.integral (𝓡 1) Surface.circleOrientation (fun z => f z • circleForm z) =
      ∫ t in (-π)..π, (2 * π)⁻¹ * f (Circle.exp t) := by
  have e : (fun z => f z • circleForm z) = fun z => ((2 * π)⁻¹ * f z) • circleAngleForm z :=
    funext fun z => by
      rw [eq_smul_circleAngleForm z (circleForm z), circleForm_circleTangent, smul_smul, mul_comm]
  have hk : 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := finrank_euclideanSpace_fin.symm
  rw [e, Manifold.integral, dif_pos hk]
  exact chartSum_circle _ (continuous_const.mul hf) hk _
    (chartPartition (𝓡 1) Circle).1.toPartitionOfUnity id (chartPartition_isSubordinate (𝓡 1))

/-- **The angular form on a short arc.** The angular form of the circle differs by an exact form
from a form which vanishes off a given arc round one. -/
theorem exists_arcForm {ρ : ℝ} (hρ : 0 < ρ) (hρπ : ρ ≤ π) :
    ∃ (α : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] ℝ) (g : Circle → ℝ),
      IsSmoothForm (𝓡 1) α ∧ ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g ∧
      α = circleForm + differential (𝓡 1) g ∧
      (∀ z : Circle, (z : ℂ).re ≤ Real.cos ρ → α z = 0) ∧
      Manifold.integral (𝓡 1) Surface.circleOrientation α = 1 := by
  have hs : IsSmoothForm (𝓡 1) circleForm :=
    (CircleLattice.smooth_closed_angularForm contMDiff_circle_coe Circle.norm_coe).1
  set χ : Circle → ℝ := fun z => Real.smoothTransition ((z : ℂ).re - Real.cos ρ) with hχdef
  have hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ := (Real.smoothTransition.contDiff.comp
    (Complex.reCLM.contDiff.sub contDiff_const)).comp_contMDiff contMDiff_circle_coe
  have hχe : Continuous fun t => (2 * π)⁻¹ * χ (Circle.exp t) :=
    continuous_const.mul (hχ.continuous.comp Circle.exp.continuous)
  set c : ℝ := ∫ t in (-π)..π, (2 * π)⁻¹ * χ (Circle.exp t) with hcdef
  have hc : 0 < c := by
    refine intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hχe.continuousOn
      (fun t _ => mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))
      ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, mul_pos (by positivity)
        (Real.smoothTransition.pos_of_pos ?_)⟩
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hρπ hρ
    simpa using this
  have h1 : ∀ a : ℝ, Manifold.integral (𝓡 1) Surface.circleOrientation
      (fun z => (c⁻¹ * χ z - a) • circleForm z) = 1 - a := fun a => by
    rw [integral_smul_circleForm (f := fun z => c⁻¹ * χ z - a)
      ((continuous_const.mul hχ.continuous).sub continuous_const)]
    have e : (fun t => (2 * π)⁻¹ * (c⁻¹ * χ (Circle.exp t) - a)) =
        fun t => c⁻¹ * ((2 * π)⁻¹ * χ (Circle.exp t)) - (2 * π)⁻¹ * a := funext fun t => by ring
    rw [e, intervalIntegral.integral_sub ((hχe.const_mul _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul, ← hcdef,
      inv_mul_cancel₀ hc.ne', intervalIntegral.integral_const, smul_eq_mul,
      show π - -π = 2 * π by ring, mul_inv_cancel_left₀ (by positivity)]
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1))) Circle :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle)
  have _ : IsManifold (𝓡 (0 + 1)) ∞ Circle := inferInstanceAs (IsManifold (𝓡 1) ∞ Circle)
  obtain ⟨β, hβ, hβd⟩ := CircleLattice.exists_extDeriv_eq_of_integral_eq_zero (k := 0)
    Surface.circleOrientation (IsSmoothForm.fun_smul
      (((contMDiff_const (c := c⁻¹)).mul hχ).sub (contMDiff_const (c := 1))) hs)
    (by simpa using h1 1)
  have hβg : functionForm (𝓡 1) (fun z : Circle => β z ![]) = β := funext fun z =>
    ContinuousAlternatingMap.ext fun v => congrArg (β z) (Subsingleton.elim _ _)
  refine ⟨fun z => (c⁻¹ * χ z) • circleForm z, fun z => β z ![],
    IsSmoothForm.fun_smul (contMDiff_const.mul hχ) hs,
    (isSmoothForm_constOfIsEmpty_iff _).1 (hβg ▸ hβ), ?_, fun z hz => ?_, by simpa using h1 0⟩
  · rw [differential, hβg]
    refine (funext fun z => ?_ : _ = circleForm + _)
    refine Eq.trans (?_ : _ = circleForm z + (c⁻¹ * χ z - 1) • circleForm z)
      (congrArg (circleForm z + ·) (congrFun hβd z)).symm
    module
  · rw [hχdef]
    simp [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hz)]

end RefinedNotions

end
