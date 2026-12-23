/-
A form on flat four-space with continuous derivatives that is not smooth.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ExtendForms
import Canon.Lemmas.TopologicalTheories.Excision.Lacunary
import Canon.Lemmas.TopologicalTheories.Excision.LineForms

/-!
# The extension of an operator of order zero

The component along `dt` is an operator of order zero on the smooth 1-forms.  The form `f(t) J dt`
for a lacunary series `f` is not smooth, but it is a limit of smooth forms with their first
derivatives, and the operator is extended to it by its formula.

## Main results

* `FarTopology.Excision.LineModel.isC1_timeForm_lacunary`: the form is such a limit.
* `FarTopology.Excision.LineModel.extendForms_timePart`: the value of the extended operator.
-/

noncomputable section

namespace FarTopology.Excision.LineModel

open scoped ContDiff Topology
open Set Filter InstantonWeb
open InstantonWeb.FlatModel InstantonWeb.CylinderModel

/-- The derivative of the function `f` of the time. -/
def timeDerivative : ℝ →L[ℝ] Coord 4 →L[ℝ] Fin 4 → End3 :=
  ContinuousLinearMap.toSpanSingleton ℝ
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight timeFactor)

set_option maxSynthPendingDepth 3 in
/-- The derivative of the form `f(t) J dt`. -/
theorem fderiv_timeForm {f : ℝ → ℝ} (hf : Differentiable ℝ f) {i : lineAtlas.Index} {z : Coord 4}
    (hz : z ∈ lineAtlas.domain i) :
    fderiv ℝ (timeForm f i) z = timeDerivative (deriv f (z 0)) := by
  have h : timeForm f i =ᶠ[𝓝 z] fun y => f (y 0) • timeFactor := by
    filter_upwards [(lineAtlas.isOpen_domain i).mem_nhds hz] with y hy using timeForm_eq i hy
  have h1 := (hf (z 0)).hasDerivAt.comp_hasFDerivAt z
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Coord 4 => f (y 0) • timeFactor) (timeDerivative (deriv f (z 0)))
      z := (h1.smul_const timeFactor).congr_fderiv <| ContinuousLinearMap.ext fun v =>
    show (deriv f (z 0) * v 0) • timeFactor = deriv f (z 0) • v 0 • timeFactor from mul_smul _ _ _
  rw [h.fderiv_eq, h2.fderiv]

set_option maxSynthPendingDepth 3 in
/-- The form of the lacunary series is a limit of smooth forms with their first derivatives. -/
theorem isC1_timeForm_lacunary : IsC1 lineBundle (timeForm (lacunary 8)) := by
  have hd (k : ℕ) (t : ℝ) : HasDerivAt (lacunaryTerm 8 k) (deriv (lacunaryTerm 8 k) t) t :=
    ((contDiff_lacunaryTerm 8 k).differentiable (by simp)).differentiableAt.hasDerivAt
  have hb (k : ℕ) (t : ℝ) : ‖deriv (lacunaryTerm 8 k) t‖ ≤ 2 * Real.pi * 2⁻¹ ^ k := by
    simpa using abs_iteratedDeriv_lacunaryTerm_le (a := 8) (j := 1) (by norm_num) k t
  have hl (t : ℝ) : HasDerivAt (lacunary 8) (∑' k, deriv (lacunaryTerm 8 k) t) t :=
    hasDerivAt_tsum (summable_bound _) hd hb (summable_lacunaryTerm (by norm_num) 0) t
  refine ⟨fun n => timeForm (partialSum 8 n), fun n => isOneForm_timeForm (contDiff_partialSum 8 n),
    fun i C hC _ => ⟨?_, ?_⟩⟩
  · have h0 : TendstoUniformlyOn (fun (n : ℕ) (z : Coord 4) => partialSum 8 n (z 0) • timeFactor)
        (fun z => lacunary 8 (z 0) • timeFactor) atTop C := by
      have h1 := (ContinuousLinearMap.toSpanSingleton ℝ timeFactor).uniformContinuous
      exact (h1.comp_tendstoUniformly ((tendstoUniformly_partialSum (by norm_num)).comp
        fun z : Coord 4 => z 0)).tendstoUniformlyOn
    exact (h0.congr (.of_forall fun n z hz =>
      (timeForm_eq i (hC hz)).symm)).congr_right fun z hz => (timeForm_eq i (hC hz)).symm
  · have h0 : TendstoUniformlyOn (fun (n : ℕ) (z : Coord 4) =>
        timeDerivative (∑ k ∈ Finset.range n, deriv (lacunaryTerm 8 k) (z 0)))
        (fun z => timeDerivative (∑' k, deriv (lacunaryTerm 8 k) (z 0))) atTop C := by
      have h1 := timeDerivative.uniformContinuous
      exact (h1.comp_tendstoUniformly ((tendstoUniformly_tsum_nat (summable_bound _) hb).comp
        fun z : Coord 4 => z 0)).tendstoUniformlyOn
    refine (h0.congr (.of_forall fun n z hz => ?_)).congr_right fun z hz => ?_
    · rw [fderiv_timeForm ((contDiff_partialSum 8 n).differentiable (by simp)) (hC hz)]
      exact congrArg timeDerivative (HasDerivAt.fun_sum fun k _ => hd k (z 0)).deriv.symm
    · rw [fderiv_timeForm (fun t => (hl t).differentiableAt) (hC hz), (hl (z 0)).deriv]

/-- The component along `dt` is extended by its formula. -/
theorem extendForms_timePart :
    extendForms lineBundle timePart (timeForm (lacunary 8)) = timePart (timeForm (lacunary 8)) := by
  refine extendForms_eq_self (fun φ hφ h i z => ?_) isC1_timeForm_lacunary
  by_cases hz : z ∈ lineAtlas.domain i
  · exact ((tendsto_pi_nhds.1 (h.tendsto hz) 0).prodMk_nhds tendsto_const_nhds)
  · have h1 (n : ℕ) : φ n i z = 0 := (hφ n).2.1 i z hz
    have h2 : timeForm (lacunary 8) i z = 0 := funext fun μ => if_neg hz
    simp [valueAt, timePart, h1, h2]

end FarTopology.Excision.LineModel

end
