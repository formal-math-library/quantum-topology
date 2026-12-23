/-
Coefficients of one-forms in the charts of a Riemann surface.
-/
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve

/-!
# One-forms in a chart

## Main results

* `TopologicalRecursion.analyticAt_transition`: a change of charts is holomorphic.
* `TopologicalRecursion.chartCoeff_dlog`: in every chart the form `df / f` is a logarithmic
  derivative.
-/

noncomputable section

namespace TopologicalRecursion

open Filter
open scoped Topology Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The coefficient of a form in the chart at `a`, at the point `a` itself. -/
theorem chartCoeff_self (η : X → ℂ) (a : X) : chartCoeff η a (extChartAt 𝓘(ℂ) a a) = η a := by
  have h : extChartAt 𝓘(ℂ) a ∘ (extChartAt 𝓘(ℂ) a).symm =ᶠ[𝓝 (extChartAt 𝓘(ℂ) a a)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a] with z hz
    exact (extChartAt 𝓘(ℂ) a).right_inv hz
  rw [chartCoeff, extChartAt_to_inv, h.deriv_eq, deriv_id, mul_one]

/-- A change of charts is holomorphic. -/
theorem analyticAt_transition [RiemannSurface X] {a b : X} {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℂ) a).target)
    (hb : (extChartAt 𝓘(ℂ) a).symm z ∈ (extChartAt 𝓘(ℂ) b).source) :
    AnalyticAt ℂ (extChartAt 𝓘(ℂ) b ∘ (extChartAt 𝓘(ℂ) a).symm) z := by
  have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ)) (n := ω) b a (y := z)
    (by rw [PartialEquiv.trans_source, PartialEquiv.symm_source]; exact ⟨hz, hb⟩)
  rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h
  exact h.analyticAt

/-- A change of charts and its inverse. -/
theorem eventually_transition {a b : X} {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℂ) a).target)
    (hb : (extChartAt 𝓘(ℂ) a).symm z ∈ (extChartAt 𝓘(ℂ) b).source) :
    ∀ᶠ w in 𝓝 z, (extChartAt 𝓘(ℂ) b).symm (extChartAt 𝓘(ℂ) b ((extChartAt 𝓘(ℂ) a).symm w)) =
      (extChartAt 𝓘(ℂ) a).symm w := by
  have h := (continuousAt_extChartAt_symm'' hz).eventually
    ((isOpen_extChartAt_source b).mem_nhds hb)
  filter_upwards [h] with w hw
  exact (extChartAt 𝓘(ℂ) b).left_inv hw

/-- In every chart the form `df / f` is a logarithmic derivative. -/
theorem chartCoeff_dlog [RiemannSurface X] (f : X → ℂ) {a : X} {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℂ) a).target) :
    chartCoeff (dlog f) a z = logDeriv (f ∘ (extChartAt 𝓘(ℂ) a).symm) z := by
  set q := (extChartAt 𝓘(ℂ) a).symm z with hq
  have hqq : q ∈ (extChartAt 𝓘(ℂ) q).source := mem_extChartAt_source q
  have hqa : q ∈ (extChartAt 𝓘(ℂ) a).source := (extChartAt 𝓘(ℂ) a).map_target hz
  set t := extChartAt 𝓘(ℂ) q ∘ (extChartAt 𝓘(ℂ) a).symm with ht
  set s := extChartAt 𝓘(ℂ) a ∘ (extChartAt 𝓘(ℂ) q).symm with hs
  have ht' : AnalyticAt ℂ t z := analyticAt_transition hz hqq
  have htz : t z = extChartAt 𝓘(ℂ) q q := rfl
  have htq : (extChartAt 𝓘(ℂ) q).symm (t z) = q := extChartAt_to_inv q
  have htqa : (extChartAt 𝓘(ℂ) q).symm (t z) ∈ (extChartAt 𝓘(ℂ) a).source := by rwa [htq]
  have hsz : s (t z) = z := by
    rw [hs, Function.comp_apply, htq, hq, (extChartAt 𝓘(ℂ) a).right_inv hz]
  have hs' : AnalyticAt ℂ s (t z) := analyticAt_transition (mem_extChartAt_target q) htqa
  have h1 : f ∘ (extChartAt 𝓘(ℂ) a).symm =ᶠ[𝓝 z] (f ∘ (extChartAt 𝓘(ℂ) q).symm) ∘ t := by
    filter_upwards [eventually_transition hz hqq] with w hw
    exact congrArg f hw.symm
  have h2 : f ∘ (extChartAt 𝓘(ℂ) q).symm =ᶠ[𝓝 (t z)] (f ∘ (extChartAt 𝓘(ℂ) a).symm) ∘ s := by
    filter_upwards [eventually_transition (b := a) (mem_extChartAt_target q) htqa] with w hw
    exact congrArg f hw.symm
  have h3 : chartCoeff (dlog f) a z = logDeriv (f ∘ (extChartAt 𝓘(ℂ) q).symm) (t z) * deriv t z :=
    rfl
  rw [h3, logDeriv_apply (f ∘ (extChartAt 𝓘(ℂ) a).symm), h1.deriv_eq, h1.self_of_nhds,
    ← logDeriv_apply]
  by_cases hd : DifferentiableAt ℂ (f ∘ (extChartAt 𝓘(ℂ) q).symm) (t z)
  · rw [logDeriv_comp hd ht'.differentiableAt]
  · have hd' : ¬ DifferentiableAt ℂ ((f ∘ (extChartAt 𝓘(ℂ) q).symm) ∘ t) z := fun h => hd <| by
      have h4 : DifferentiableAt ℂ (f ∘ (extChartAt 𝓘(ℂ) a).symm) (s (t z)) := by
        rw [hsz]
        exact h.congr_of_eventuallyEq h1
      exact (h4.comp (t z) hs'.differentiableAt).congr_of_eventuallyEq h2
    rw [logDeriv_apply, logDeriv_apply, deriv_zero_of_not_differentiableAt hd,
      deriv_zero_of_not_differentiableAt hd', zero_div, zero_div, zero_mul]

end TopologicalRecursion
