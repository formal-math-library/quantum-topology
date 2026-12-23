/-
Definitions and first lemmas: the area form on the plane with a dilating chart.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# The area form on the plane with a dilating chart: definitions and first lemmas

## Main definitions

* `Manifold.ScalePlane.areaTwoForm`: the 2-form `(v, w) ↦ v.re * w.im - w.re * v.im` on `ℂ`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

namespace ScalePlane

/-- The area 2-form `dx ∧ dy` of `ℂ`. -/
def areaTwoForm : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (Complex.reCLM.smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
      Complex.imCLM))

/-- The value of the area 2-form. -/
theorem areaTwoForm_apply (v w : ℂ) : areaTwoForm ![v, w] = v.re * w.im - w.re * v.im := by
  simp [areaTwoForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

end ScalePlane

end Manifold
