/-
Real differential forms that are smooth on a subset of a normed space.
-/
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# Forms smooth on a subset of a normed space

A normed space has one chart, in which a form on it is a map into the alternating forms of the
space.  On an open subset the form is smooth exactly when this map is.

## Main results

* `Manifold.contDiffOn_of_isSmoothFormOn`, `Manifold.isSmoothFormOn_of_contDiffOn`
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {U : Set E}

/-- A form smooth on a subset of a normed space is a smooth map there. -/
theorem contDiffOn_of_isSmoothFormOn {η : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ}
    (h : IsSmoothFormOn 𝓘(ℝ, E) U η) :
    ContDiffOn ℝ ∞ (fun x => (show E [⋀^Fin k]→L[ℝ] ℝ from η x)) U := fun x hx => by
  have hx' := h x hx
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, formInChart_modelSpace] at hx'
  exact (by simpa [chartAt_self_eq] using hx' : ContDiffAt ℝ ∞ _ x).contDiffWithinAt

/-- A smooth map on an open subset of a normed space is a form smooth there. -/
theorem isSmoothFormOn_of_contDiffOn (hU : IsOpen U) {F : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (hF : ContDiffOn ℝ ∞ F U) :
    IsSmoothFormOn 𝓘(ℝ, E) U
      (fun x => F x : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ) := fun x hx => by
  rw [show formInChartB 𝓘(ℝ, E) x F = F from
      formInChart_modelSpace 𝓘(ℝ, E) (V := ℝ) (k := k) x F,
    show extChartAt 𝓘(ℝ, E) x x = x by simp [chartAt_self_eq]]
  exact (hF.contDiffAt (hU.mem_nhds hx)).contDiffWithinAt

end Manifold
