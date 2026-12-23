/-
Definitions and first lemmas: the curvature tensor of a metric of constant curvature.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The curvature tensor of a metric of constant curvature: definitions and first lemmas

## Main definitions

* `Riemannian.IsMetricOn g U`: `g` is smooth on the open set `U`, symmetric, positive definite on
  `U`.
-/

open Set
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}

/-- The function `g` is a Riemannian metric in coordinates on the open set `U`: it is smooth on
`U`, symmetric, and positive definite on `U`. -/
structure IsMetricOn (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ g U
  symm : ∀ z u v, g z u v = g z v u
  pos : ∀ z ∈ U, ∀ u, u ≠ 0 → 0 < g z u u

end Riemannian
