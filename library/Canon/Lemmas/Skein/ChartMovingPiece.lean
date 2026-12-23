/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Immersions with a local left inverse

The maps which move a piece of a framed link inside a chart (rigid motions of strips, rotations
of tubes, inverse charts of arms) are immersions because each has a differentiable left inverse
near every point.  This file contains the lemma behind this.

## Main statements

* `Skein.injective_fderiv_of_eventually_leftInverse`: a map with a differentiable left inverse
  near a point has injective derivative there.
-/

open scoped Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map with a differentiable left inverse near a point has injective derivative there. -/
theorem injective_fderiv_of_eventually_leftInverse {f g : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) : Function.Injective (fderiv ℝ f x) := by
  have h1 : HasFDerivAt (fun y => g (f y)) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
    hg.hasFDerivAt.comp x hf.hasFDerivAt
  have h2 : HasFDerivAt (fun y => g (f y)) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq h
  have h3 := h1.unique h2
  have key : ∀ v, fderiv ℝ g (f x) (fderiv ℝ f x v) = v := fun v => DFunLike.congr_fun h3 v
  intro v w hvw
  rw [← key v, ← key w, hvw]

end Skein
