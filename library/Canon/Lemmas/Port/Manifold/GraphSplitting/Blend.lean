import Canon.Lemmas.Port.Manifold.EmbeddingNearCompact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.Port.Notions.Skein.SkeinModule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Relation
import Canon.Lemmas.Port.Skein.Homotopy.PositiveEmbedding

/-!
# Tubes with given ends

A map of space into an oriented three-manifold that is a positive local diffeomorphism along the
segment of the first axis is changed near the two ends of the segment into two given maps that
agree with it on the axis. The result is a positive embedding of a thin tube.

## Main results

* `exists_tube`: the changed map, on a neighbourhood of the segment;
* `slabBox`, `isPositiveEmbedding_comp_slabBox`: thin tubes as positive embeddings of space.
-/

noncomputable section

open Set Filter Metric Real Function
open scoped Manifold ContDiff Topology

namespace Port.GraphSplitting

/-- The point of the first axis with the given coordinate. -/
def axisPoint (σ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[σ, 0, 0]

/-- On space a map preserves the standard orientation exactly when the determinant of its
derivative is positive. -/
theorem preservesOrientationAt_iff_det_pos
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 3)} :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) f y ↔
      0 < LinearMap.det (fderiv ℝ f y).toLinearMap := by
  rw [← Skein.Closure.differential_eq_fderiv]
  exact preservesOrientation_self_iff_det_pos _ _

/-- The affine-in-the-fibre map with a given frame along the axis. -/
def frameTube (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  axisPoint (y 0) + y 1 • (γ (y 0)).1 + y 2 • (γ (y 0)).2

/-- The linear map with the given two transverse columns. -/
def frameMap₂ (a : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (axisPoint 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight a.1 +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight a.2

end Port.GraphSplitting
