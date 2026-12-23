/-
Smooth bicollars of hypersurfaces that bound a region.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A bicollar bounding a region

A closed hypersurface `E` of a manifold `M` is given by a bicollar `C : E × ℝ → M`, the hypersurface
being the level `0`.  A region bounded by it lies on the side of the negative levels.

## Main definition

* `Manifold.IsBicollarBounding J I C V`: the map `C` is a smooth bicollar bounding the open region
  `V` on its negative side.
-/

open scoped Manifold ContDiff
open Set Function

namespace Manifold

variable {EE HE EM HM : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (J : ModelWithCorners ℝ EE HE) (I : ModelWithCorners ℝ EM HM)
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The map `C : E × ℝ → M` is a **smooth bicollar** of a hypersurface, placed in `M` by
`p ↦ C (p, 0)`, that **bounds the open region `V` on its negative side**: `C` is an injective
local diffeomorphism, the frontier of `V` is the hypersurface `C (E × {0})`, and a point of the
collar lies in `V` exactly when its level is negative.

See more: standard textbooks
Convention: a bicollar is parametrised by the whole line, and the bounded region is taken on the side of the negative levels; the other side is that of the reversed bicollar. -/
def IsBicollarBounding (C : E × ℝ → M) (V : Set M) : Prop :=
  IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ C ∧ Injective C ∧ IsOpen V ∧
    frontier V = C '' (univ ×ˢ {0}) ∧ ∀ p t, C (p, t) ∈ V ↔ t < 0

end Manifold
