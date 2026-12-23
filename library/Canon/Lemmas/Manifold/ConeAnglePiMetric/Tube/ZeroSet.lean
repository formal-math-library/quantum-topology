/-
Subsets of a Euclidean space which are locally regular zero sets of maps into the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Regular zero sets

## Main definition

* `Manifold.ConeTube.IsRegularZeroSet S`: `S` is locally a regular zero set of a map into `ℂ`.
-/

open scoped ContDiff

namespace Manifold.ConeTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Near each of its points `S` is the zero set of a smooth map into `ℂ` with surjective
differential at the point. -/
def IsRegularZeroSet (S : Set E) : Prop :=
  ∀ p ∈ S, ∃ (U : Set E) (F : E → ℂ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
    (∀ x ∈ U, x ∈ S ↔ F x = 0) ∧ Function.Surjective (fderiv ℝ F p)

end Manifold.ConeTube
