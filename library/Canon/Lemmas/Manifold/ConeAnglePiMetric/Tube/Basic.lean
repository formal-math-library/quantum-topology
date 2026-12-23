/-
The canonical cone-angle term around a closed submanifold of codimension two of a Euclidean space.
-/
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Circle
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.ZeroSet
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The cone term of a tube

Let `S` be a closed subset of a Euclidean space `E` that is locally the regular zero set of a map
into `ℂ`.  Near `S` every point `x` has one nearest point `y` in `S`, and with the orthogonal
projection `P` onto the normal space at `y` the form `|P v|² / |x - y|`, cut off away from `S`,
is what has to be added to the inner product to give a metric of cone angle `π` along `S`.  It
depends on the set `S` only, so it is natural for isometries and local in `S`.

## Main definitions

* `Manifold.ConeTube.coneTerm S ε`: the cone term of the tube of radius `ε`.
* `Manifold.ConeTube.coneForm S ε`: the inner product with the cone term added.
* `Manifold.ConeTube.IsTubePoint S x`: the point of `S` nearest to `x` is unique and depends
  smoothly on the point.
* `Manifold.ConeTube.HasTube S ε`: every point within the distance `ε` of `S` is a tube point.
-/

open Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.ConeTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The span of the velocities at `y` of the curves in `S`. -/
def tangentSpan (S : Set E) (y : E) : Submodule ℝ E :=
  Submodule.span ℝ {v | ∃ γ : ℝ → E, γ 0 = y ∧ HasDerivAt γ v 0 ∧ ∀ᶠ r in 𝓝 0, γ r ∈ S}

/-- The orthogonal projection onto the normal space of `S` at `y`. -/
def normalProj (S : Set E) (y : E) : E →L[ℝ] E := (tangentSpan S y)ᗮ.starProjection

/-- A point of `S` nearest to `x`. -/
def nearest (S : Set E) (x : E) : E :=
  Classical.epsilon fun y => y ∈ S ∧ dist x y = infDist x S

/-- The weight `1` up to the distance `ε / 2` and `0` from the distance `3 ε / 4` on. -/
def tubeWeight (ε d : ℝ) : ℝ := Real.smoothTransition (3 - 4 * d / ε)

/-- The cone term of the tube of radius `ε` around `S`. -/
def coneTerm (S : Set E) (ε : ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (tubeWeight ε (infDist x S) / infDist x S) •
    (dotForm E).bilinearComp (normalProj S (nearest S x)) (normalProj S (nearest S x))

/-- The inner product with the cone term added. -/
def coneForm (S : Set E) (ε : ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  dotForm E + coneTerm S ε x

/-- The point of `S` nearest to `x` is unique and depends smoothly on the point near `x`. -/
def IsTubePoint (S : Set E) (x : E) : Prop :=
  (∀ y ∈ S, ∀ y' ∈ S, dist x y = infDist x S → dist x y' = infDist x S → y = y') ∧
    ContDiffAt ℝ ∞ (nearest S) x

/-- Every point at a distance less than `ε` from `S` is a tube point. -/
def HasTube (S : Set E) (ε : ℝ) : Prop := 0 < ε ∧ ∀ x, infDist x S < ε → IsTubePoint S x

end Manifold.ConeTube
