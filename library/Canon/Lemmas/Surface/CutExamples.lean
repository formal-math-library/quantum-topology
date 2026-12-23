/-
Model surfaces with boundary used as examples: the closed annulus.
-/
import Canon.Lemmas.Manifold.ProdHalfSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Model surfaces with boundary

Explicit surfaces with boundary, charted over the closed half-plane, which serve as examples and
counterexamples for notions about bordered surfaces.

## Main definitions and results

* `Surface.CutExamples.Annulus`: the closed annulus `circle × [0, 1]` as a compact surface
  charted over the closed half-plane.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.CutExamples

/-- The bijection between the coordinates of `ℝ × [0, ∞)` and the coordinates of the half-plane
that sends the coordinate of the half-line to the coordinate `0`. -/
def annulusCoords : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
  (Equiv.sumComm (Fin 1) (Fin 1)).trans finSumFinEquiv

theorem annulusCoords_inr : annulusCoords (Sum.inr 0) = 0 := rfl

/-- The closed annulus: the product of the circle and the closed interval from `0` to `1`,
charted over the closed half-plane. -/
abbrev Annulus : Type :=
  Manifold.EuclideanProdOverHalfSpace annulusCoords annulusCoords_inr
    (Circle × Set.Icc (0 : ℝ) 1)

/-- The point `(1, 0)` of the closed annulus, on its boundary. -/
def annulusPoint : Annulus :=
  Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _ ((1 : Circle), ⊥)

end Surface.CutExamples
