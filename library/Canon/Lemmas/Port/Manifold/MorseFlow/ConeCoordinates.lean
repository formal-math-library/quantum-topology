import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Space off a ray as a line times the plane

Space minus the closed ray through the last basis vector is diffeomorphic to `ℝ × ℝ²`, by the
logarithm of the length and the stereographic projection of the direction. A diffeomorphism of
the plane with compact support and a compactly supported shift of the logarithm of the length
give a diffeomorphism of punctured space commuting with the dilations.

## Main definitions

* `Cone.coneMap`, `Cone.coneCoord`: the parametrisation and the coordinates;
* `Cone.offRay`: space off the ray;
* `Cone.rayExtend`: the map given by a map of the plane and a shift, fixed on the ray.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Port.Cone

/-- The last two coordinates. -/
def planeProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z 1, z 2]
      map_add' := fun z w => by ext l; fin_cases l <;> simp
      map_smul' := fun c z => by ext l; fin_cases l <;> simp }

/-- A height and a point of the plane as a point of space. -/
def join : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q.1, q.2 0, q.2 1]
      map_add' := fun z w => by ext l; fin_cases l <;> simp
      map_smul' := fun c z => by ext l; fin_cases l <;> simp }

/-- The plane coordinates of a point. -/
@[simp]
theorem planeProj_apply (z : EuclideanSpace ℝ (Fin 3)) : planeProj z = !₂[z 1, z 2] := rfl

/-- The coordinates of a joined point. -/
@[simp]
theorem join_apply (q : ℝ × EuclideanSpace ℝ (Fin 2)) : join q = !₂[q.1, q.2 0, q.2 1] := rfl

/-- A point is its height joined with its plane coordinates. -/
theorem join_planeProj (z : EuclideanSpace ℝ (Fin 3)) : join (z 0, planeProj z) = z := by
  ext l; fin_cases l <;> simp

/-- The plane coordinates of a joined point. -/
theorem planeProj_join (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : planeProj (join (t, p)) = p := by
  ext l; fin_cases l <;> simp

/-- Space off the closed ray through the last basis vector. -/
def offRay : Set (EuclideanSpace ℝ (Fin 3)) := {y | y 2 < ‖y‖}

/-- The parametrisation: the direction with the given stereographic projection, at the length
whose logarithm is the given height. -/
def coneMap (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (exp (z 0) / (1 + z 1 ^ 2 + z 2 ^ 2)) • !₂[2 * z 1, 2 * z 2, z 1 ^ 2 + z 2 ^ 2 - 1]

/-- The coordinates: the logarithm of the length and the projection of the direction. -/
def coneCoord (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[log ‖y‖, y 0 / (‖y‖ - y 2), y 1 / (‖y‖ - y 2)]

/-- A map of the plane and a shift of the height as a map of space. -/
def shear (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  join (z 0 + f (planeProj z), g (planeProj z))

end Port.Cone
