/-
The determinant of two vectors of the coordinate plane as an area form.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Reidemeister.Smooth.AreaForm

/-!
# The determinant as an area form

The determinant `Diagram.planeDet` of two vectors of the coordinate plane is a continuous
bilinear form, `Reidemeister.Smooth.planeDetL`, and an area form in the sense of
`Reidemeister.Smooth.IsAreaForm`.  So the local analysis of the events of a moving curve in a
plane with an area form applies to the coordinate plane with its determinant.
-/

open Diagram (planeDet)

namespace Reidemeister.Smooth

/-- The determinant of two vectors of the coordinate plane, as a continuous bilinear form. -/
noncomputable def planeDetL :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.proj (1 : Fin 2)) -
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.proj (0 : Fin 2))

/-- The bilinear form `planeDetL` is the determinant. -/
@[simp]
theorem planeDetL_apply (u v : EuclideanSpace ℝ (Fin 2)) : planeDetL u v = planeDet u v := by
  simp [planeDetL, planeDet]

/-- The determinant is an area form on the coordinate plane. -/
theorem isAreaForm_planeDetL : IsAreaForm planeDetL where
  finrank_eq := by simp
  self u := by simp [planeDet, mul_comm]
  exists_ne := ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, by simp [planeDet]⟩

end Reidemeister.Smooth
