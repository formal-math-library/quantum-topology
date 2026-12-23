/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.RotationSymmetry
import Canon.Lemmas.Diagram.RotationQuotient
import Canon.Lemmas.Knot.RotationSymmetryLift

/-!
# The diagram of the quotient link is the power of the diagram

The projection of the quotient of a rotation invariant link is, as a set of points of the plane,
the image of the projection of the link under `z ↦ z ^ p`, and neither meets the origin.

## Main results

* `StandardForms.PeriodicCongruence.iUnion_range_quotientDiagram`: the image.
* `StandardForms.PeriodicCongruence.projection_ne_zero`: the diagram avoids the origin.
-/

open scoped Manifold
open Diagram Knot

namespace StandardForms.PeriodicCongruence

/-- The points of a projection are the projected points of the link. -/
theorem iUnion_range_eq_image {n : ℕ} {D : PlaneDiagram n}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) :
    (⋃ i, Set.range (D i)) = vertProj '' L.carrier := by
  rw [Link.carrier, Set.image_iUnion]
  refine Set.iUnion_congr fun i => ?_
  rw [← Set.range_comp]
  exact congrArg Set.range (funext (hD.1 i))

/-- The projection of the quotient is the image of the projection under `z ↦ z ^ p`. -/
theorem iUnion_range_quotientDiagram {n m p : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hq : L.IsRotationQuotient p L')
    {D : PlaneDiagram n} (hD : D.IsProjectionOf L) {D' : PlaneDiagram m}
    (hD' : D'.IsProjectionOf L') :
    (⋃ j, Set.range (D' j)) = (fun x => Complex.orthonormalBasisOneI.repr
        (Complex.orthonormalBasisOneI.repr.symm x ^ p)) '' ⋃ i, Set.range (D i) := by
  rw [iUnion_range_eq_image hD', iUnion_range_eq_image hD, hq.2.1, Set.image_image,
    Set.image_image]
  refine Set.image_congr fun x _ => ?_
  rw [axisPower_eq_axisPow, vertProj_eq_repr_horiz, horiz_axisPow, vertProj_eq_repr_horiz,
    LinearIsometryEquiv.symm_apply_apply]

/-- The projection of a rotation invariant link avoids the origin. -/
theorem projection_ne_zero {n p : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsRotationInvariant p) {D : PlaneDiagram n} (hD : D.IsProjectionOf L) (i : Fin n)
    (t : ℝ) : D i t ≠ 0 := by
  intro e
  rw [hD.1] at e
  exact hL.2.1 i t ⟨by simpa [vertProj] using congrArg (fun v => v 0) e,
    by simpa [vertProj] using congrArg (fun v => v 1) e⟩

end StandardForms.PeriodicCongruence
