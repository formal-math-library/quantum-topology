/-
The order of contact of a ribbon with the coupon to which it is attached, under deformations of
space.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.Points
import Canon.Lemmas.RibbonGraph.SmoothJointsImage

/-!
# Smooth joints of ribbons and coupons are kept by deformations of space

A ribbon continues its coupon smoothly when a curve with a nonzero velocity, two times continuously
differentiable, leads from the coupon into the ribbon (`FurtherNotions.SmoothJoints.HasSmoothJoints`).
The isotopies that deform space neither make nor destroy such curves; an isotopy that deforms the
diagram alone may do both.

## Main results

* `FurtherNotions.SmoothJoints.hasSmoothJoints_iff_of_isIsotopy`: a deformation of space that carries one
  diagram to another keeps smooth joints.
* `FurtherNotions.SmoothJoints.hasSmoothJoints_iff_of_eqvGen`: so does a succession of such deformations.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram FurtherNotions.CouponTurn

universe v u

namespace FurtherNotions.SmoothJoints

variable {C : Type u} [Category.{v} C]

/-- Whether ribbons continue coupons does not depend on the parameters of the coupons. -/
theorem hasSmoothJoints_forgetParameters (T : Figure C) :
    HasSmoothJoints (forgetParameters T) ↔ HasSmoothJoints T := by
  rw [HasSmoothJoints, iUnion_range_forgetParameters]
  rfl

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C} {D E : Diagram A B}

/-- A deformation of space that carries one diagram to another keeps smooth joints, and creates
none. -/
theorem hasSmoothJoints_iff_of_isIsotopy {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : D.IsIsotopy H E) :
    HasSmoothJoints D.figure ↔ HasSmoothJoints E.figure := by
  obtain ⟨hinj, E', hE'⟩ := h.2.2.2.1 1 (right_mem_Icc.2 zero_le_one)
  rw [hasSmoothJoints_iff_of_figure_eq_map (h.1.comp (contDiff_const.prodMk contDiff_id)) hinj hE',
    ← hasSmoothJoints_forgetParameters E.figure, h.2.2.2.2, ← hE', hasSmoothJoints_forgetParameters]

/-- Two diagrams joined by deformations of space in succession both have ribbons that continue their
coupons, or neither has. -/
theorem hasSmoothJoints_iff_of_eqvGen
    (h : Relation.EqvGen (fun F G : Diagram A B => ∃ H, F.IsIsotopy H G) D E) :
    HasSmoothJoints D.figure ↔ HasSmoothJoints E.figure := by
  induction h with
  | rel _ _ h => exact hasSmoothJoints_iff_of_isIsotopy h.choose_spec
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end FurtherNotions.SmoothJoints
