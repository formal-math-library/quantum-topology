import Canon.Lemmas.RibbonDiagram.Sweep.Planar
import Canon.Lemmas.RibbonDiagram.LinkCode

/-!
# A closed diagram without coupons draws a link diagram

The picture of a closed diagram without coupons is drawn by events that fit, so its crossings and
arcs satisfy Euler's formula for a picture in the plane (`RibbonDiagramB.isPlanarPairing_draw` in
`Canon/Lemmas/RibbonDiagram/Sweep/DrawnPlanar.lean`).  With the pairing of the ends of the arcs
this gives the link diagram of the picture: `RibbonDiagramB.LinkPicture.linkCode_isSome_iff`, a
closed diagram draws a link diagram exactly when it has no coupon.
-/

universe v u

open CategoryTheory

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace LinkPicture

/-- A closed diagram draws a link diagram exactly when it has no coupon: in the picture of a
closed diagram without coupons the arcs join the ends of the crossings in pairs, compatibly with
the directions, and cut out the number of faces of a picture in the plane. -/
theorem linkCode_isSome_iff
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    (linkCode L).isSome = true ↔ NoCoupon L :=
  ⟨noCoupon_of_linkCode_isSome L, linkCode_isSome_of_noCoupon L⟩

end LinkPicture

end RibbonDiagramB
