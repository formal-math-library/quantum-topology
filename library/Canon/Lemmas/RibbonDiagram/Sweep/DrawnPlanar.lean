import Canon.Lemmas.RibbonDiagram.Sweep.PlanarFlow
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# The picture of a closed diagram is a picture in the plane

The winding numbers of the flows of a finished picture are face potentials, so its crossings and
its arcs satisfy Euler's formula for a picture in the plane
(`RibbonDiagramB.Reach.isPlanarPairing`).  The picture of a closed diagram without coupons is
drawn by events that fit, so it satisfies the formula (`RibbonDiagramB.isPlanarPairing_draw`);
and a closed diagram whose picture is finished with the mark `ok` true has no coupon
(`RibbonDiagramB.isPlanarPairing_draw_of_ok`): this is the form in which
`RibbonDiagramB.linkCode` uses the formula.
-/

universe v u

open CategoryTheory

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- The crossings and the arcs of a finished picture satisfy Euler's formula for a picture in the
plane: the winding numbers of the flows are face potentials. -/
theorem Reach.isPlanarPairing {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d) :
    Diagram.IsPlanarPairing s.edge :=
  ⟨h₁, Diagram.faceCount_eq_of_flows s.edge h₁ h₂ h.flows_coboundaries⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The crossings and the arcs of the picture of a closed diagram without coupons satisfy Euler's
formula for a picture in the plane: the arcs join the ends of the crossings in pairs, and each
connected piece cuts out two more faces than it has crossings. -/
theorem isPlanarPairing_draw
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (hL : NoCoupon L) :
    Diagram.IsPlanarPairing (draw L [] (0, [], fun x => x, [], true)).2.edge := by
  obtain ⟨r, hr⟩ := exists_reach_draw L hL
  obtain ⟨h₁, h₂, -⟩ := edge_pairs (paired_draw_closed L hL).1
  exact hr.isPlanarPairing h₁ h₂

/-- **The picture of a closed diagram is a picture in the plane.**  If the picture of a closed
diagram is finished with the mark `ok` true, so that no coupon was met, its crossings and its
arcs satisfy Euler's formula for a picture in the plane. -/
theorem isPlanarPairing_draw_of_ok
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hok : (draw L [] (0, [], fun x => x, [], true)).2.ok = true) :
    Diagram.IsPlanarPairing (draw L [] (0, [], fun x => x, [], true)).2.edge := by
  refine isPlanarPairing_draw L ?_
  by_contra hL
  rw [draw_ok_of_coupon L hL] at hok
  exact absurd hok (by simp)

end RibbonDiagramB
