import Canon.Lemmas.RibbonDiagram.Sweep.TwoSides
import Canon.Lemmas.RibbonDiagram.Sweep.EventsFit

/-!
# The flows of a finished picture have face potentials

A code is planar exactly when each of its integer flows has a rational face potential
(`Diagram.PD.isPlanar_iff_flows_coboundaries`).  This file proves that statement for the crossings
and the arcs of a finished picture of a ribbon diagram, in a form in which the picture occurs only
through its number of crossings `s.crossings.length` and its pairing `s.edge` of the ends of the
crossings: no link diagram has to be built on the picture before the theorems can be used.

## Main results

* `RibbonDiagramB.Reach.flows_coboundaries`: on a finished picture drawn by events that fit,
  every integer flow has a rational face potential, the winding number around the regions.
* `RibbonDiagramB.flows_coboundaries_draw`: the same for the picture of a closed diagram without
  coupons.
-/

universe v u

open CategoryTheory

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- **The flows of a finished picture have face potentials.**  Let `s` be a finished picture
drawn from the empty picture by events that fit.  Every integer function `z` on the ends of the
crossings that changes sign along the arcs and whose four values at each crossing add up to zero
is of the form `z d = g d - g (s.edge d)` for a rational function `g` that takes the same value at
an end `d` and at the end that follows counterclockwise the other end of the arc of `d`. -/
theorem Reach.flows_coboundaries {s : LinkState C} {r : RegionState} (h : Reach ([], s) r)
    (z : Fin s.crossings.length × ZMod 4 → ℤ) (hz : ∀ d, z (s.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin s.crossings.length × ZMod 4 → ℚ,
      (∀ d, g ((s.edge d).1, (s.edge d).2 + 1) = g d) ∧ ∀ d, (z d : ℚ) = g d - g (s.edge d) := by
  obtain ⟨u, hu⟩ := h.exists_region_potential (fun d => (z d : ℚ))
    (fun d => by rw [hz d, Int.cast_neg])
    (fun c => by exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (hc c))
  exact ⟨fun d => u (r.kappa d), fun d => congrArg u (h.kappa_rot_edge d), hu⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The picture of a closed diagram without coupons is drawn from the empty picture by events
that fit. -/
theorem exists_reach_draw
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (hL : NoCoupon L) :
    ∃ r : RegionState, Reach ([], (draw L [] (0, [], fun x => x, [], true)).2) r := by
  obtain ⟨hfit, hdraw⟩ := allFit_events_closed L hL
  exact ⟨_, hdraw ▸ reach_drawAll Reach.init (events L 0) hfit⟩

/-- **The flows of the picture of a closed diagram without coupons have face potentials.**  Let
`s` be the picture drawn by a closed diagram `L` without coupons.  Every integer function `z` on
the ends of the crossings of `s` that changes sign along the arcs and whose four values at each
crossing add up to zero is of the form `z d = g d - g (s.edge d)` for a rational function `g`
that takes the same value at an end `d` and at the end that follows counterclockwise the other
end of the arc of `d`. -/
theorem flows_coboundaries_draw
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (hL : NoCoupon L)
    (z : Fin (draw L [] (0, [], fun x => x, [], true)).2.crossings.length × ZMod 4 → ℤ)
    (hz : ∀ d, z ((draw L [] (0, [], fun x => x, [], true)).2.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin (draw L [] (0, [], fun x => x, [], true)).2.crossings.length × ZMod 4 → ℚ,
      (∀ d, g (((draw L [] (0, [], fun x => x, [], true)).2.edge d).1,
        ((draw L [] (0, [], fun x => x, [], true)).2.edge d).2 + 1) = g d) ∧
      ∀ d, (z d : ℚ) = g d - g ((draw L [] (0, [], fun x => x, [], true)).2.edge d) := by
  obtain ⟨r, hr⟩ := exists_reach_draw L hL
  exact hr.flows_coboundaries z hz hc

end RibbonDiagramB
