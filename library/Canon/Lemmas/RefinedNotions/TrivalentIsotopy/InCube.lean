/-
Signed trivalent tangles in the cube.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Drawn
import Canon.Lemmas.RibbonDiagram.DrawnParts
import Mathlib.Order.Interval.Set.Defs

/-!
# Signed trivalent tangles in the cube

A signed trivalent tangle in the cube is a ribbon graph all of whose coupons are vertices: they have
one ribbon below and two ribbons above.

## Main definition

* `RefinedNotions.TrivalentIsotopy.IsNumberedTangle`: the signed trivalent tangles in the cube whose
  vertices and closed components are numbered.
-/

open CategoryTheory RibbonGraphB RibbonGraphB.Diagram Set

namespace RefinedNotions.TrivalentIsotopy

/-- A vertex as a coupon in the cube: the rows of the ends of its edges, and its colour. -/
def Vertex.couponRow (v : Vertex) : List (Label × Bool) × List (Label × Bool) × Arrow Label :=
  (v.bot, v.top, Arrow.mk (X := Label.edge) (Y := Label.edge) v.coupon.hom)

/-- A coloured ribbon graph is a **signed trivalent tangle**: its coupons are vertices with the
numbers `0, …, n - 1`, and its closed components have the colours of the numbers `0, …, m - 1`. -/
structure IsNumberedTangle {Γ : RibbonGraphB} (x : Γ.Colouring Label) : Prop where
  vertex : ∃ v : Fin Γ.coupons → Vertex,
    (∀ c, ((Γ.legs c false).map fun b => (x.ribbon b.1, Γ.upward b true),
      (Γ.legs c true).map fun b => (x.ribbon b.1, Γ.upward b false), Arrow.mk (x.coupon c)) =
        (v c).couponRow) ∧ range (fun c => (v c).number) = Iio Γ.coupons
  loop : ∃ m, BijOn x.ribbon {r | Γ.annular r = true} (Label.loop '' Iio m)

end RefinedNotions.TrivalentIsotopy
