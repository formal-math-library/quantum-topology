/-
Planar pictures of rows of coupons with ribbons passing between them.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Lemmas.RibbonGraph.Tail.Legs

/-!
# Row pictures

A row picture is a figure in the plane of first coordinate `1 / 2`, framed by the first
coordinate direction: a row of upright rectangular coupons between two common heights, with
ribbons that rise or fall without turning back, some passing between the coupons and the others
attached to their bases. Row pictures of one shape that are ordered in the same way form a convex
set, so one can be moved into another along straight lines.

## Main definitions

* `RibbonGraphB.CouponBlock`: the shape of one coupon of a row.
* `RibbonGraphB.RowPicture`: the positions of a row picture, as functions of the height.
* `RibbonGraphB.RowPicture.IsOrdered`: at each height the positions follow each other.
* `RibbonGraphB.RowPicture.figure`: the figure of a row picture.
* `RibbonGraphB.Diagram.IsRowWindow`: a diagram is a row picture over an interval of heights.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open RibbonDiagramB (signedObj)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The figure over the heights in `I` of a ribbon in the plane of first coordinate `1 / 2` that
runs over the second coordinate `f h` at the height `h`, framed by the first coordinate direction,
with the colour and direction of `a`. -/
def planarFigure (I : Set ℝ) (f : ℝ → ℝ) (a : C × Bool) : Figure C :=
  curveFigureOn I (fun h => (1 / 2, f h, h)) (fun _ => (1, 0, 0)) (outward a.2) a.1

variable (C) in
/-- The shape of one coupon of a row: the signed colours of the ribbons that pass just left of
it, of its legs below and above it, from the left, and its colour. -/
structure CouponBlock where
  /-- The ribbons that pass on the left of the coupon, after the coupon before it. -/
  through : List (C × Bool)
  /-- The legs of the bottom base. -/
  below : List (C × Bool)
  /-- The legs of the top base. -/
  above : List (C × Bool)
  /-- The colour of the coupon. -/
  coupon : tensorList (below.map signedObj) ⟶ tensorList (above.map signedObj)

variable {m : ℕ}

/-- The positions of a row picture of the shape `L`: the two edges of every coupon, and the second
coordinate of every ribbon at each height. -/
structure RowPicture (L : Fin m → CouponBlock C) where
  /-- The left edges of the coupons. -/
  left : Fin m → ℝ
  /-- The right edges of the coupons. -/
  right : Fin m → ℝ
  /-- The ribbons that pass the coupons. -/
  through : ∀ k, Fin (L k).through.length → ℝ → ℝ
  /-- The legs of the bottom bases. -/
  below : ∀ k, Fin (L k).below.length → ℝ → ℝ
  /-- The legs of the top bases. -/
  above : ∀ k, Fin (L k).above.length → ℝ → ℝ

namespace RowPicture

variable {L : Fin m → CouponBlock C}

/-- The things of a row picture that have a position: ribbons that pass, legs and edges. -/
inductive Slot (L : Fin m → CouponBlock C)
  /-- A ribbon that passes on the left of a coupon. -/
  | through (k : Fin m) (i : Fin (L k).through.length)
  /-- A leg of a bottom base. -/
  | below (k : Fin m) (i : Fin (L k).below.length)
  /-- A leg of a top base. -/
  | above (k : Fin m) (i : Fin (L k).above.length)
  /-- The left edge, or with `true` the right edge, of a coupon. -/
  | edge (k : Fin m) (right : Bool)

/-- The slots of the block `k` with those in `mid` behind the ribbons that pass it. -/
def blockSlots (mid : Fin m → List (Slot L)) (k : Fin m) : List (Slot L) :=
  List.ofFn (Slot.through k) ++ mid k

/-- The slots met below the coupons, from the left. -/
def lowSlots (L : Fin m → CouponBlock C) : List (Slot L) :=
  (List.finRange m).flatMap (blockSlots fun k => List.ofFn (Slot.below k))

/-- The slots met at the heights of the coupons, from the left. -/
def midSlots (L : Fin m → CouponBlock C) : List (Slot L) :=
  (List.finRange m).flatMap (blockSlots fun k => [Slot.edge k false, Slot.edge k true])

/-- The slots met above the coupons, from the left. -/
def highSlots (L : Fin m → CouponBlock C) : List (Slot L) :=
  (List.finRange m).flatMap (blockSlots fun k => List.ofFn (Slot.above k))

/-- The slots met at the height of the bottom bases, from the left. -/
def bottomSlots (L : Fin m → CouponBlock C) : List (Slot L) :=
  (List.finRange m).flatMap
    (blockSlots fun k => [Slot.edge k false] ++ List.ofFn (Slot.below k) ++ [Slot.edge k true])

/-- The slots met at the height of the top bases, from the left. -/
def topSlots (L : Fin m → CouponBlock C) : List (Slot L) :=
  (List.finRange m).flatMap
    (blockSlots fun k => [Slot.edge k false] ++ List.ofFn (Slot.above k) ++ [Slot.edge k true])

variable (P : RowPicture L)

/-- The position of a slot at a height. -/
def position : Slot L → ℝ → ℝ
  | .through k i => P.through k i
  | .below k i => P.below k i
  | .above k i => P.above k i
  | .edge k right => fun _ => if right then P.right k else P.left k

/-- The slots `l` follow each other between `0` and `1` at the height `h`. -/
def IsIncreasing (l : List (Slot L)) (h : ℝ) : Prop :=
  (0 :: l.map (fun s => P.position s h) ++ [1]).Pairwise (· < ·)

/-- The row picture is ordered over the heights from `lo` to `hi`, with bases at `bot` and
`top`: the positions are smooth, and at each height the slots that are met there follow each
other from the left. -/
structure IsOrdered (lo bot top hi : ℝ) : Prop where
  lo_lt : lo < bot
  bot_lt : bot < top
  top_lt : top < hi
  contDiff : ∀ s, ContDiff ℝ ∞ (P.position s)
  low : ∀ h ∈ Icc lo bot, P.IsIncreasing (lowSlots L) h
  mid : ∀ h ∈ Icc bot top, P.IsIncreasing (midSlots L) h
  high : ∀ h ∈ Icc top hi, P.IsIncreasing (highSlots L) h
  bottom : P.IsIncreasing (bottomSlots L) bot
  top_base : P.IsIncreasing (topSlots L) top

/-- The square of the coupon `k` between the heights `bot` and `top`. -/
def square (bot top : ℝ) (k : Fin m) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, P.left k + (P.right k - P.left k) * q.1, bot + (top - bot) * q.2)

/-- The figure of a row picture over the heights from `lo` to `hi`, with the bases of the coupons
at `bot` and `top`. -/
def figure (lo bot top hi : ℝ) : Figure C :=
  ({z | (∃ k i, z ∈ (planarFigure (Icc lo hi) (P.through k i) ((L k).through.get i)).1) ∨
      (∃ k i, z ∈ (planarFigure (Icc lo bot) (P.below k i) ((L k).below.get i)).1) ∨
      ∃ k i, z ∈ (planarFigure (Icc top hi) (P.above k i) ((L k).above.get i)).1},
    range fun k => (unitSquare.domRestrict (P.square bot top k), Arrow.mk (L k).coupon))

end RowPicture

namespace Diagram

variable {A B : Boundary C}

/-- The colour of the ribbon of a leg, and whether it points upwards at the coupon. -/
def legLabel (D : Diagram A B) (ℓ : D.graph.Leg) : C × Bool :=
  (D.colouring.ribbon (D.graph.legEnd ℓ).1, D.graph.upward (D.graph.legEnd ℓ) (!ℓ.top))

/-- Over the heights from `lo` to `hi` the diagram is the row picture `P`, and all its coupons
are in it. -/
def IsRowWindow (D : Diagram A B) {L : Fin m → CouponBlock C} (P : RowPicture L)
    (lo bot top hi : ℝ) : Prop :=
  (∀ z, (z ∈ D.figure.1 ∧ z.1.2.2 ∈ Icc lo hi) ↔ z ∈ (P.figure lo bot top hi).1) ∧
    D.figure.2 = (P.figure lo bot top hi).2

end Diagram

end RibbonGraphB

end
