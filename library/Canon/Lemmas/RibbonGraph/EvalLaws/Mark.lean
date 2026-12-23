/-
Marks of a ribbon diagram: coupons coloured by an identity, with one ribbon attached to each
base, and the diagram from which a mark has been erased.
-/
import Canon.RibbonGraph.Diagram

/-!
# Marks of a ribbon diagram and their erasure

A mark is a coupon coloured by an identity, with one ribbon attached to its bottom base and one
to its top base, of the same colour and running the same way. Erasing a mark removes its square
and joins the two ribbons by the chord of the square between the two points of attachment. The
erasure is described by the figures of the two diagrams, so it does not depend on how ribbons
and coupons are numbered and parametrised.

## Main definitions

* `RibbonGraphB.chord`: the chord of the unit square from a point of the bottom base to a point
  of the top base.
* `RibbonGraphB.Diagram.IsMark`: a coupon is a mark.
* `RibbonGraphB.Diagram.IsErasure`: a diagram is another diagram with a mark erased.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

namespace RibbonGraphB

/-- The chord of the unit square from the point `(x₀, 0)` of the bottom base to the point
`(x₁, 1)` of the top base, parametrised by the second coordinate. -/
def chord (x₀ x₁ q : ℝ) : ℝ × ℝ :=
  (x₀ + q * (x₁ - x₀), q)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The coupon `c` of the diagram `W` is a mark with feet at `x₀` and `x₁`, two numbers
strictly between `0` and `1`: one base of a ribbon is attached to its bottom base, at the point
with first coordinate `x₀`, and one to its top base, at the point with first coordinate `x₁`;
the two ribbons have the same colour and pass the coupon in the same direction, and the coupon
is coloured by an identity. -/
structure IsMark (W : Diagram A B) (c : Fin W.graph.coupons) (x₀ x₁ : ℝ) : Prop where
  mem₀ : x₀ ∈ Ioo (0 : ℝ) 1
  mem₁ : x₁ ∈ Ioo (0 : ℝ) 1
  exists_legs : ∃ b t : Fin W.graph.ribbons × Bool,
    W.graph.legs c false = [b] ∧ W.graph.legs c true = [t] ∧
    W.strand b.1 (level b.2) = W.plaque c (x₀, 0) ∧
    W.strand t.1 (level t.2) = W.plaque c (x₁, 1) ∧
    W.colouring.ribbon b.1 = W.colouring.ribbon t.1 ∧
    W.graph.upward b true = W.graph.upward t false
  identity : ∃ Z : C, Arrow.mk (W.colouring.coupon c) = Arrow.mk (𝟙 Z)

/-- The diagram `Y` is the diagram `W` with the mark `c` erased: the square of the mark is
removed, and the chord of the square between the two feet of the mark is a piece of a ribbon of
`Y`, whose framing is on the front side of the square.

In terms of figures: the coupons of `Y` are those of `W` other than `c`; the ribbons of `W` are
those of `Y` without the interior of the chord; every point of the chord is a point of a ribbon
of `Y`, and there the framing vectors of `Y` are on the front side of the square. -/
structure IsErasure (W : Diagram A B) (c : Fin W.graph.coupons) (x₀ x₁ : ℝ)
    (Y : Diagram A B) : Prop where
  mark : W.IsMark c x₀ x₁
  coupons : Y.figure.2 =
    W.figure.2 \ {(unitSquare.domRestrict (W.plaque c), Arrow.mk (W.colouring.coupon c))}
  ribbons : W.figure.1 =
    {z ∈ Y.figure.1 | z.1 ∉ (fun q => W.plaque c (chord x₀ x₁ q)) '' Ioo 0 1}
  chord_mem : ∀ q ∈ Ioo (0 : ℝ) 1, ∃ z ∈ Y.figure.1, z.1 = W.plaque c (chord x₀ x₁ q)
  front : ∀ z ∈ Y.figure.1, ∀ q ∈ Icc (0 : ℝ) 1, z.1 = W.plaque c (chord x₀ x₁ q) →
    0 < det3 (fderiv ℝ (W.plaque c) (chord x₀ x₁ q) (1, 0))
      (fderiv ℝ (W.plaque c) (chord x₀ x₁ q) (0, 1)) z.2.2.1

end Diagram

end RibbonGraphB
