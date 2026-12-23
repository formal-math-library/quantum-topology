/-
Coupons whose legs continue them smoothly.
-/
import Canon.Lemmas.Tangle.ReverseArcs
import Canon.RibbonGraph.Diagram

/-!
# Coupons whose legs continue them smoothly

A leg of a coupon touches the square to first order only.  Here are the diagrams in which legs begin
on straight lines of a smooth continuation of the square.

## Main definitions

* `RibbonGraphB.Diagram.HasSmoothLegs D c x`: the coupon `c` has such legs, at the points `x` of its
  bases.
* `RibbonGraphB.Diagram.HasSmoothCoupons D`: all coupons have such legs, at the quarters of their
  bases.
-/

open CategoryTheory MonoidalCategory Set TangleB
open scoped ContDiff

universe v u

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B)

/-- The legs of the coupon `c` begin on straight lines of a smooth continuation of its square, at
the points `x` of its bases. -/
structure HasSmoothLegs (c : Fin D.graph.coupons)
    (x : ∀ top, Fin (D.graph.legs c top).length → ℝ) : Prop where
  strictMono (top : Bool) : StrictMono (x top)
  mem (top : Bool) (i : Fin (D.graph.legs c top).length) : x top i ∈ Ioo (0 : ℝ) 1
  exists_extension : ∃ κ : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ κ ∧ EqOn κ (D.plaque c) unitSquare ∧
    ∀ top i, ∃ m > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t ∈ Icc 0 ε,
      D.strand ((D.graph.legs c top).get i).1 (revParam ((D.graph.legs c top).get i).2 t) =
        κ (x top i, level top + outward top * (m * t))

/-- The legs of all coupons continue them smoothly, at the quarters of their bases. -/
def HasSmoothCoupons : Prop :=
  ∀ c, ∃ x, D.HasSmoothLegs c x ∧ ∀ top i, x top i = 1 / 4 ∨ x top i = 3 / 4

end RibbonGraphB.Diagram
