import Canon.RibbonGraph.Graph

/-!
# The objects carried by the bases of a coupon, with the signs spelled out

The object carried by a base of a coupon of a coloured ribbon graph is the tensor product of the
colours of the attached ribbons or of their duals. Here the rule is written out for each of the
two bases: at the bottom base a ribbon contributes its colour when the attached base is the one
at which the ribbon ends, and at the top base when it is the one at which the ribbon starts.

## Main results

* `RibbonGraphB.baseColour_false`: the object of the bottom base of a coupon.
* `RibbonGraphB.baseColour_true`: the object of the top base of a coupon.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object carried by the bottom base of a coupon: a ribbon attached by the base at which it
ends contributes its colour, and another ribbon the dual of its colour. -/
theorem baseColour_false (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) :
    Γ.baseColour col c false = tensorList ((Γ.legs c false).map fun b =>
      if b.2 == Γ.dir b.1 then col b.1 else (col b.1)ᘁ) :=
  congrArg tensorList (List.map_congr_left fun b _ => by
    unfold legColour upward
    cases b.2 <;> cases Γ.dir b.1 <;> rfl)

/-- The object carried by the top base of a coupon: a ribbon attached by the base at which it
starts contributes its colour, and another ribbon the dual of its colour. -/
theorem baseColour_true (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) :
    Γ.baseColour col c true = tensorList ((Γ.legs c true).map fun b =>
      if b.2 != Γ.dir b.1 then col b.1 else (col b.1)ᘁ) :=
  congrArg tensorList (List.map_congr_left fun b _ => by
    unfold legColour upward
    cases b.2 <;> cases Γ.dir b.1 <;> rfl)

end RibbonGraphB
