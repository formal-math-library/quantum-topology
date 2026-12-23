/-
The colours of coupons of the proofs are the labels of coupons of ribbon graphs.
-/
import Canon.Lemmas.RibbonGraph.Examples
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph
import Canon.RibbonGraph.CouponLabel

/-!
# Colours of coupons

`Canon.CouponColour C s t` is the type of the colours of a coupon with the signed colours `s` below
and `t` above, and `RibbonGraphB.CouponLabel Γ col c` the type of the labels of the coupon `c` of a
ribbon graph `Γ` whose ribbons have the colours `col`.  Both consist of the morphisms from the
product of the objects of the ends below to the product of those above; the first product ends in a
unit object and the second does not.

## Main definitions and results

* `Published3.Links.CouponColour.couponEquiv`: the colours and the labels of a coupon correspond, by
  composition with the unitors of the two products.
* `Published3.Links.CouponColour.exists_ends_eq`: all rows of ends occur at a coupon.
-/

universe v u w

open CategoryTheory MonoidalCategory

namespace Published3.Links.CouponColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of the objects of a row and their product with a unit object at its end. -/
def productIso {κ : Type w} (f : κ → C) :
    ∀ s : List κ, RibbonGraphB.tensorList (s.map f) ≅ Canon.tensorList f s
  | [] => Iso.refl _
  | [a] => (ρ_ (f a)).symm
  | a :: b :: s => whiskerLeftIso (f a) (productIso f (b :: s))

variable [RightRigidCategory C] (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons)

/-- The ends below a coupon of a coloured ribbon graph: the colours of the ribbons attached to its
bottom base, each with the sign that says whether the ribbon is directed upwards there. -/
def endsBelow : List (Canon.TangleEnd C) :=
  (Γ.legs c false).map fun b => (col b.1, b.2 == Γ.dir b.1)

/-- The ends above a coupon of a coloured ribbon graph: the colours of the ribbons attached to its
top base, each with the sign that says whether the ribbon is directed upwards there. -/
def endsAbove : List (Canon.TangleEnd C) :=
  (Γ.legs c true).map fun b => (col b.1, b.2 != Γ.dir b.1)

/-- The object of a signed colour, written with a case distinction. -/
theorem endObject_eq_ite (X : C) (d : Bool) :
    Canon.endObject (id : C → C) (X, d) = if d then X else Xᘁ := by
  cases d <;> rfl

/-- The product of the objects of the ends below a coupon. -/
def belowIso :
    RibbonGraphB.tensorList ((Γ.legs c false).map fun b =>
      if b.2 == Γ.dir b.1 then col b.1 else (col b.1)ᘁ) ≅
      Canon.endsObject id (endsBelow Γ col c) :=
  eqToIso (congrArg _ (by simp [endsBelow, endObject_eq_ite])) ≪≫ productIso _ (endsBelow Γ col c)

/-- The product of the objects of the ends above a coupon. -/
def aboveIso :
    RibbonGraphB.tensorList ((Γ.legs c true).map fun b =>
      if b.2 != Γ.dir b.1 then col b.1 else (col b.1)ᘁ) ≅
      Canon.endsObject id (endsAbove Γ col c) :=
  eqToIso (congrArg _ (by simp [endsAbove, endObject_eq_ite])) ≪≫ productIso _ (endsAbove Γ col c)

/-- **The labels of a coupon of a ribbon graph are the colours of a coupon with its ends.** -/
def couponEquiv : RibbonGraphB.CouponLabel Γ col c ≃
    Canon.CouponColour C (endsBelow Γ col c) (endsAbove Γ col c) :=
  (belowIso Γ col c).homCongr (aboveIso Γ col c)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Every pair of rows of ends is the pair of the rows of a coupon: the colours of all coupons are
labels. -/
theorem exists_ends_eq (s t : List (Canon.TangleEnd C)) :
    ∃ (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons),
      endsBelow Γ col c = s ∧ endsAbove Γ col c = t := by
  refine ⟨RibbonGraphB.corolla (fun i => (s.get i).2) fun j => (t.get j).2,
    Fin.append (fun i => (s.get i).1) fun j => (t.get j).1, (0 : Fin 1), ?_, ?_⟩
  · refine Eq.trans ?_ (List.ofFn_get s)
    rw [List.ofFn_eq_map]
    simp only [endsBelow, RibbonGraphB.corolla, List.map_map, Bool.false_eq_true, if_false]
    refine List.map_congr_left fun i _ => ?_
    simp [Fin.append_left]
  · refine Eq.trans ?_ (List.ofFn_get t)
    rw [List.ofFn_eq_map]
    simp only [endsAbove, RibbonGraphB.corolla, List.map_map, if_true]
    refine List.map_congr_left fun j _ => ?_
    simp [Fin.append_right]

end Published3.Links.CouponColour
