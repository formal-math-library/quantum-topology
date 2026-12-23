import Canon.Bridge.Proofs.CGP.GraphLabelling
import Canon.Lemmas.RibbonGraph.BaseColour
import Canon.RibbonGraph.CouponLabel

/-!
# Labels of the coupons of a ribbon graph: the two definitions agree

A coupon of a coloured ribbon graph is labelled by a morphism between the products of the signed
colours at its two bases. The definition `RibbonGraphB.CouponLabel` gives the morphisms for a coupon
of a given graph; `Canon.CouponLabel` gives a morphism together with the two rows of ends between
which it runs. The labels of a coupon in the first sense are the labels in the second sense whose
ends are the ends of the coupon.

## Main results

* `SharedLemmasB.CouponLabel.homEquiv`: the labels of a coupon are the morphisms that may colour a
  coupon with its ends.
* `SharedLemmasB.CouponLabel.labelEquiv`: they are the labels of the second kind with its ends.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace SharedLemmasB.CouponLabel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphisms that may colour a coupon with given ends are the labels with these ends. -/
def sidesEquiv (s t : List (Canon.TangleEnd C)) :
    Canon.CouponColour C s t ≃
      {a : Canon.CouponLabel C (Canon.CouponColour C) // a.bottom = s ∧ a.top = t} where
  toFun f := ⟨⟨s, t, f⟩, rfl, rfl⟩
  invFun a := cast (by rw [a.2.1, a.2.2]) a.1.box
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨s', t', f⟩, h, h'⟩
    change s' = s at h
    change t' = t at h'
    subst h h'
    rfl

variable (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons)

/-- The labels of a coupon are the morphisms that may colour a coupon with the same ends: the two
products of a row of ends differ by a final unit. -/
def homEquiv :
    Γ.CouponLabel col c ≃ Canon.CouponColour C (Γ.baseEnds col c false) (Γ.baseEnds col c true) :=
  Iso.homCongr
    (eqToIso ((Γ.baseColour_false col c).symm.trans (Γ.baseColour_eq col c false)) ≪≫
      RibbonGraphB.endsTensorIso (Γ.baseEnds col c false))
    (eqToIso ((Γ.baseColour_true col c).symm.trans (Γ.baseColour_eq col c true)) ≪≫
      RibbonGraphB.endsTensorIso (Γ.baseEnds col c true))

/-- The labels of a coupon of a ribbon graph are the labels in the sense of `Canon.CouponLabel`
whose bottom and top ends are those of the coupon. -/
def labelEquiv :
    Γ.CouponLabel col c ≃ {a : Canon.CouponLabel C (Canon.CouponColour C) //
      a.bottom = Γ.baseEnds col c false ∧ a.top = Γ.baseEnds col c true} :=
  (homEquiv Γ col c).trans (sidesEquiv _ _)

end SharedLemmasB.CouponLabel
