import Canon.DerivedGeometry.QuotientPrestack

/-!
# Functors to quotients by groups

A category over the classifying prestack of a group maps to a quotient when its objects have points
that its morphisms move to each other.

## Main definitions

* `DerivedGeometry.ActedFunctor.QuotientPoint.ofPoints`: functors to quotients.
-/

noncomputable section

universe v w u

open CategoryTheory

namespace DerivedGeometry.ActedFunctor

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {A : ActedFunctor G}
  {C : Type w} [Category.{v} C]

/-- A functor to the classifying prestack of a group and points that are moved to each other give a
functor to the quotient. -/
def QuotientPoint.ofPoints (c : C ⥤ QuotientPoint (ActedFunctor.point G))
    (x : ∀ P, A.space.obj (c.obj P).base)
    (hx : ∀ {P Q} (f : P ⟶ Q), A.act _ (Hom.elem (c.map f))
      (A.space.map (Hom.base (c.map f)) (x P)) = x Q) : C ⥤ QuotientPoint A where
  obj P := ⟨(c.obj P).base, x P⟩
  map {P Q} f := ⟨Hom.base (a := c.obj P) (b := c.obj Q) (c.map f),
    Hom.elem (a := c.obj P) (b := c.obj Q) (c.map f), hx f⟩
  map_id P := Hom.ext (congrArg (fun f : c.obj P ⟶ c.obj P => Hom.base f) (c.map_id P))
    (congrArg (fun f : c.obj P ⟶ c.obj P => Hom.elem f) (c.map_id P))
  map_comp {P _ Q} f g := Hom.ext
    (congrArg (fun f : c.obj P ⟶ c.obj Q => Hom.base f) (c.map_comp f g))
    (congrArg (fun f : c.obj P ⟶ c.obj Q => Hom.elem f) (c.map_comp f g))

end DerivedGeometry.ActedFunctor

end
