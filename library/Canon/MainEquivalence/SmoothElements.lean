import Canon.DerivedGeometry.ClassicalStack
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Functors whose elements are represented by smooth algebras

A functor on a prestack in groupoids has smooth elements if, over each point, its elements are the
points of a smooth affine scheme.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.HasSmoothElements`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- A functor on the points of a prestack in groupoids *has smooth elements* if over each point `a`
there is a universal element, at a point `b` over a smooth algebra over that of `a`. -/
def HasSmoothElements (F : X.obj ⥤ Type u) : Prop :=
  ∀ a : X.obj, ∃ (b : X.obj) (m : a ⟶ b) (e : F.obj b), (X.p.map m).hom.toRingHom.Smooth ∧
    ∀ {c : X.obj} (f : a ⟶ c) (x : F.obj c), ∃! g : b ⟶ c, m ≫ g = f ∧ F.map g e = x

end DerivedGeometry.ClassicalPrestack
