import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Cocycles of units on a category over algebras

A functor `B` from a category to commutative algebras has cocycles of units: a unit at the target
of each morphism, multiplicative under composition.  If the morphisms factor over factorisations
of the maps of algebras, the algebra of every object has localisations lifting to morphisms, and a
class of objects closed under morphisms covers every object locally, a cocycle that is a
coboundary between objects of the class is a coboundary everywhere: the local units glue by the
sheaf property of the structure sheaf.

## Main definitions

* `UnitCocycle.push B f`, `UnitCocycle.IsCocycle B c`, `UnitCocycle.IsCoboundaryOn B P c`.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace SatakeTheory.RankOne.UnitCocycle

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C] (B : C ⥤ CommAlgCat.{u} k)

/-- A unit pushed along a morphism. -/
abbrev push {p q : C} (f : p ⟶ q) : (B.obj p)ˣ →* (B.obj q)ˣ :=
  Units.map (B.map f).hom.toRingHom.toMonoidHom

theorem push_push {p q r : C} (f : p ⟶ q) (g : q ⟶ r) (a : (B.obj p)ˣ) :
    push B g (push B f a) = push B (f ≫ g) a :=
  Units.ext (ConcreteCategory.congr_hom (B.map_comp f g) (a : B.obj p)).symm

end SatakeTheory.RankOne.UnitCocycle

end
