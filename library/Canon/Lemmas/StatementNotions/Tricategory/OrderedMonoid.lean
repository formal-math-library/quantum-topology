/-
Ordered monoids as bicategories.
-/
import Canon.Lemmas.StatementNotions.Tricategory.OfBicategory
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Ordered monoids as bicategories

* `StatementNotions.OrderedDeloop H`: the bicategory with one object, the elements of an ordered
  monoid `H` as 1-morphisms, and the inequalities of `H` as 2-morphisms.
* `StatementNotions.OrderedDeloop.eq_of_equivalence`: equivalent pseudofunctors to its 1-morphisms are
  equal on objects.

All diagrams of 2-morphisms commute, so that pseudofunctors to its 1-morphisms and their
transformations are determined by their values on objects.
-/

universe w v u v₁ a

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

section Thin

variable {Y : Type u} [Bicategory.{w, v} Y] {C : Type a} [Category.{v₁} C]
  [Quiver.IsThin C]

/-- Pseudofunctors to a preorder are equal if they agree on objects. -/
theorem ext_of_isThin {F G : Y ⥤ᵖ LocallyDiscrete C} (h : ∀ x, F.obj x = G.obj x) : F = G := by
  have h := funext h
  refine ext_of_locallyDiscrete h ?_
  rcases F with ⟨⟨⟨⟨F, F'⟩, _⟩, _, _⟩, _, _⟩
  rcases G with ⟨⟨⟨⟨G, G'⟩, _⟩, _, _⟩, _, _⟩
  cases h
  refine heq_of_eq ?_
  funext
  exact Discrete.ext (Subsingleton.elim _ _)

/-- Transformations of pseudofunctors to a preorder are equal. -/
theorem heq_of_isThin {F G F' G' : Y ⥤ᵖ LocallyDiscrete C} (hF : F = F') (hG : G = G')
    (η : Pseudofunctor.StrongTrans F G) (θ : Pseudofunctor.StrongTrans F' G') : η ≍ θ := by
  refine heq_of_app hF hG ?_
  subst hF
  subst hG
  exact heq_of_eq (funext fun _ => Discrete.ext (Subsingleton.elim _ _))

/-- Adjoint equivalences of pseudofunctors to a preorder are equal. -/
theorem equivalence_heq_of_isThin {F G F' G' : Y ⥤ᵖ LocallyDiscrete C} (hF : F = F') (hG : G = G')
    (e : Bicategory.Equivalence F G) (e' : Bicategory.Equivalence F' G') : e ≍ e' := by
  subst hF hG
  exact equivalence_heq_of_app rfl rfl
    (heq_of_eq (funext fun _ => Discrete.ext (Subsingleton.elim _ _)))

/-- 2-morphisms between 1-morphisms of a preorder are equal. -/
theorem iso_heq_of_isThin {f g f' g' : LocallyDiscrete C} (hf : f = f') (hg : g = g')
    {x y : f ⟶ g} {x' y' : f' ⟶ g'} (e : x ≅ y) (e' : x' ≅ y') : e ≍ e' := by
  subst hf
  subst hg
  obtain rfl : x = x' := Discrete.ext (Subsingleton.elim _ _)
  obtain rfl : y = y' := Discrete.ext (Subsingleton.elim _ _)
  exact heq_of_eq (Iso.ext (Subsingleton.elim _ _))

end Thin

/-- The object of the bicategory of an ordered monoid. -/
structure OrderedDeloop (H : Type a) : Type where

namespace OrderedDeloop

variable {H : Type a} [Monoid H] [PartialOrder H] [MulLeftMono H] [MulRightMono H]

/-- The bicategory of an ordered monoid. -/
instance : Bicategory.{a, a} (OrderedDeloop H) where
  Hom _ _ := H
  id _ := 1
  comp f g := f * g
  homCategory _ _ := Preorder.smallCategory H
  whiskerLeft f _ _ η := homOfLE (mul_le_mul_right (leOfHom η) f)
  whiskerRight η h := homOfLE (mul_le_mul_left (leOfHom η) h)
  associator f g h := eqToIso (mul_assoc f g h)
  leftUnitor f := eqToIso (one_mul f)
  rightUnitor f := eqToIso (mul_one f)

instance {b b' : OrderedDeloop H} {f g : b ⟶ b'} : Subsingleton (f ⟶ g) :=
  inferInstanceAs (Subsingleton (ULift (PLift ((f : H) ≤ g))))

/-- Equivalent pseudofunctors to an ordered monoid are equal on objects. -/
theorem eq_of_equivalence {Y : Type u} [Bicategory.{w, v} Y] {b b' : OrderedDeloop H}
    {F G : Y ⥤ᵖ LocallyDiscrete (b ⟶ b')} (e : Bicategory.Equivalence F G) (y : Y) :
    (F.obj y).as = (G.obj y).as :=
  le_antisymm (α := H) (leOfHom (e.hom.app y).as) (leOfHom (e.inv.app y).as)

end OrderedDeloop

end StatementNotions
