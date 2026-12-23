import Mathlib.CategoryTheory.Action

/-!
# Functors to action groupoids

## Main results

* `WebsterWilliamson.ActionCategory.functor_ext`: a functor to an action groupoid is determined by
  its points and its elements of the group.
-/

open CategoryTheory

namespace WebsterWilliamson.ActionCategory

variable {G X : Type*} [Monoid G] [MulAction G X]

theorem hom_heq {x y x' y' : ActionCategory G X} (hx : x = x') (hy : y = y') {g : x ⟶ y}
    {g' : x' ⟶ y'} (h : g.1 = g'.1) : HEq g g' := by
  subst hx hy
  exact heq_of_eq (Subtype.ext h)

/-- Two functors to an action groupoid are equal, if they have the same points and the same elements
of the group. -/
theorem functor_ext {C : Type*} [Category* C] {F F' : C ⥤ ActionCategory G X}
    (h : ∀ x, (F.obj x).back = (F'.obj x).back)
    (h' : ∀ {x y} (f : x ⟶ y), (F.map f).1 = (F'.map f).1) : F = F' :=
  Functor.hext (fun x ↦ congrArg (Sigma.mk ()) (h x)) fun x y f ↦
    hom_heq (congrArg (Sigma.mk ()) (h x)) (congrArg (Sigma.mk ()) (h y)) (h' f)

end WebsterWilliamson.ActionCategory
