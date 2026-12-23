import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.ComponentInclusion
import Canon.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.ConnectedComponents

/-!
# Equivalences onto path components

A map of spaces can be an equivalence onto a union of path components of its target.  The
components of the nerve of a category are the nerves of its components.

## Main definitions

* `Supplements.IsComponentEquivalence f`: `f` is an equivalence onto a union of path components.
* `Supplements.liftedNerveMap r`: the map of nerves of a functor from a small category to a large
  one.

## Main results

* `Supplements.isPathComponentInclusion_nerveMap`
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie

namespace Supplements

/-- A map is an equivalence onto a union of path components. -/
def IsComponentEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ (V : SSet.{u}) (w : X ⟶ V) (j : V ⟶ Y),
    w ≫ j = f ∧ IsWeakEquivalence w ∧ IsPathComponentInclusion j

/-- The map of nerves of a functor from a small category. -/
def liftedNerveMap {R : Type} [SmallCategory R] {C : Type 1} [Category.{0} C] (r : R ⥤ C) :
    liftSSet.{1} (nerve R) ⟶ nerve C where
  app _ := ↾fun x => (r.mapComposableArrows _).obj x.down
  naturality _ _ _ := rfl

/-- The nerve of a component of a category is a union of path components of its nerve. -/
theorem isPathComponentInclusion_nerveMap {E : Type u} [Category.{v} E]
    (j : ConnectedComponents E) : IsPathComponentInclusion (nerveMap j.ι) := by
  refine ⟨fun l x y h => ?_, fun {m} (s : ComposableArrows E m) v h => ?_⟩
  · have key (z z' : ComposableArrows E l.unop.len) (hz : ∀ k, j.objectProperty (z.obj k))
        (hz' : ∀ k, j.objectProperty (z'.obj k)) (h : z = z') :
        j.objectProperty.lift z hz = j.objectProperty.lift z' hz' := by
      subst h
      rfl
    exact key _ _ (fun k => (x.obj k).property) (fun k => (y.obj k).property) h
  · obtain ⟨x, hx⟩ := h
    have hv : j.objectProperty (s.obj (v.toOrderHom 0)) := by
      rw [show s.obj (v.toOrderHom 0) = (x.obj 0).obj from (Functor.congr_obj hx 0).symm]
      exact (x.obj 0).property
    refine ⟨j.objectProperty.lift s fun k => Eq.trans (Quotient.sound' ?_) hv, rfl⟩
    rcases le_total k (v.toOrderHom 0) with h | h
    · exact .of_hom (s.map (homOfLE h))
    · exact .of_inv (s.map (homOfLE h))

end Supplements
