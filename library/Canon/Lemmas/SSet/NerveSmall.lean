import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.Logic.Small.Basic

/-!
# The nerve of a small preorder is small

A simplex of the nerve of a preorder is a chain of elements, and is determined by its elements.
So the sets of simplices of the nerve of a `w`-small preorder are `w`-small
(`SSet.small_nerve_obj`).  The same holds for a category with a small set of objects and small
sets of morphisms (`SSet.small_nerve_obj_of_locallySmall`).
-/

universe w v u

open CategoryTheory

namespace SSet

/-- The nerve of a small preorder has small sets of simplices. -/
theorem small_nerve_obj (Q : Type u) [Preorder Q] [Small.{w} Q] (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((nerve Q).obj n) :=
  small_of_injective (β := Fin (n.unop.len + 1) → Q)
    (f := fun F : Fin (n.unop.len + 1) ⥤ Q => F.obj) fun F G (h : F.obj = G.obj) =>
      CategoryTheory.Functor.ext (fun i => congrFun h i) fun _ _ _ => Subsingleton.elim _ _

/-- The nerve of a category with a small set of objects and small sets of morphisms has small
sets of simplices. -/
theorem small_nerve_obj_of_locallySmall (C : Type u) [Category.{v} C] [Small.{w} C]
    [LocallySmall.{w} C] (n : SimplexCategoryᵒᵖ) : Small.{w} ((nerve C).obj n) :=
  small_of_injective
    (f := fun F : ComposableArrows C n.unop.len ↦
      (⟨F.obj, fun _ _ g => F.map g⟩ :
        Σ o : Fin (n.unop.len + 1) → C, ∀ i j : Fin (n.unop.len + 1), (i ⟶ j) → (o i ⟶ o j)))
    (by
      rintro ⟨o, m, _, _⟩ ⟨o', m', _, _⟩ hFF
      obtain ⟨rfl, hm⟩ := Sigma.mk.inj_iff.1 hFF
      obtain rfl : @m = @m' := by
        funext i j g
        exact congrFun (congrFun (congrFun (eq_of_heq hm) i) j) g
      rfl)

end SSet
