import Canon.Other.Proofs.Category.CocontinuousLinear
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Right actions with loops

A braided category acting on the right through a monoidal functor to endofunctors, with a natural
automorphism of each acting functor which obeys the relations of a disc looping round a puncture:
the inner loop of `a` beside `c` is the outer one between inverse braidings, and the loop of a
tensor product is made of the two loops and the inverse double braiding.

## Main definitions

* `Canon.LoopedAction`: the loops of an action.
* `Canon.LoopedAction.contraction`: a pair acts, loops and is contracted.
* `Canon.LoopedAction.IsReduced`: objects on which the loops are contracted as if trivial.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u vE uE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Loops of the objects acting on a category from the right. -/
structure LoopedAction (act : A ⥤ E ⥤ E) [act.Monoidal] where
  /-- The loop of an object, natural in what it acts on. -/
  loop : ∀ a : A, act.obj a ≅ act.obj a
  naturality : ∀ {a b : A} (f : a ⟶ b), act.map f ≫ (loop b).hom = (loop a).hom ≫ act.map f
  loop_act : ∀ (a c : A) (P : E), (loop a).hom.app ((act.obj c).obj P) =
    (μ act c a).app P ≫ (act.map (β_ a c).inv).app P ≫ (δ act a c).app P ≫
      (act.obj c).map ((loop a).hom.app P) ≫ (μ act a c).app P ≫
      (act.map (β_ c a).inv).app P ≫ (δ act c a).app P
  loop_tensor : ∀ (a b : A) (P : E), (loop (a ⊗ b)).hom.app P =
    (act.map ((β_ b a).inv ≫ (β_ a b).inv)).app P ≫ (δ act a b).app P ≫
      (loop b).hom.app ((act.obj a).obj P) ≫ (act.obj b).map ((loop a).hom.app P) ≫
      (μ act a b).app P

namespace LoopedAction

variable {act : A ⥤ E ⥤ E} [act.Monoidal] (L : LoopedAction act)

/-- The dual of `V` and then `V` act, `V` loops and the two are contracted. -/
def contraction (P : E) (V : A) [HasRightDual V] :
    (act.obj ((Vᘁ : A) ⊗ V)).obj P ⟶ P :=
  (δ act (Vᘁ : A) V).app P ≫ (L.loop V).hom.app ((act.obj (Vᘁ : A)).obj P) ≫
    (μ act (Vᘁ : A) V).app P ≫ (act.map (ExactPairing.evaluation V (Vᘁ : A))).app P ≫
    (η act).app P

/-- An object is reduced when contracting a loop round it is contracting. -/
def IsReduced (P : E) : Prop :=
  ∀ (V : A) [HasRightDual V], L.contraction P V =
    (act.map (ExactPairing.evaluation V (Vᘁ : A))).app P ≫ (η act).app P

end LoopedAction

end Canon

end
