/-
The empty linear category as a module and bimodule category over any monoidal categories.
-/
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Canon.TensorCat.Balanced
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Actions on the empty category

Every monoidal category acts on the empty category `PrTensorLemmas.Void` from both sides, in
the only possible way, and the two actions form a bimodule category. Every condition on such an
action that is asked object by object holds. These are the degenerate models against which the
conditions of presentability are tested.

* `PrTensorLemmas.Void.leftAction`, `PrTensorLemmas.Void.rightAction`,
  `PrTensorLemmas.Void.bimoduleCategory`: the actions and the bimodule structure.
* `PrTensorLemmas.Void.balanced`: the balanced functor from the product of the empty category
  with itself to any linear category.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace Void

/-- Every monoidal category acts on the empty category from the left. -/
instance leftAction (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C] :
    MonoidalLeftAction C Void.{u} where
  actionObj _ x := x
  actionHomLeft := fun {_ _} _ x => nomatch x
  actionHomRight := fun _ {x _} _ => nomatch x
  actionHom := fun {_ _ x _} _ _ => nomatch x
  actionAssocIso := fun _ _ x => nomatch x
  actionUnitIso := fun x => nomatch x
  actionHom_def := fun {_ _ x _} _ _ => nomatch x
  actionHomRight_id := fun _ x => nomatch x
  id_actionHomLeft := fun _ x => nomatch x
  actionHom_comp := fun {_ _ _ x _ _} _ _ _ _ => nomatch x
  actionAssocIso_hom_naturality := fun {_ _ _ _ x _} _ _ _ => nomatch x
  actionUnitIso_hom_naturality := fun {x _} _ => nomatch x
  whiskerLeft_actionHomLeft := fun _ {_ _} _ x => nomatch x
  whiskerRight_actionHomLeft := fun {_ _} _ _ x => nomatch x
  associator_actionHom := fun _ _ _ x => nomatch x
  leftUnitor_actionHom := fun _ x => nomatch x
  rightUnitor_actionHom := fun _ x => nomatch x

/-- Every monoidal category acts on the empty category from the right. -/
instance rightAction (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C] :
    MonoidalRightAction C Void.{u} where
  actionObj x _ := x
  actionHomRight := fun x {_ _} _ => nomatch x
  actionHomLeft := fun {x _} _ _ => nomatch x
  actionHom := fun {_ _ x _} _ _ => nomatch x
  actionAssocIso := fun x _ _ => nomatch x
  actionUnitIso := fun x => nomatch x
  actionHom_def := fun {_ _ x _} _ _ => nomatch x
  actionHomRight_id := fun _ x => nomatch x
  id_actionHomLeft := fun _ x => nomatch x
  actionHom_comp := fun {_ _ _ x _ _} _ _ _ _ => nomatch x
  actionAssocIso_hom_naturality := fun {x _ _ _ _ _} _ _ _ => nomatch x
  actionUnitIso_hom_naturality := fun {x _} _ => nomatch x
  actionHomRight_whiskerRight := fun {_ _} _ _ x => nomatch x
  whiskerRight_actionHomLeft := fun _ {_ _} _ x => nomatch x
  actionHom_associator := fun _ _ _ x => nomatch x
  actionHom_leftUnitor := fun _ x => nomatch x
  actionHom_rightUnitor := fun _ x => nomatch x

/-- The empty category is a bimodule category over any two monoidal categories. -/
instance bimoduleCategory (C D : Type (u + 1)) [Category.{u} C] [MonoidalCategory C]
    [Category.{u} D] [MonoidalCategory D] : TensorCat.BimoduleCategory C D Void.{u} where
  middleAssocIso := fun _ x _ => nomatch x
  middleAssocIso_hom_naturality := fun {_ _ x _ _ _} _ _ _ => nomatch x
  pentagon_left := fun _ _ x _ => nomatch x
  pentagon_right := fun _ x _ _ => nomatch x
  triangle_left := fun x _ => nomatch x
  triangle_right := fun _ x => nomatch x

/-- The balanced functor from the product of the empty category with itself to a linear
category. -/
def balanced (k : Type u) [Field k] (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C]
    (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] :
    TensorCat.BalancedFunctor k C Void.{u} Void.{u} L where
  functor := Void.elim _
  isRightExactBilinear := ⟨fun x => (nomatch x), fun x => (nomatch x)⟩
  balancing := fun x _ _ => nomatch x
  balancing_naturality := fun {x _ _ _ _ _} _ _ _ => nomatch x
  pentagon := fun x _ _ _ => nomatch x
  triangle := fun x _ => nomatch x

end Void

end PrTensorLemmas
