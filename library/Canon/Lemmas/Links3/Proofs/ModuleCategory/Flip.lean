/-
Reversed bimodule categories and the action of pairs against the flips of bimodule categories.
-/
import Canon.Lemmas.Links3.Proofs.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PairAction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ReverseBimodule
import Canon.Published3.ModuleCategory.Flip

/-!
# Flips of bimodule categories

The proofs on the Morita theory of tensor categories move the actions of a bimodule category to the
other side.  These are the official flips, for the bimodule category that corresponds by
`Published3.Links.bimoduleCategoryEquiv`.

## Main results

* `Published3.Links.Flip.pairLeftAction_eq`: the action of pairs is the flip to the left.
* `Published3.Links.Flip.mop_eq`: the bimodule category with both tensor products reversed is the
  flip of both actions.
* `Published3.Links.Flip.flipBoth_unmop`: the flip of both actions undoes the way back.
-/

universe w v u

namespace Published3.Links.Flip

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k]
  (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (D : Type u) [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]

section

variable [MonoidalLeftAction C M] [MonoidalRightAction D M] [B : Canon.BimoduleCategory k C D M]

/-- **The action of pairs** on a bimodule category is its flip to the left. -/
theorem pairLeftAction_eq :
    Canon.pairLeftAction k C D M =
      @flipToLeft C D M _ _ _ _ _ _ _ (bimoduleCategoryEquiv B).1 := by
  unfold Canon.pairLeftAction flipToLeft
  congr 2
  · funext _ _ f m
    exact (MonoidalRightAction.actionHom_def _ _).symm
  · funext x x' m m' f g
    rw [PrTensorLemmas.prodMop_actionHom_def, MonoidalRightAction.actionHom_def]

attribute [local instance] Canon.monoidalOppositePreadditive Canon.monoidalOppositeLinear
  MonoidalLeftAction.monoidalOppositeLeftAction MonoidalRightAction.monoidalOppositeRightAction

/-- **The bimodule category with both tensor products reversed** is the flip of both actions. -/
theorem mop_eq :
    (bimoduleCategoryEquiv (Canon.BimoduleCategory.mop k C D M)).1 =
      @flipBoth C D M _ _ _ _ _ _ _ (bimoduleCategoryEquiv B).1 :=
  rfl

end

attribute [local instance] Canon.monoidalOppositePreadditive Canon.monoidalOppositeLinear
  MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction
  MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction in
/-- **The way back** from the reversed tensor products is undone by the flip of both actions. -/
theorem flipBoth_unmop [MonoidalLeftAction Dᴹᵒᵖ M] [MonoidalRightAction Cᴹᵒᵖ M]
    [B : Canon.BimoduleCategory k Dᴹᵒᵖ Cᴹᵒᵖ M] :
    @flipBoth C D M _ _ _ _ _ _ _ (bimoduleCategoryEquiv (Canon.BimoduleCategory.unmop k C D M)).1 =
      (bimoduleCategoryEquiv B).1 :=
  rfl

end Published3.Links.Flip
