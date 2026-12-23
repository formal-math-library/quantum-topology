/-
The bimodule categories of the proofs on the Morita theory of tensor categories.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Cells

/-!
# Bimodule categories of the Morita theory

A bimodule category of the proofs is a bimodule category whose two actions are right exact and
linear in each variable.

## Main results

* `Published3.Links.bimoduleCategoryEquiv`: the two notions correspond, with the same middle
  isomorphism.
-/

universe w v u

namespace Published3.Links

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- The bimodule categories of the proofs are the bimodule categories whose two actions are right
exact and linear in each variable; corresponding ones have the same middle isomorphism. -/
def bimoduleCategoryEquiv : Canon.BimoduleCategory k C D M ≃
    {_B : TensorCat.BimoduleCategory C D M //
      TensorCat.IsRightExactBilinear k (MonoidalLeftAction.curriedAction C M) ∧
        TensorCat.IsRightExactBilinear k (MonoidalRightAction.curriedAction D M)} where
  toFun B :=
    ⟨{  middleAssocIso := B.middle
        middleAssocIso_hom_naturality := fun {_ c' m _ d _} f g h => by
          simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
            MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
            Category.assoc]
          rw [B.middle_naturality_right, reassoc_of% (B.middle_naturality c' g d),
            reassoc_of% (B.middle_naturality_left f m d)]
        pentagon_left := fun c c' m d => (B.pentagon_left c c' m d).symm
        pentagon_right := B.pentagon_right
        triangle_left := B.triangle_left
        triangle_right := B.triangle_right },
      ⟨fun c => TensorCat.isRightExactLinear_iff_other.2 (B.left_actionLeft c),
        fun m => TensorCat.isRightExactLinear_iff_other.2 (B.left_actionRight m)⟩,
      ⟨fun d => TensorCat.isRightExactLinear_iff_other.2 (B.right_actionRight d),
        fun m => TensorCat.isRightExactLinear_iff_other.2 (B.right_actionLeft m)⟩⟩
  invFun B :=
    { left_actionLeft := fun c => TensorCat.isRightExactLinear_iff_other.1 (B.2.1.1 c)
      left_actionRight := fun m => TensorCat.isRightExactLinear_iff_other.1 (B.2.1.2 m)
      right_actionRight := fun d => TensorCat.isRightExactLinear_iff_other.1 (B.2.2.1 d)
      right_actionLeft := fun m => TensorCat.isRightExactLinear_iff_other.1 (B.2.2.2 m)
      middle := B.1.middleAssocIso
      middle_naturality_left := fun f m d => by
        simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
          B.1.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
      middle_naturality := fun c _ _ g d => by
        simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
          B.1.middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)
      middle_naturality_right := fun c m _ _ h => by
        simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
          B.1.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h
      pentagon_left := fun c c' m d => (B.1.pentagon_left c c' m d).symm
      pentagon_right := B.1.pentagon_right
      triangle_left := B.1.triangle_left
      triangle_right := B.1.triangle_right }
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links
