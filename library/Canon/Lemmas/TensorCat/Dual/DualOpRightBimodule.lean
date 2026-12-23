/-
The opposite of a bimodule category over right rigid monoidal categories, with the actions by
right duals, is a bimodule category.
-/
import Canon.Lemmas.TensorCat.Dual.DualOpBimodule
import Canon.Lemmas.TensorCat.Dual.DualOpRightAction

/-!
# The opposite of a bimodule category, twisted by right duals, is a bimodule category

Let `M` be a bimodule category over right rigid monoidal categories `A`, acting on the left,
and `B`, acting on the right. The opposite category `Mᵒᵖ`, with the left action of `B` and the
right action of `A` by right duals (`TensorCat.dualOpLeftAction'`,
`TensorCat.dualOpRightAction'`), is a bimodule category: its middle associator at
`(b, op m, a)` is the opposite of the middle associator of `M` at `(aᘁ, m, bᘁ)`
(`TensorCat.dualOpBimoduleCategory'`).

This is the mirror of `TensorCat.dualOpBimoduleCategory`, which uses the left duals; the
pentagons and the triangles are again those of `M` with the two sides exchanged, composed
with the isomorphisms `(x ⊗ y)ᘁ ≅ yᘁ ⊗ xᘁ` and `𝟙ᘁ ≅ 𝟙`.
-/

universe v u

open CategoryTheory MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat

attribute [local instance] dualOpRightAction' dualOpLeftAction'

variable (A B M : Type u) [Category.{v} A] [MonoidalCategory A] [RightRigidCategory A]
  [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B] [Category.{v} M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]

/-- The opposite of a bimodule category `M` over right rigid monoidal categories `A` and `B`,
with the actions by right duals, is a bimodule category over `B` and `A`: the middle
associator `(b ⊙ₗ op m) ⊙ᵣ a ≅ b ⊙ₗ (op m ⊙ᵣ a)` is the opposite of the middle associator
`(aᘁ ⊙ₗ m) ⊙ᵣ bᘁ ≅ aᘁ ⊙ₗ (m ⊙ᵣ bᘁ)` of `M`. The prime distinguishes it from
`TensorCat.dualOpBimoduleCategory`, which uses the left duals. -/
@[reducible]
def dualOpBimoduleCategory' : BimoduleCategory B A Mᵒᵖ where
  middleAssocIso b n a := (BimoduleCategory.middleAssocIso (aᘁ : A) n.unop (bᘁ : B)).op
  middleAssocIso_hom_naturality {b b' n n' a a'} f g h := by
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def]
    apply Quiver.Hom.unop_inj
    have key := BimoduleCategory.middleAssocIso_hom_naturality (hᘁ) g.unop (fᘁ)
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] at key
    simp only [Category.assoc] at key
    simp only [unop_comp, Category.assoc]
    exact key.symm
  pentagon_left c c' n d := by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Category.assoc]
    exact BimoduleCategory.middleAssocIso_hom_tensor_right (dᘁ : A) n.unop
      (rightDualTensorIso c c').inv
  pentagon_right c n d d' := by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Category.assoc]
    exact BimoduleCategory.middleAssocIso_hom_tensor_left (rightDualTensorIso d d').inv n.unop
      (cᘁ : B)
  triangle_left n d := by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp]
    exact BimoduleCategory.middleAssocIso_hom_unit_right (dᘁ : A) n.unop
      (rightDualUnitIso B).inv
  triangle_right c n := by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp]
    exact BimoduleCategory.middleAssocIso_hom_unit_left (rightDualUnitIso A).inv n.unop
      (cᘁ : B)

end TensorCat
