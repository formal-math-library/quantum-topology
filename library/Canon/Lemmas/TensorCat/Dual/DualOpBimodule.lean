/-
The opposite of a bimodule category over left rigid monoidal categories is a bimodule category.
-/
import Canon.Lemmas.TensorCat.Dual.DualOpAction

/-!
# The dual opposite of a bimodule category is a bimodule category

Let `M` be a bimodule category over left rigid monoidal categories `A`, acting on the left, and
`B`, acting on the right. The opposite category `Mᵒᵖ`, with the left action of `B` and the
right action of `A` by left duals (`TensorCat.dualOpLeftAction`, `TensorCat.dualOpRightAction`),
is a bimodule category: its middle associator at `(b, op m, a)` is the opposite of the middle
associator of `M` at `(ᘁa, m, ᘁb)` (`TensorCat.dualOpBimoduleCategory`).

The pentagons and the triangles of `Mᵒᵖ` are those of `M` with the two sides exchanged,
composed with the isomorphisms `ᘁ(x ⊗ y) ≅ ᘁy ⊗ ᘁx` and `ᘁ𝟙 ≅ 𝟙`; the four lemmas
`TensorCat.BimoduleCategory.middleAssocIso_hom_*` state them in `M`, for an arbitrary morphism
out of a tensor product or out of the unit object.
-/

universe v u

open CategoryTheory MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat

section Middle

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleCategory A B M]

/-- The middle associator is natural in the object acting on the left. -/
theorem BimoduleCategory.actionHomLeft_middleAssocIso_hom {a a' : A} (f : a ⟶ a') (m : M)
    (b : B) :
    (f ⊵ₗ m) ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso a' m b).hom =
      (BimoduleCategory.middleAssocIso a m b).hom ≫ f ⊵ₗ (m ⊙ᵣ b) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 b)

/-- The middle associator is natural in the object acting on the right. -/
theorem BimoduleCategory.actionHomRight_middleAssocIso_hom (a : A) (m : M) {b b' : B}
    (h : b ⟶ b') :
    (a ⊙ₗ m) ⊴ᵣ h ≫ (BimoduleCategory.middleAssocIso a m b').hom =
      (BimoduleCategory.middleAssocIso a m b).hom ≫ a ⊴ₗ (m ⊴ᵣ h) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) h

/-- The pentagon of the middle associator and the associator of the right action, followed
by a morphism out of the tensor product of the two objects acting on the right. -/
theorem BimoduleCategory.middleAssocIso_hom_tensor_right (x : A) (m : M) {p q z : B}
    (e : p ⊗ q ⟶ z) :
    (BimoduleCategory.middleAssocIso x m p).hom ⊵ᵣ q ≫
        (BimoduleCategory.middleAssocIso x (m ⊙ᵣ p) q).hom ≫
          x ⊴ₗ ((αᵣ m p q).inv ≫ m ⊴ᵣ e) =
      ((αᵣ (x ⊙ₗ m) p q).inv ≫ (x ⊙ₗ m) ⊴ᵣ e) ≫ (BimoduleCategory.middleAssocIso x m z).hom := by
  have h := BimoduleCategory.pentagon_right x m p q
  rw [Category.assoc, BimoduleCategory.actionHomRight_middleAssocIso_hom, Iso.eq_inv_comp,
    ← reassoc_of% h, ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_assoc]

/-- The pentagon of the middle associator and the associator of the left action, preceded by
a morphism out of the tensor product of the two objects acting on the left. -/
theorem BimoduleCategory.middleAssocIso_hom_tensor_left {p q z : A} (e : p ⊗ q ⟶ z) (m : M)
    (y : B) :
    ((αₗ p q m).inv ≫ e ⊵ₗ m) ⊵ᵣ y ≫ (BimoduleCategory.middleAssocIso z m y).hom =
      (BimoduleCategory.middleAssocIso p (q ⊙ₗ m) y).hom ≫
        p ⊴ₗ (BimoduleCategory.middleAssocIso q m y).hom ≫
          (αₗ p q (m ⊙ᵣ y)).inv ≫ e ⊵ₗ (m ⊙ᵣ y) := by
  have h := BimoduleCategory.pentagon_left p q m y
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    BimoduleCategory.actionHomLeft_middleAssocIso_hom,
    ← cancel_epi ((αₗ p q m).hom ⊵ᵣ y), MonoidalRightAction.hom_inv_actionHomLeft_assoc,
    reassoc_of% h, Iso.hom_inv_id_assoc]

/-- The triangle of the middle associator and the unitor of the right action, followed by a
morphism out of the unit object. -/
theorem BimoduleCategory.middleAssocIso_hom_unit_right (x : A) (m : M) {w : B}
    (e : 𝟙_ B ⟶ w) :
    ((ρᵣ[B] (x ⊙ₗ m)).inv ≫ (x ⊙ₗ m) ⊴ᵣ e) ≫ (BimoduleCategory.middleAssocIso x m w).hom =
      x ⊴ₗ ((ρᵣ[B] m).inv ≫ m ⊴ᵣ e) := by
  have h := BimoduleCategory.triangle_right (D := B) x m
  rw [Category.assoc, BimoduleCategory.actionHomRight_middleAssocIso_hom, Iso.inv_comp_eq,
    ← reassoc_of% h, ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_assoc]

/-- The triangle of the middle associator and the unitor of the left action, preceded by a
morphism out of the unit object. -/
theorem BimoduleCategory.middleAssocIso_hom_unit_left {w : A} (e : 𝟙_ A ⟶ w) (m : M)
    (y : B) :
    ((λₗ[A] m).inv ≫ e ⊵ₗ m) ⊵ᵣ y ≫ (BimoduleCategory.middleAssocIso w m y).hom =
      (λₗ[A] (m ⊙ᵣ y)).inv ≫ e ⊵ₗ (m ⊙ᵣ y) := by
  have h := BimoduleCategory.triangle_left (C := A) m y
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    BimoduleCategory.actionHomLeft_middleAssocIso_hom,
    ← cancel_epi ((λₗ[A] m).hom ⊵ᵣ y), MonoidalRightAction.hom_inv_actionHomLeft_assoc, ← h,
    Category.assoc, Iso.hom_inv_id_assoc]

end Middle

attribute [local instance] dualOpRightAction dualOpLeftAction

variable (A B M : Type u) [Category.{v} A] [MonoidalCategory A] [LeftRigidCategory A]
  [Category.{v} B] [MonoidalCategory B] [LeftRigidCategory B] [Category.{v} M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]

/-- The opposite of a bimodule category `M` over left rigid monoidal categories `A` and `B`,
with the actions by left duals, is a bimodule category over `B` and `A`: the middle
associator `(b ⊙ₗ op m) ⊙ᵣ a ≅ b ⊙ₗ (op m ⊙ᵣ a)` is the opposite of the middle associator
`(ᘁa ⊙ₗ m) ⊙ᵣ ᘁb ≅ ᘁa ⊙ₗ (m ⊙ᵣ ᘁb)` of `M`. -/
@[reducible]
def dualOpBimoduleCategory : BimoduleCategory B A Mᵒᵖ where
  middleAssocIso b n a := (BimoduleCategory.middleAssocIso (ᘁa : A) n.unop (ᘁb : B)).op
  middleAssocIso_hom_naturality {b b' n n' a a'} f g h := by
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def]
    apply Quiver.Hom.unop_inj
    have key := BimoduleCategory.middleAssocIso_hom_naturality (ᘁh) g.unop (ᘁf)
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] at key
    simp only [Category.assoc] at key
    simp only [unop_comp, Category.assoc]
    exact key.symm
  pentagon_left c c' n d := by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Category.assoc]
    exact BimoduleCategory.middleAssocIso_hom_tensor_right (ᘁd : A) n.unop
      (leftDualTensorIso c c').inv
  pentagon_right c n d d' := by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Category.assoc]
    exact BimoduleCategory.middleAssocIso_hom_tensor_left (leftDualTensorIso d d').inv n.unop
      (ᘁc : B)
  triangle_left n d := by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp]
    exact BimoduleCategory.middleAssocIso_hom_unit_right (ᘁd : A) n.unop (leftDualUnitIso B).inv
  triangle_right c n := by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp]
    exact BimoduleCategory.middleAssocIso_hom_unit_left (leftDualUnitIso A).inv n.unop (ᘁc : B)

end TensorCat
