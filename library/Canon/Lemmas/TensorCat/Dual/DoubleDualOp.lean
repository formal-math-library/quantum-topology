/-
A finite bimodule category is equivalent to the left dual of its right dual.
-/
import Canon.Lemmas.CategoryTheory.DoubleDualIso
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.Dual.DualOp
import Canon.Lemmas.TensorCat.Dual.DualOpRight
import Canon.TensorCat.BimoduleBalanced

/-!
# The left dual of the right dual of a bimodule category

Let `M` be a bimodule category over rigid monoidal categories `A`, acting on the left, and
`B`, acting on the right. Its opposite category carries two bimodule structures over `B` and
`A`: the one twisted by left duals (`TensorCat.dualOpLeftAction`) and the one twisted by
right duals (`TensorCat.dualOpLeftAction'`). Twisting `Mᵒᵖ` by right duals and then `Mᵒᵖᵒᵖ`
by left duals gives back a bimodule category over `A` and `B`, with
`a ⊙ₗ op (op m) = op (op ((ᘁa)ᘁ ⊙ₗ m))` and `op (op m) ⊙ᵣ b = op (op (m ⊙ᵣ (ᘁb)ᘁ))`.

The functor `unopUnop M : Mᵒᵖᵒᵖ ⥤ M` is a bimodule functor: its lineators are the actions
of the isomorphisms `(ᘁa)ᘁ ≅ a` (`CategoryTheory.doubleDualIso`), which are natural and
compatible with tensor products and units. It is an equivalence of categories, hence an
equivalence of bimodule categories.

## Main definitions

* `TensorCat.doubleDualOpLeftAction`, `TensorCat.doubleDualOpRightAction`,
  `TensorCat.doubleDualOpBimoduleCategory`: the bimodule structure of `Mᵒᵖᵒᵖ`.
* `TensorCat.unopUnopLeftLinear`, `TensorCat.unopUnopRightLinear`: the lineators of
  `unopUnop M`.
* `TensorCat.FinBimodCat.dualOpDualOp'Hom N`: the 2-morphism `N.dualOp'.dualOp ⟶ N` of finite
  bimodule categories with underlying functor `unopUnop`.

## Main statements

* `TensorCat.FinBimodCat.nonempty_equivalence_dualOp_dualOp'`: a finite bimodule category `N`
  is equivalent to `N.dualOp'.dualOp`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat

section DoubleDual

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable (A B M : Type u) [Category.{v} A] [MonoidalCategory A] [RigidCategory A]
  [Category.{v} B] [MonoidalCategory B] [RigidCategory B] [Category.{v} M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]

/-- The left action of a rigid monoidal category `A` on `Mᵒᵖᵒᵖ`, for a category `M` on which
`A` acts on the left: the twist by left duals of the right action of `A` on `Mᵒᵖ` by right
duals, `a ⊙ₗ op (op m) = op (op ((ᘁa)ᘁ ⊙ₗ m))`. -/
@[reducible]
def doubleDualOpLeftAction : MonoidalLeftAction A Mᵒᵖᵒᵖ :=
  letI := dualOpRightAction' A M
  dualOpLeftAction A Mᵒᵖ

/-- The right action of a rigid monoidal category `B` on `Mᵒᵖᵒᵖ`, for a category `M` on which
`B` acts on the right: the twist by left duals of the left action of `B` on `Mᵒᵖ` by right
duals, `op (op m) ⊙ᵣ b = op (op (m ⊙ᵣ (ᘁb)ᘁ))`. -/
@[reducible]
def doubleDualOpRightAction : MonoidalRightAction B Mᵒᵖᵒᵖ :=
  letI := dualOpLeftAction' B M
  dualOpRightAction B Mᵒᵖ

attribute [local instance] doubleDualOpLeftAction doubleDualOpRightAction

/-- For a bimodule category `M` over rigid monoidal categories `A` and `B`, the category
`Mᵒᵖᵒᵖ` with the two actions twisted by right duals and then by left duals is a bimodule
category over `A` and `B`. -/
@[reducible]
def doubleDualOpBimoduleCategory : BimoduleCategory A B Mᵒᵖᵒᵖ :=
  letI := dualOpRightAction' A M
  letI := dualOpLeftAction' B M
  letI := dualOpBimoduleCategory' A B M
  dualOpBimoduleCategory B A Mᵒᵖ

attribute [local instance] doubleDualOpBimoduleCategory

/-- The functor `unopUnop M : Mᵒᵖᵒᵖ ⥤ M` commutes with the left actions of `A`: the lineator
`(ᘁa)ᘁ ⊙ₗ m ≅ a ⊙ₗ m` is the action of the isomorphism `(ᘁa)ᘁ ≅ a`. The associativity and
the unit law say that this isomorphism is compatible with tensor products and with the unit
object. -/
@[reducible]
def unopUnopLeftLinear : (unopUnop M).LeftLinear A :=
  leftLinearOfLineator (unopUnop M)
    (fun a x => (MonoidalLeftAction.actionRight (C := A) x.unop.unop).mapIso (doubleDualIso a))
    (fun {a a'} f x => by
      change ((ᘁf)ᘁ) ⊵ₗ x.unop.unop ≫ (doubleDualIso a').hom ⊵ₗ x.unop.unop =
        (doubleDualIso a).hom ⊵ₗ x.unop.unop ≫ f ⊵ₗ x.unop.unop
      rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
        doubleDualIso_hom_naturality])
    (fun a {x y} f => by
      change ((ᘁa : A)ᘁ : A) ⊴ₗ f.unop.unop ≫ (doubleDualIso a).hom ⊵ₗ y.unop.unop =
        (doubleDualIso a).hom ⊵ₗ x.unop.unop ≫ a ⊴ₗ f.unop.unop
      exact MonoidalLeftAction.action_exchange _ _)
    (fun a c x => by
      have key := MonoidalLeftAction.actionAssocIso_hom_naturality (doubleDualIso a).hom
        (doubleDualIso c).hom (𝟙 x.unop.unop)
      rw [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id,
        MonoidalLeftAction.actionHom_def] at key
      change (doubleDualIso (a ⊗ c)).hom ⊵ₗ x.unop.unop ≫ (αₗ a c x.unop.unop).hom =
        (((leftDualTensorIso a c).inv)ᘁ ⊵ₗ x.unop.unop ≫
          (rightDualTensorIso (ᘁc : A) (ᘁa : A)).hom ⊵ₗ x.unop.unop ≫
            (αₗ ((ᘁa : A)ᘁ : A) ((ᘁc : A)ᘁ : A) x.unop.unop).hom) ≫
          (doubleDualIso a).hom ⊵ₗ (((ᘁc : A)ᘁ : A) ⊙ₗ x.unop.unop) ≫
            a ⊴ₗ ((doubleDualIso c).hom ⊵ₗ x.unop.unop)
      rw [← doubleDualIso_hom_tensor a c, MonoidalLeftAction.comp_actionHomLeft,
        MonoidalLeftAction.comp_actionHomLeft]
      simp only [Category.assoc]
      rw [key])
    (fun x => by
      change (doubleDualIso (𝟙_ A)).hom ⊵ₗ x.unop.unop ≫ (λₗ[A] x.unop.unop).hom =
        ((leftDualUnitIso A).inv)ᘁ ⊵ₗ x.unop.unop ≫ (rightDualUnitIso A).hom ⊵ₗ x.unop.unop ≫
          (λₗ[A] x.unop.unop).hom
      rw [← doubleDualIso_hom_unit, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
      rfl)

/-- The functor `unopUnop M : Mᵒᵖᵒᵖ ⥤ M` commutes with the right actions of `B`: the lineator
`m ⊙ᵣ (ᘁb)ᘁ ≅ m ⊙ᵣ b` is the action of the isomorphism `(ᘁb)ᘁ ≅ b`. -/
@[reducible]
def unopUnopRightLinear : (unopUnop M).RightLinear B :=
  rightLinearOfLineator (unopUnop M)
    (fun x b => (MonoidalRightAction.actionLeft (C := B) x.unop.unop).mapIso (doubleDualIso b))
    (fun x {b b'} f => by
      change x.unop.unop ⊴ᵣ ((ᘁf)ᘁ) ≫ x.unop.unop ⊴ᵣ (doubleDualIso b').hom =
        x.unop.unop ⊴ᵣ (doubleDualIso b).hom ≫ x.unop.unop ⊴ᵣ f
      rw [← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp,
        doubleDualIso_hom_naturality])
    (fun {x y} f b => by
      change f.unop.unop ⊵ᵣ ((ᘁb : B)ᘁ : B) ≫ y.unop.unop ⊴ᵣ (doubleDualIso b).hom =
        x.unop.unop ⊴ᵣ (doubleDualIso b).hom ≫ f.unop.unop ⊵ᵣ b
      exact (MonoidalRightAction.action_exchange _ _).symm)
    (fun x b c => by
      have key := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 x.unop.unop)
        (doubleDualIso b).hom (doubleDualIso c).hom
      rw [MonoidalRightAction.id_actionHom, MonoidalRightAction.id_actionHom,
        MonoidalRightAction.actionHom_def'] at key
      change x.unop.unop ⊴ᵣ (doubleDualIso (b ⊗ c)).hom ≫ (αᵣ x.unop.unop b c).hom =
        (x.unop.unop ⊴ᵣ ((leftDualTensorIso b c).inv)ᘁ ≫
          x.unop.unop ⊴ᵣ (rightDualTensorIso (ᘁc : B) (ᘁb : B)).hom ≫
            (αᵣ x.unop.unop ((ᘁb : B)ᘁ : B) ((ᘁc : B)ᘁ : B)).hom) ≫
          (x.unop.unop ⊙ᵣ ((ᘁb : B)ᘁ : B)) ⊴ᵣ (doubleDualIso c).hom ≫
            (x.unop.unop ⊴ᵣ (doubleDualIso b).hom) ⊵ᵣ c
      rw [← doubleDualIso_hom_tensor b c, MonoidalRightAction.actionHomRight_comp,
        MonoidalRightAction.actionHomRight_comp]
      simp only [Category.assoc]
      rw [key])
    (fun x => by
      change x.unop.unop ⊴ᵣ (doubleDualIso (𝟙_ B)).hom ≫ (ρᵣ[B] x.unop.unop).hom =
        x.unop.unop ⊴ᵣ ((leftDualUnitIso B).inv)ᘁ ≫
          x.unop.unop ⊴ᵣ (rightDualUnitIso B).hom ≫ (ρᵣ[B] x.unop.unop).hom
      rw [← doubleDualIso_hom_unit, MonoidalRightAction.actionHomRight_comp, Category.assoc]
      rfl)

attribute [local instance] unopUnopLeftLinear unopUnopRightLinear

open Functor.OplaxLeftLinear Functor.OplaxRightLinear in
/-- The lineators of `unopUnop M : Mᵒᵖᵒᵖ ⥤ M` for the left action of `A` and for the right
action of `B` are compatible with the middle associators: this is the naturality of the
middle associator of `M` along the isomorphisms `(ᘁa)ᘁ ≅ a` and `(ᘁb)ᘁ ≅ b`. -/
theorem unopUnop_middle (a : A) (x : Mᵒᵖᵒᵖ) (b : B) :
    (unopUnop M).map (BimoduleCategory.middleAssocIso a x b).hom ≫
        δₗ (unopUnop M) a (x ⊙ᵣ b) ≫ a ⊴ₗ δᵣ (unopUnop M) x b =
      δᵣ (unopUnop M) (a ⊙ₗ x) b ≫ δₗ (unopUnop M) a x ⊵ᵣ b ≫
        (BimoduleCategory.middleAssocIso a ((unopUnop M).obj x) b).hom := by
  have key := BimoduleCategory.middleAssocIso_hom_naturality (doubleDualIso a).hom
    (𝟙 x.unop.unop) (doubleDualIso b).hom
  rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_def',
    MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_def, Category.assoc] at key
  exact key.symm

end DoubleDual

namespace FinBimodCat

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k}

attribute [local instance] FinTensorCat.rigidCategory

/-- The comparison of the left dual of the right dual of a finite bimodule category `N` with
`N`: the 2-morphism `N.dualOp'.dualOp ⟶ N` whose underlying functor is
`unopUnop : Nᵒᵖᵒᵖ ⥤ N`, with lineators the actions of the isomorphisms `(ᘁa)ᘁ ≅ a` and
`(ᘁb)ᘁ ≅ b`. -/
noncomputable def dualOpDualOp'Hom (N : FinBimodCat k A B) : N.dualOp'.dualOp ⟶ N :=
  { toFunctor := unopUnop N.carrier
    leftLinear := unopUnopLeftLinear A.carrier N.carrier
    rightLinear := unopUnopRightLinear B.carrier N.carrier
    isRightExactLinear :=
      ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, (inferInstance : PreservesFiniteColimits (unopUnop N.carrier))⟩
    middle := unopUnop_middle A.carrier B.carrier N.carrier }

/-- A finite bimodule category `N` is equivalent to the left dual of its right dual: the
opposite of the opposite category, with `a ⊙ₗ op (op n) = op (op ((ᘁa)ᘁ ⊙ₗ n))` and
`op (op n) ⊙ᵣ b = op (op (n ⊙ᵣ (ᘁb)ᘁ))`. The equivalence is `unopUnop`, a bimodule functor
through the isomorphisms `(ᘁa)ᘁ ≅ a` of the right dual of a left dual with the object. -/
theorem nonempty_equivalence_dualOp_dualOp' (N : FinBimodCat k A B) :
    Nonempty (Bicategory.Equivalence N.dualOp'.dualOp N) := by
  obtain ⟨U', ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence N.dualOpDualOp'Hom
    (inferInstanceAs (unopUnop N.carrier).IsEquivalence)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩

end FinBimodCat

end TensorCat
