/-
The action of a category of group actions on the underlying category.
-/
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.RepresentationTheory.FDRep

/-!
# The fibre action

In Mathlib's terms alone. For a monoidal category `M` and a monoid `G`, the category
`Action M G` of objects of `M` with an action of `G` acts on `M` through the forgetful functor:
`V ⊙ₗ m = V.V ⊗ m`. For `M` the category of finite-dimensional vector spaces this is the action
of the finite-dimensional representations of `G` on vector spaces through the fibre functor.

* `TensorCat.fiberAction M G`: the action, a definition and not an instance.
* `TensorCat.rhoHom V g`: the action of `g` on the underlying object of `V`, as a morphism.
* `TensorCat.actionRightForgetIso`: acting on a fixed object is the forgetful functor followed
  by a tensor product.
* `TensorCat.preservesFiniteLimits_actionRight_fdRep`,
  `TensorCat.preservesFiniteColimits_actionRight_fdRep`: for finite-dimensional
  representations the action is exact in the acting variable.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section RhoHom

variable {M : Type u} [Category.{v} M] {G : Type w} [Monoid G]

/-- The action of an element of the monoid on the underlying object, as a morphism. -/
def rhoHom (V : Action M G) (g : G) : V.V ⟶ V.V := V.ρ g

/-- The unit of the monoid acts by the identity. -/
@[simp]
theorem rhoHom_one (V : Action M G) : rhoHom V 1 = 𝟙 V.V := Action.ρ_one V

/-- A product acts by the composite: first `h`, then `g`. -/
theorem rhoHom_mul (V : Action M G) (g h : G) : rhoHom V (g * h) = rhoHom V h ≫ rhoHom V g :=
  V.ρ.map_mul g h

/-- A morphism of actions commutes with the action of every element. -/
@[reassoc]
theorem rhoHom_comm {V W : Action M G} (f : V ⟶ W) (g : G) :
    rhoHom V g ≫ f.hom = f.hom ≫ rhoHom W g := f.comm g

/-- For a group, the action of `g⁻¹` followed by that of `g` is the identity. -/
@[reassoc (attr := simp)]
theorem rhoHom_inv_comp {H : Type w} [Group H] (V : Action M H) (g : H) :
    rhoHom V g⁻¹ ≫ rhoHom V g = 𝟙 V.V := by
  rw [← rhoHom_mul, mul_inv_cancel, rhoHom_one]

/-- For a group, the action of `g` followed by that of `g⁻¹` is the identity. -/
@[reassoc (attr := simp)]
theorem rhoHom_comp_inv {H : Type w} [Group H] (V : Action M H) (g : H) :
    rhoHom V g ≫ rhoHom V g⁻¹ = 𝟙 V.V := by
  rw [← rhoHom_mul, inv_mul_cancel, rhoHom_one]

end RhoHom

section Forget

variable (M : Type u) [Category.{v} M] [MonoidalCategory M] (G : Type w) [Monoid G]

/-- The action of `Action M G` on `M` through the forgetful functor: `V ⊙ₗ m = V.V ⊗ m`, with
the associativity and unit constraints of `M`. It is a definition and not an instance. -/
@[instance_reducible]
def fiberAction : MonoidalLeftAction (Action M G) M where
  actionObj V m := V.V ⊗ m
  actionHomLeft f m := f.hom ▷ m
  actionHomRight V _ _ g := V.V ◁ g
  actionAssocIso V W m := α_ V.V W.V m
  actionUnitIso m := λ_ m
  actionHom_comp := by
    intro c c' c'' d d' d'' f₁ f₂ g₁ g₂
    simp only [Action.comp_hom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [← whisker_exchange_assoc]
  actionAssocIso_hom_naturality := by
    intro c₁ c₂ c₃ c₄ d₁ d₂ f g h
    simp [tensorHom_def]

attribute [local instance] fiberAction

variable {M G}

/-- An element acts on a tensor product of two actions by the tensor product of its
actions on the factors. -/
theorem rhoHom_tensor (V W : Action M G) (g : G) :
    rhoHom (V ⊗ W) g = rhoHom V g ⊗ₘ rhoHom W g := rfl

/-- Every element acts on the unit object by the identity. -/
@[simp]
theorem rhoHom_tensorUnit (g : G) : rhoHom (𝟙_ (Action M G)) g = 𝟙 (𝟙_ M) := rfl

variable (M G) in
/-- For the action through the forgetful functor, acting on a fixed object `m` is the forgetful
functor followed by tensoring with `m` on the right. -/
def actionRightForgetIso (m : M) :
    MonoidalLeftAction.actionRight (Action M G) m ≅ Action.forget M G ⋙ tensorRight m :=
  NatIso.ofComponents (fun V => Iso.refl (V.V ⊗ m)) (by
    intro V W f
    change f.hom ▷ m ≫ 𝟙 _ = 𝟙 _ ≫ f.hom ▷ m
    simp)

end Forget

section FDRep

variable (k : Type u) [Field k] (G : Type w) [Monoid G]

attribute [local instance] fiberAction

/-- Tensoring on the right with a finite-dimensional vector space preserves finite limits:
it is a right adjoint. -/
theorem preservesFiniteLimits_tensorRight_fgModuleCat (m : FGModuleCat.{u} k) :
    PreservesFiniteLimits (tensorRight m) := by
  let _ : RigidCategory (FGModuleCat.{u} k) := BraidedCategory.rigidCategoryOfRightRigidCategory
  have : PreservesLimitsOfSize.{0, 0} (tensorRight m) :=
    (tensorRightAdjunction (ᘁm) m).rightAdjoint_preservesLimits
  exact PreservesFiniteLimits.mk fun J _ _ => inferInstance

/-- Tensoring on the right with a finite-dimensional vector space preserves finite colimits:
it is a left adjoint. -/
theorem preservesFiniteColimits_tensorRight_vec (m : FGModuleCat.{u} k) :
    PreservesFiniteColimits (tensorRight m) := by
  have : PreservesColimitsOfSize.{0, 0} (tensorRight m) :=
    (tensorRightAdjunction m (mᘁ)).leftAdjoint_preservesColimits
  exact PreservesFiniteColimits.mk fun J _ _ => inferInstance

/-- The action of finite-dimensional representations on vector spaces through the fibre
functor preserves finite limits in the acting variable. -/
theorem preservesFiniteLimits_actionRight_fdRep (m : FGModuleCat.{u} k) :
    PreservesFiniteLimits (MonoidalLeftAction.actionRight (FDRep k G) m) := by
  have := preservesFiniteLimits_tensorRight_fgModuleCat k m
  have : PreservesFiniteLimits (Action.forget (FGModuleCat.{u} k) G ⋙ tensorRight m) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (actionRightForgetIso (FGModuleCat.{u} k) G m).symm

/-- The action of finite-dimensional representations on vector spaces through the fibre
functor preserves finite colimits in the acting variable. -/
theorem preservesFiniteColimits_actionRight_fdRep (m : FGModuleCat.{u} k) :
    PreservesFiniteColimits (MonoidalLeftAction.actionRight (FDRep k G) m) := by
  have := preservesFiniteColimits_tensorRight_vec k m
  have : PreservesFiniteColimits (Action.forget (FGModuleCat.{u} k) G ⋙ tensorRight m) :=
    comp_preservesFiniteColimits _ _
  exact preservesFiniteColimits_of_natIso (actionRightForgetIso (FGModuleCat.{u} k) G m).symm

end FDRep

end TensorCat
