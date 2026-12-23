/-
The skeletal pointed category of a group as a bimodule category over itself: its tensor
product is right exact and linear in each variable, and the identity functor can be given
lineators twisted by a character.
-/
import Canon.Lemmas.TensorCat.PointedSkelRigid
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# The pointed category of a group as a regular bimodule category

For a group `G` and a field `k`, the skeletal pointed category `TensorCat.PointedSkel k G`
is rigid, so its tensor product is right exact and linear in each variable. Acting on itself
from both sides it is a bimodule category in which every equation between morphisms is an
equation between scalars. This makes it a convenient place to test notions about bimodule
categories.

* `TensorCat.PointedSkel.isRightExactBilinear_leftAction`,
  `TensorCat.PointedSkel.isRightExactBilinear_rightAction`: the two actions are right exact
  and linear in each variable.
* `TensorCat.PointedSkel.twistedId χ`: the identity functor as a bimodule functor whose left
  lineator at `c` is the scalar `χ c`, for a character `χ` of `G`.
* `TensorCat.PointedSkel.signChar`: the character of the group of units of `ℤ` with values
  `1` and `-1` in `ℚ`.
-/

namespace TensorCat

namespace PointedSkel

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w u

section Rigid

variable {k : Type w} [CommRing k] {G : Type u} [Group G]

/-- The object labelled by the inverse element is also a left dual: the pairing in the other
order, again with evaluation and coevaluation of scalar `1`. -/
@[instance_reducible]
def exactPairingInv (X : PointedSkel k G) : ExactPairing (⟨X.as⁻¹⟩ : PointedSkel k G) X where
  coevaluation' := ofScalar (by simp) 1
  evaluation' := ofScalar (by simp) 1
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

/-- The pointed category of a group is rigid: every object has a right dual and a left dual,
both labelled by the inverse element. -/
theorem nonempty_rigidCategory : Nonempty (RigidCategory (PointedSkel k G)) :=
  ⟨{ toRightRigidCategory := inferInstance
     toLeftRigidCategory :=
      { leftDual := fun X => { leftDual := ⟨X.as⁻¹⟩, exact := exactPairingInv X } } }⟩

end Rigid

section Bilinear

variable (k : Type w) [Field k] (G : Type u) [Group G]

/-- The tensor product of the pointed category of a group, as the left action of the
category on itself, is right exact and linear in each variable. -/
theorem isRightExactBilinear_leftAction :
    IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (PointedSkel k G) (PointedSkel k G)) :=
  isRightExactBilinear_curriedTensor_of_rigid k (PointedSkel k G) nonempty_rigidCategory

/-- The tensor product of the pointed category of a group, as the right action of the
category on itself, is right exact and linear in each variable. -/
theorem isRightExactBilinear_rightAction :
    IsRightExactBilinear k
      (MonoidalRightAction.curriedAction (PointedSkel k G) (PointedSkel k G)) :=
  ⟨(isRightExactBilinear_leftAction k G).2, (isRightExactBilinear_leftAction k G).1⟩

end Bilinear

section Scalars

variable {k : Type w} [CommRing k] {G : Type u} [Monoid G]

@[simp] theorem leftActionObj_as (X Y : PointedSkel k G) : (X ⊙ₗ Y).as = X.as * Y.as := rfl

@[simp] theorem rightActionObj_as (X Y : PointedSkel k G) : (X ⊙ᵣ Y).as = X.as * Y.as := rfl

@[simp] theorem leftActionHomLeft_val {X X' : PointedSkel k G} (f : X ⟶ X')
    (Y : PointedSkel k G) : (f ⊵ₗ Y).1 = f.1 := rfl

@[simp] theorem leftActionHomRight_val (X : PointedSkel k G) {Y Y' : PointedSkel k G}
    (f : Y ⟶ Y') : (X ⊴ₗ f).1 = f.1 := rfl

@[simp] theorem rightActionHomLeft_val {X X' : PointedSkel k G} (f : X ⟶ X')
    (Y : PointedSkel k G) : (f ⊵ᵣ Y).1 = f.1 := rfl

@[simp] theorem rightActionHomRight_val (X : PointedSkel k G) {Y Y' : PointedSkel k G}
    (f : Y ⟶ Y') : (X ⊴ᵣ f).1 = f.1 := rfl

@[simp] theorem leftActionHom_val {X X' Y Y' : PointedSkel k G} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊙ₗₘ g).1 = f.1 * g.1 := rfl

@[simp] theorem rightActionHom_val {X X' Y Y' : PointedSkel k G} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊙ᵣₘ g).1 = f.1 * g.1 := rfl

@[simp] theorem leftActionAssocIso_hom_val (X Y Z : PointedSkel k G) :
    (αₗ X Y Z).hom.1 = 1 := rfl

@[simp] theorem leftActionAssocIso_inv_val (X Y Z : PointedSkel k G) :
    (αₗ X Y Z).inv.1 = 1 :=
  associator_inv_val X Y Z

@[simp] theorem rightActionAssocIso_hom_val (X Y Z : PointedSkel k G) :
    (αᵣ X Y Z).hom.1 = 1 :=
  associator_inv_val X Y Z

@[simp] theorem rightActionAssocIso_inv_val (X Y Z : PointedSkel k G) :
    (αᵣ X Y Z).inv.1 = 1 := rfl

@[simp] theorem leftActionUnitIso_hom_val (X : PointedSkel k G) : (λₗ[PointedSkel k G] X).hom.1 = 1 := rfl

@[simp] theorem rightActionUnitIso_hom_val (X : PointedSkel k G) : (ρᵣ[PointedSkel k G] X).hom.1 = 1 := rfl

@[simp] theorem middleAssocIso_hom_val (X Y Z : PointedSkel k G) :
    (BimoduleCategory.middleAssocIso X Y Z).hom.1 = 1 := rfl

@[simp] theorem middleAssocIso_inv_val (X Y Z : PointedSkel k G) :
    (BimoduleCategory.middleAssocIso X Y Z).inv.1 = 1 :=
  associator_inv_val X Y Z

end Scalars

section Twist

variable {k : Type w} [Field k] {G : Type u} [Group G]

/-- The identity functor of the pointed category of a group `G` commutes with the left action
of the category on itself through the scalars of a character `χ` of `G`: the lineator
`c ⊗ m ⟶ c ⊗ m` is the scalar `χ c`. -/
@[instance_reducible]
def twistedLeftLinear (χ : G →* kˣ) :
    (𝟭 (PointedSkel k G)).LeftLinear (PointedSkel k G) where
  μₗ c m := ofScalar rfl ((χ c.as)⁻¹ : kˣ)
  δₗ c m := ofScalar rfl (χ c.as)
  μₗ_naturality_left {c c'} f d := hom_ext (by
    by_cases h : c.as = c'.as
    · simp [h, mul_comm]
    · simp [val_eq_zero f h])
  μₗ_naturality_right c _ _ f := hom_ext (by simp [mul_comm])
  μₗ_associativity c c' d := hom_ext (by simp [mul_comm])
  μₗ_unitality d := hom_ext (by simp)
  δₗ_naturality_left {c c'} f d := hom_ext (by
    by_cases h : c.as = c'.as
    · simp [h, mul_comm]
    · simp [val_eq_zero f h])
  δₗ_naturality_right c _ _ f := hom_ext (by simp [mul_comm])
  δₗ_associativity c c' d := hom_ext (by simp [mul_comm])
  δₗ_unitality_inv d := hom_ext (by simp)
  μₗ_comp_δₗ c d := hom_ext (by simp)
  δₗ_comp_μₗ c d := hom_ext (by simp)

/-- The identity functor of the pointed category of a group `G`, as a bimodule functor of
the regular bimodule category with twisted lineators: the left lineator at `c` is the
scalar `χ c` of a character `χ` of `G`, and the right lineator is the identity. -/
def twistedId (χ : G →* kˣ) :
    BimoduleFunctor k (PointedSkel k G) (PointedSkel k G) (PointedSkel k G) (PointedSkel k G) where
  toFunctor := 𝟭 (PointedSkel k G)
  leftLinear := twistedLeftLinear χ
  rightLinear := rightLinearId
  isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  middle c m d := hom_ext (by
    change ((BimoduleCategory.middleAssocIso c m d).hom ≫ ofScalar rfl (χ c.as) ≫
        c ⊴ₗ 𝟙 (m ⊙ᵣ d)).1 =
      (𝟙 ((c ⊙ₗ m) ⊙ᵣ d) ≫ (ofScalar rfl (χ c.as) : c ⊙ₗ m ⟶ c ⊙ₗ m) ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso c m d).hom).1
    simp)

@[simp] theorem twistedId_obj (χ : G →* kˣ) (X : PointedSkel k G) :
    (twistedId χ).toFunctor.obj X = X := rfl

@[simp] theorem twistedId_map (χ : G →* kˣ) {X Y : PointedSkel k G} (f : X ⟶ Y) :
    (twistedId χ).toFunctor.map f = f := rfl

@[simp] theorem δₗ_twistedId_val (χ : G →* kˣ) (c m : PointedSkel k G) :
    (δₗ (twistedId χ).toFunctor c m).1 = χ c.as := rfl

@[simp] theorem δᵣ_twistedId_val (χ : G →* kˣ) (m d : PointedSkel k G) :
    (δᵣ (twistedId χ).toFunctor m d).1 = 1 := rfl

end Twist

section Sign

/-- The character of the group of units of `ℤ` with values in `ℚ`: it sends `1` to `1` and
`-1` to `-1`. -/
def signChar : ℤˣ →* ℚˣ :=
  Units.map (Int.castRingHom ℚ).toMonoidHom

/-- The sign character takes the value `-1` at `-1`. -/
theorem signChar_neg_one : ((signChar (-1) : ℚˣ) : ℚ) = -1 := by
  simp [signChar]

/-- The sign character is not trivial. -/
theorem signChar_ne_one : signChar ≠ 1 := by
  intro h
  have h1 := signChar_neg_one
  rw [h] at h1
  norm_num at h1

end Sign

end PointedSkel

end TensorCat
