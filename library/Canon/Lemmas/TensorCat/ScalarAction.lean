import Canon.Lemmas.TensorCat.Orbit.Basic
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Sign characters on objects with an action of `ℤˣ`, and the central involution of a boson

For a linear category `C` and a character `χ : ℤˣ →* k`, every object of `C` carries the action
of `ℤˣ` through `χ`; this gives an additive functor from `C` to the category `Action C ℤˣ`,
and characters multiply under tensor products.

A *boson* of a braided monoidal category `C` is an object `Z` with an associative isomorphism
`Z ⊗ Z ≅ 𝟙` whose braiding with itself is trivial.  On `Action C ℤˣ` it gives a central
involution in the sense of `TensorCat.CentralInvolution`: the object `Z` with the trivial
action, whose half-braiding with `W` is the braiding of `C` after the action of `-1` on `W`.

## Main definitions

* `TensorCat.scalarAction χ V`, `TensorCat.IsScalarAction χ W`, `TensorCat.scalarActionFunctor χ`:
  objects on which `ℤˣ` acts through the character `χ`.
* `TensorCat.Boson C`: bosons of a braided monoidal category.
* `TensorCat.Center.ofBraidedRev X`: the object `X` in the Drinfeld centre, with the inverse
  braidings as half-braiding.
* `TensorCat.Boson.involution b`: the central involution of `Action C ℤˣ` given by a boson.
* `TensorCat.hat χ X`: the object of the centre of `Action C ℤˣ` built from `X` and `χ`.

## Main results

* `TensorCat.IsScalarAction.tensor`: characters multiply under tensor products.
* `TensorCat.hat_centralizes`: if the double braiding of the boson `Z` with `X` is the scalar
  `χ (-1)`, then `hat χ X` centralises the central involution of the boson.
* `TensorCat.hat_monodromy`: the two tensor factors of `hat χ X` centralise each other.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The object `V` of a linear category with the group `ℤˣ` acting through the character `χ`:
the element `g` acts by the scalar `χ g`. -/
def scalarAction (χ : ℤˣ →* k) (V : C) : Action C ℤˣ where
  V := V
  ρ :=
    { toFun := fun g => χ g • 𝟙 V
      map_one' := by rw [map_one, one_smul]; rfl
      map_mul' := fun g h => by
        rw [map_mul, End.mul_def, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
          smul_smul, mul_comm] }

/-- The group `ℤˣ` acts on the object `W` through the character `χ`. -/
def IsScalarAction (χ : ℤˣ →* k) (W : Action C ℤˣ) : Prop :=
  ∀ g : ℤˣ, W.ρ g = χ g • 𝟙 W.V

/-- The group `ℤˣ` acts on `scalarAction χ V` through the character `χ`. -/
theorem isScalarAction_scalarAction (χ : ℤˣ →* k) (V : C) :
    IsScalarAction χ (scalarAction χ V) := fun _ => rfl

/-- The trivial action is the action through the trivial character. -/
theorem isScalarAction_one (V : C) : IsScalarAction (1 : ℤˣ →* k) (⟨V, 1⟩ : Action C ℤˣ) :=
  fun g => by
    change (1 : End V) = (1 : ℤˣ →* k) g • 𝟙 V
    rw [MonoidHom.one_apply, one_smul]
    rfl

/-- Between two objects on which `ℤˣ` acts through the same character, every
morphism of the underlying objects is equivariant. -/
def homEquivOfIsScalarAction {χ : ℤˣ →* k} {W W' : Action C ℤˣ} (h : IsScalarAction χ W)
    (h' : IsScalarAction χ W') : (W ⟶ W') ≃ₗ[k] (W.V ⟶ W'.V) where
  toFun f := f.hom
  invFun f := ⟨f, fun g => by
    rw [h g, h' g, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The functor equipping every object with the action of `ℤˣ` through the character `χ`. -/
def scalarActionFunctor (χ : ℤˣ →* k) : C ⥤ Action C ℤˣ where
  obj := scalarAction χ
  map f := (homEquivOfIsScalarAction (isScalarAction_scalarAction χ _)
    (isScalarAction_scalarAction χ _)).symm f

/-- The functor `scalarActionFunctor χ` is additive. -/
instance (χ : ℤˣ →* k) : (scalarActionFunctor (C := C) χ).Additive where

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Characters multiply under tensor products. -/
theorem IsScalarAction.tensor {χ χ' : ℤˣ →* k} {W W' : Action C ℤˣ} (h : IsScalarAction χ W)
    (h' : IsScalarAction χ' W') : IsScalarAction (χ * χ') (W ⊗ W') := fun g => by
  change W.ρ g ⊗ₘ W'.ρ g = (χ * χ') g • 𝟙 (W.V ⊗ W'.V)
  rw [h g, h' g, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, id_whiskerRight,
    whiskerLeft_id, Category.id_comp, smul_smul, MonoidHom.mul_apply, mul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The unit object carries the action through the trivial character. -/
theorem isScalarAction_unit : IsScalarAction (1 : ℤˣ →* k) (𝟙_ (Action C ℤˣ)) := fun g => by
  change 𝟙 (𝟙_ C) = (1 : ℤˣ →* k) g • 𝟙 (𝟙_ C)
  rw [MonoidHom.one_apply, one_smul]

end Scalar

section Units

variable {C : Type u} [Category.{v} C]

/-- The actions of two elements of `ℤˣ` commute. -/
theorem ρ_comp_comm (W : Action C ℤˣ) (g h : ℤˣ) :
    W.ρ g ≫ W.ρ h = W.ρ h ≫ W.ρ g := by
  rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, mul_comm]

/-- The action of `-1` is an involution. -/
theorem ρ_neg_one_comp_self (W : Action C ℤˣ) : W.ρ (-1) ≫ W.ρ (-1) = 𝟙 W.V := by
  rw [← End.mul_def, ← map_mul]
  simp

end Units

section Boson

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A boson of a braided monoidal category: an object `Z` with an isomorphism `ι : Z ⊗ Z ≅ 𝟙`
that is associative and such that the braiding of `Z` with itself is the identity. -/
structure Boson where
  /-- The object. -/
  Z : C
  /-- The isomorphism from the square of the object to the unit object. -/
  ι : Z ⊗ Z ≅ 𝟙_ C
  /-- The braiding of the object with itself is trivial. -/
  braiding_self : (β_ Z Z).hom = 𝟙 (Z ⊗ Z)
  /-- The two ways of contracting two of three factors agree. -/
  assoc : ι.hom ▷ Z ≫ (λ_ Z).hom = (α_ Z Z Z).hom ≫ Z ◁ ι.hom ≫ (ρ_ Z).hom

variable {C}

/-- An object of a braided category as an object of the Drinfeld centre, with the inverse
braidings `(β_ W X)⁻¹ : X ⊗ W ≅ W ⊗ X` as half-braiding. -/
def Center.ofBraidedRev (X : C) : Center C :=
  ⟨X,
    { β := fun W => (β_ W X).symm
      monoidal := fun U U' => BraidedCategory.braiding_tensor_left_inv U U' X
      naturality := fun f => BraidedCategory.braiding_inv_naturality_right X f }⟩

/-- The braiding of an object `Z` with a tensor product, after endomorphisms of the two
factors, is the composite of the braidings with the factors after these endomorphisms. -/
theorem whiskerLeft_tensorHom_comp_braiding (Z : C) {U U' : C} (f : U ⟶ U) (f' : U' ⟶ U') :
    Z ◁ (f ⊗ₘ f') ≫ (β_ Z (U ⊗ U')).hom =
      (α_ Z U U').inv ≫ (Z ◁ f ≫ (β_ Z U).hom) ▷ U' ≫ (α_ U Z U').hom ≫
        U ◁ (Z ◁ f' ≫ (β_ Z U').hom) ≫ (α_ U U' Z).inv := by
  have hx : ((β_ Z U).hom ≫ f ▷ Z) ▷ U' ≫ (α_ U Z U').hom ≫ U ◁ ((β_ Z U').hom ≫ f' ▷ Z) =
      (β_ Z U).hom ▷ U' ≫ (α_ U Z U').hom ≫ U ◁ (β_ Z U').hom ≫ f ▷ (U' ⊗ Z) ≫
        U ◁ (f' ▷ Z) := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, whiskerLeft_comp,
      ← whisker_exchange_assoc]
  rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_naturality_right,
    BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom,
    tensorHom_def, reassoc_of% hx]
  monoidal

/-- Two copies of an object `Z` braided past `W`, each after an involution `r` of `W`, and then
contracted by `ι : Z ⊗ Z ⟶ 𝟙`, give the contraction followed by the unitors. -/
theorem braiding_comp_braiding_comp_whiskerLeft (Z : C) (ι : Z ⊗ Z ⟶ 𝟙_ C) {W : C} (r : W ⟶ W)
    (hr : r ≫ r = 𝟙 W) :
    (α_ Z Z W).hom ≫ Z ◁ (Z ◁ r ≫ (β_ Z W).hom) ≫ (α_ Z W Z).inv ≫
        (Z ◁ r ≫ (β_ Z W).hom) ▷ Z ≫ (α_ W Z Z).hom ≫ W ◁ ι =
      ι ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv := by
  have h1 : ι ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv = (β_ (Z ⊗ Z) W).hom ≫ W ◁ ι := by
    rw [← braiding_tensorUnit_left, BraidedCategory.braiding_naturality_left]
  have key : (Z ⊗ Z) ◁ r ≫ (ι ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv) ≫ r ▷ 𝟙_ C =
      ι ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv := by
    rw [Category.assoc, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
      ← rightUnitor_inv_naturality, reassoc_of% hr]
  have hx : (Z ◁ r ≫ (β_ Z W).hom) ▷ Z ≫ (α_ W Z Z).hom ≫ W ◁ ι =
      (β_ Z W).hom ▷ Z ≫ (α_ W Z Z).hom ≫ W ◁ ι ≫ r ▷ 𝟙_ C := by
    rw [BraidedCategory.braiding_naturality_right, comp_whiskerRight, Category.assoc,
      associator_naturality_left_assoc, whisker_exchange]
  rw [hx, ← key, h1, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- The central involution of the category of objects with an action of `ℤˣ` given by a boson
`Z`: the object `Z` with the trivial action, whose half-braiding at `W` is the braiding
`Z ⊗ W ≅ W ⊗ Z` composed with the action of `-1` on `W`. -/
def Boson.involution (b : Boson C) : CentralInvolution (Action C ℤˣ) where
  Z := ⟨⟨b.Z, 1⟩,
    { β := fun W => Action.mkIso (whiskerLeftIso b.Z (W.ρAut (-1)) ≪≫ β_ b.Z W.V) (fun g => by
        change (𝟙 b.Z ⊗ₘ W.ρ g) ≫ b.Z ◁ W.ρ (-1) ≫ (β_ b.Z W.V).hom =
          (b.Z ◁ W.ρ (-1) ≫ (β_ b.Z W.V).hom) ≫ (W.ρ g ⊗ₘ 𝟙 b.Z)
        rw [id_tensorHom, tensorHom_id, ← whiskerLeft_comp_assoc, ρ_comp_comm W g (-1),
          whiskerLeft_comp_assoc, Category.assoc, BraidedCategory.braiding_naturality_right])
      monoidal := fun U U' => by
        apply Action.Hom.ext
        have h := whiskerLeft_tensorHom_comp_braiding b.Z (U.ρ (-1)) (U'.ρ (-1))
        simp only [Action.comp_hom, Action.mkIso_hom_hom, Iso.trans_hom,
          Action.associator_inv_hom, Action.associator_hom_hom, Action.whiskerRight_hom,
          Action.whiskerLeft_hom, Action.tensorObj_V]
        exact h
      naturality := fun {U U'} f => by
        apply Action.Hom.ext
        change b.Z ◁ f.hom ≫ b.Z ◁ U'.ρ (-1) ≫ (β_ b.Z U'.V).hom =
          (b.Z ◁ U.ρ (-1) ≫ (β_ b.Z U.V).hom) ≫ f.hom ▷ b.Z
        rw [← whiskerLeft_comp_assoc, ← f.comm, whiskerLeft_comp_assoc, Category.assoc,
          BraidedCategory.braiding_naturality_right] }⟩
  ι := Action.mkIso b.ι (fun g => by
    change (𝟙 b.Z ⊗ₘ 𝟙 b.Z) ≫ b.ι.hom = b.ι.hom ≫ 𝟙 (𝟙_ C)
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id])
  braiding_self := by
    apply Action.Hom.ext
    change b.Z ◁ 𝟙 b.Z ≫ (β_ b.Z b.Z).hom = 𝟙 (b.Z ⊗ b.Z)
    rw [whiskerLeft_id, Category.id_comp, b.braiding_self]
  assoc := by
    apply Action.Hom.ext
    simp only [Action.comp_hom, Action.mkIso_hom_hom, Action.associator_hom_hom,
      Action.whiskerRight_hom, Action.whiskerLeft_hom, Action.leftUnitor_hom_hom,
      Action.rightUnitor_hom_hom]
    exact b.assoc
  central := fun W => by
    apply Action.Hom.ext
    have h := (braiding_comp_braiding_comp_whiskerLeft b.Z b.ι.hom (W.ρ (-1))
      (ρ_neg_one_comp_self W)).symm
    simp only [Action.comp_hom, Action.mkIso_hom_hom, Iso.trans_hom,
      Action.associator_inv_hom, Action.associator_hom_hom, Action.whiskerRight_hom,
      Action.whiskerLeft_hom, Action.leftUnitor_hom_hom, Action.rightUnitor_inv_hom]
    exact h

/-- The contraction of the central involution of a boson is the contraction of the boson. -/
theorem Boson.involution_ι_hom_hom (b : Boson C) : b.involution.ι.hom.hom = b.ι.hom := rfl

end Boson

section Hat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The object of the centre of the category of objects with an action of `ℤˣ` built from an
object `X` and a character `χ`: the tensor product of `X` with the action through `χ` and the
braiding as half-braiding, and of `X` with the trivial action and the inverse braiding as
half-braiding. -/
noncomputable def hat (χ : ℤˣ →* k) (X : C) : Center (Action C ℤˣ) :=
  (Center.ofBraided (Action C ℤˣ)).obj (scalarAction χ X) ⊗ Center.ofBraidedRev ⟨X, 1⟩

/-- If the double braiding of `Z` with `X` is the scalar `c`, then braiding `Z` backwards
past the second factor of `X ⊗ X` and forwards past the first, and then braiding it back past
both after multiplying the first factor by `c`, is the scalar `c * c`. -/
theorem braiding_conj_smul_comp_braiding [MonoidalPreadditive C] [MonoidalLinear k C] (Z X : C)
    (c : k) (hmon : (β_ Z X).hom ≫ (β_ X Z).hom = c • 𝟙 (Z ⊗ X)) :
    ((α_ X X Z).hom ≫ X ◁ (β_ Z X).inv ≫ (α_ X Z X).inv ≫ (β_ X Z).hom ▷ X ≫
        (α_ Z X X).hom) ≫ Z ◁ ((c • 𝟙 X) ⊗ₘ 𝟙 X) ≫ (β_ Z (X ⊗ X)).hom =
      (c * c) • 𝟙 ((X ⊗ X) ⊗ Z) := by
  have hmon' : (β_ X Z).hom ≫ (β_ Z X).hom = c • 𝟙 (X ⊗ Z) := by
    rw [← cancel_epi (β_ Z X).hom, reassoc_of% hmon, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have h1 : Z ◁ ((c • 𝟙 X) ⊗ₘ 𝟙 X) = c • 𝟙 (Z ⊗ (X ⊗ X)) := by
    rw [tensorHom_id, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id]
  have h2 : (β_ X Z).hom ▷ X ≫ (α_ Z X X).hom ≫ (α_ Z X X).inv ≫ (β_ Z X).hom ▷ X =
      c • 𝟙 ((X ⊗ Z) ⊗ X) := by
    rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight, hmon', MonoidalLinear.smul_whiskerRight,
      id_whiskerRight]
  have h3 : ((α_ X X Z).hom ≫ X ◁ (β_ Z X).inv ≫ (α_ X Z X).inv ≫ (β_ X Z).hom ▷ X ≫
      (α_ Z X X).hom) ≫ (α_ Z X X).inv ≫ (β_ Z X).hom ▷ X ≫ (α_ X Z X).hom ≫
        X ◁ (β_ Z X).hom ≫ (α_ X X Z).inv = c • 𝟙 ((X ⊗ X) ⊗ Z) := by
    simp only [Category.assoc]
    rw [reassoc_of% h2, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
      Category.id_comp, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
  rw [h1, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    BraidedCategory.braiding_tensor_right_hom, h3, smul_smul]

/-- If the double braiding of the boson `Z` with `X` is the scalar `χ (-1)`, the
object `hat χ X` centralises the central involution of the boson. -/
theorem hat_centralizes [MonoidalPreadditive C] [MonoidalLinear k C] (b : Boson C)
    (χ : ℤˣ →* k) (X : C)
    (hmon : (β_ b.Z X).hom ≫ (β_ X b.Z).hom = χ (-1) • 𝟙 (b.Z ⊗ X)) :
    ((hat χ X).2.β b.involution.Z.1).hom ≫ (b.involution.Z.2.β (hat χ X).1).hom =
      𝟙 ((hat χ X).1 ⊗ b.involution.Z.1) := by
  have e0 : ((hat χ X).2.β b.involution.Z.1).hom =
      (α_ (scalarAction χ X) (⟨X, 1⟩ : Action C ℤˣ) b.involution.Z.1).hom ≫
        scalarAction χ X ◁ (β_ b.involution.Z.1 (⟨X, 1⟩ : Action C ℤˣ)).inv ≫
          (α_ (scalarAction χ X) b.involution.Z.1 (⟨X, 1⟩ : Action C ℤˣ)).inv ≫
            (β_ (scalarAction χ X) b.involution.Z.1).hom ▷ (⟨X, 1⟩ : Action C ℤˣ) ≫
              (α_ b.involution.Z.1 (scalarAction χ X) (⟨X, 1⟩ : Action C ℤˣ)).hom := rfl
  have e1 : ((hat χ X).2.β b.involution.Z.1).hom.hom =
      (α_ X X b.Z).hom ≫ X ◁ (β_ b.Z X).inv ≫ (α_ X b.Z X).inv ≫ (β_ X b.Z).hom ▷ X ≫
        (α_ b.Z X X).hom := by
    rw [e0]
    simp only [Action.comp_hom, Action.associator_hom_hom, Action.associator_inv_hom,
      Action.whiskerLeft_hom, Action.whiskerRight_hom, Action.β_hom_hom, Action.β_inv_hom]
    rfl
  have e2 : (b.involution.Z.2.β (hat χ X).1).hom.hom =
      b.Z ◁ ((χ (-1) • 𝟙 X) ⊗ₘ 𝟙 X) ≫ (β_ b.Z (X ⊗ X)).hom := rfl
  apply Action.Hom.ext
  rw [Action.comp_hom, e1, e2]
  refine (braiding_conj_smul_comp_braiding b.Z X (χ (-1)) hmon).trans ?_
  rw [← map_mul, neg_mul_neg, one_mul, map_one, one_smul]
  rfl

/-- The two factors of `hat χ X` centralise each other in the centre. -/
theorem hat_monodromy (χ : ℤˣ →* k) (X : C) :
    (β_ ((Center.ofBraided (Action C ℤˣ)).obj (scalarAction χ X))
        (Center.ofBraidedRev (⟨X, 1⟩ : Action C ℤˣ))).hom ≫
      (β_ (Center.ofBraidedRev (⟨X, 1⟩ : Action C ℤˣ))
        ((Center.ofBraided (Action C ℤˣ)).obj (scalarAction χ X))).hom = 𝟙 _ := by
  apply Center.ext
  exact (β_ (scalarAction χ X) (⟨X, 1⟩ : Action C ℤˣ)).hom_inv_id

end Hat

end TensorCat


