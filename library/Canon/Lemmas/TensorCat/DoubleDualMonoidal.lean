/-
The double dual of a right rigid monoidal category as a monoidal functor.
-/
import Canon.TensorCat.Pivotal
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.TensorCat.TwistedPairing

/-!
# The double dual as a monoidal functor

In a right rigid monoidal category `C` the double dual `X ↦ Xᘁᘁ`, `f ↦ fᘁᘁ` is a functor, and
the comparisons `CategoryTheory.doubleDualTensorHom X Y : (X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` together with a
comparison `𝟙ᘁᘁ ⟶ 𝟙` make it a monoidal functor. This file proves the laws of that structure,
without using a pivotal structure:

* `CategoryTheory.doubleDualTensorHom_natural`: the comparisons are natural;
* `CategoryTheory.doubleDualTensorHom_associativity`: they are compatible with the associators;
* `CategoryTheory.doubleDualTensorHom_left_unitality`,
  `CategoryTheory.doubleDualTensorHom_right_unitality`: they are compatible with the unitors.

The proofs go through `CategoryTheory.doubleMate`, the double mate `X'' ⟶ Y''` of a morphism
`f : X ⟶ Y` for arbitrary exact pairings `(X, X')`, `(X', X'')`, `(Y, Y')`, `(Y', Y'')`: it is
functorial, for the tensor product pairings it commutes with whiskering and sends associators
and unitors to associators and unitors, for the chosen duals it is `fᘁᘁ`, and the comparison
`doubleDualTensorHom X Y` is the double mate of the identity of `X ⊗ Y` from the chosen pairings
to the tensor product pairings.

The second half of the file is about morphisms `a : X ⟶ Xᘁᘁ`. A morphism `f : X ⟶ Y` intertwines
`a` and `b : Y ⟶ Yᘁᘁ` if `f ≫ b = a ≫ fᘁᘁ`. For `a` and `b` the morphism
`(a ⊗ₘ b) ≫ inv (doubleDualTensorHom X Y) : X ⊗ Y ⟶ (X ⊗ Y)ᘁᘁ` is their tensor product, and:

* whiskerings of intertwining morphisms, the associators and the unitors intertwine the tensor
  products (`CategoryTheory.whiskerLeft_comp_tensorHom_comp_inv_doubleDualTensorHom` and the
  theorems after it);
* if `g` is a family of isomorphisms `X ≅ Xᘁᘁᘁᘁ` compatible with the tensor product, the
  equations `a ≫ aᘁᘁ = g X` and `b ≫ bᘁᘁ = g Y` pass to the tensor product
  (`CategoryTheory.tensorHom_comp_inv_doubleDualTensorHom_comp_doubleDual`);
* if `g` is moreover natural, then `g 𝟙` is the comparison `𝟙 ⟶ 𝟙ᘁᘁ` followed by its double
  dual (`CategoryTheory.comp_doubleDual_eq_of_left_unitality`): a monoidal natural isomorphism
  is compatible with the unit objects.

These are the facts behind the monoidal structure of the pivotal cover of a fusion category.

Mathlib makes the unit object its own dual by an instance of higher priority than the chosen
duals of a rigid category; in the statements on the unit object the chosen duals are given the
higher priority, so that `𝟙ᘁ` is the chosen dual there as everywhere else.
-/

open CategoryTheory MonoidalCategory Pivotal

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section DoubleMate

/-- The double mate `X'' ⟶ Y''` of a morphism `f : X ⟶ Y`, for exact pairings `(X, X')`,
`(X', X'')`, `(Y, Y')` and `(Y', Y'')`: the mate of the mate of `f`. -/
def doubleMate (X X' X'' Y Y' Y'' : C) [ExactPairing X X'] [ExactPairing X' X'']
    [ExactPairing Y Y'] [ExactPairing Y' Y''] (f : X ⟶ Y) : X'' ⟶ Y'' :=
  rightMate Y' Y'' X' X'' (rightMate X X' Y Y' f)

variable {X X' X'' Y Y' Y'' : C} [ExactPairing X X'] [ExactPairing X' X'']
  [ExactPairing Y Y'] [ExactPairing Y' Y'']

variable (X X' X'') in
/-- The double mate of an identity, for one and the same pairings, is the identity. -/
theorem doubleMate_id : doubleMate X X' X'' X X' X'' (𝟙 X) = 𝟙 X'' := by
  unfold doubleMate
  rw [CenterInduction.rightMate_id, CenterInduction.rightMate_id]

/-- The double mate of a composite is the composite of the double mates. -/
theorem doubleMate_comp {Z Z' Z'' : C} [ExactPairing Z Z'] [ExactPairing Z' Z''] (f : X ⟶ Y)
    (h : Y ⟶ Z) :
    doubleMate X X' X'' Z Z' Z'' (f ≫ h) =
      doubleMate X X' X'' Y Y' Y'' f ≫ doubleMate Y Y' Y'' Z Z' Z'' h := by
  unfold doubleMate
  rw [CenterInduction.rightMate_comp (Y' := Y') f h,
    CenterInduction.rightMate_comp (Y' := Y'')]

/-- For the tensor pairings, the double mate of `Z ◁ f` is `Z'' ◁` the double mate of `f`. -/
theorem doubleMate_whiskerLeft (Z Z' Z'' : C) [ExactPairing Z Z'] [ExactPairing Z' Z'']
    (f : X ⟶ Y) :
    doubleMate (Z ⊗ X) (X' ⊗ Z') (Z'' ⊗ X'') (Z ⊗ Y) (Y' ⊗ Z') (Z'' ⊗ Y'') (Z ◁ f) =
      Z'' ◁ doubleMate X X' X'' Y Y' Y'' f := by
  unfold doubleMate
  rw [CenterInduction.rightMate_whiskerLeft, CenterInduction.rightMate_whiskerRight]

/-- For the tensor pairings, the double mate of `f ▷ Z` is the double mate of `f` whiskered by
`Z''`. -/
theorem doubleMate_whiskerRight (f : X ⟶ Y) (Z Z' Z'' : C) [ExactPairing Z Z']
    [ExactPairing Z' Z''] :
    doubleMate (X ⊗ Z) (Z' ⊗ X') (X'' ⊗ Z'') (Y ⊗ Z) (Z' ⊗ Y') (Y'' ⊗ Z'') (f ▷ Z) =
      doubleMate X X' X'' Y Y' Y'' f ▷ Z'' := by
  unfold doubleMate
  rw [CenterInduction.rightMate_whiskerRight, CenterInduction.rightMate_whiskerLeft]

/-- For the tensor pairings, the double mate of a tensor product of morphisms is the tensor
product of the double mates. -/
theorem doubleMate_tensorHom {U U' U'' W W' W'' : C} [ExactPairing U U'] [ExactPairing U' U'']
    [ExactPairing W W'] [ExactPairing W' W''] (f : X ⟶ Y) (h : U ⟶ W) :
    doubleMate (X ⊗ U) (U' ⊗ X') (X'' ⊗ U'') (Y ⊗ W) (W' ⊗ Y') (Y'' ⊗ W'') (f ⊗ₘ h) =
      doubleMate X X' X'' Y Y' Y'' f ⊗ₘ doubleMate U U' U'' W W' W'' h := by
  rw [tensorHom_def, doubleMate_comp (Y := Y ⊗ U) (Y' := U' ⊗ Y') (Y'' := Y'' ⊗ U''),
    doubleMate_whiskerRight, doubleMate_whiskerLeft, ← tensorHom_def]

variable (X X' X'' Y Y' Y'') in
/-- For the tensor pairings, the double mate of an associator is an associator. -/
theorem doubleMate_associator_hom (Z Z' Z'' : C) [ExactPairing Z Z'] [ExactPairing Z' Z''] :
    doubleMate ((X ⊗ Y) ⊗ Z) (Z' ⊗ (Y' ⊗ X')) ((X'' ⊗ Y'') ⊗ Z'') (X ⊗ (Y ⊗ Z))
      ((Z' ⊗ Y') ⊗ X') (X'' ⊗ (Y'' ⊗ Z'')) (α_ X Y Z).hom = (α_ X'' Y'' Z'').hom := by
  unfold doubleMate
  rw [CenterInduction.rightMate_associator_hom, CenterInduction.rightMate_associator_hom]

variable (X X' X'') in
/-- The double mate of a left unitor is a left unitor. -/
theorem doubleMate_leftUnitor_hom :
    doubleMate (𝟙_ C ⊗ X) (X' ⊗ 𝟙_ C) (𝟙_ C ⊗ X'') X X' X'' (λ_ X).hom = (λ_ X'').hom := by
  unfold doubleMate
  rw [CenterInduction.rightMate_leftUnitor_hom, CenterInduction.rightMate_rightUnitor_inv]

variable (X X' X'') in
/-- The double mate of a right unitor is a right unitor. -/
theorem doubleMate_rightUnitor_hom :
    doubleMate (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X') (X'' ⊗ 𝟙_ C) X X' X'' (ρ_ X).hom = (ρ_ X'').hom := by
  unfold doubleMate
  rw [CenterInduction.rightMate_rightUnitor_hom, CenterInduction.rightMate_leftUnitor_inv]

end DoubleMate

section Chosen

variable [RightRigidCategory C]

/-- For the chosen duals the double mate of a morphism is its double dual. -/
theorem doubleMate_chosen {X Y : C} (f : X ⟶ Y) :
    doubleMate X (Xᘁ : C) ((Xᘁ : C)ᘁ : C) Y (Yᘁ : C) ((Yᘁ : C)ᘁ : C) f = (fᘁ)ᘁ :=
  rfl

/-- The comparison `(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` is the double mate of the identity of `X ⊗ Y`, from
the chosen pairings to the tensor product pairings. -/
theorem doubleDualTensorHom_eq_doubleMate (X Y : C) :
    doubleDualTensorHom X Y =
      doubleMate (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C))
        (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) (𝟙 (X ⊗ Y)) := by
  unfold doubleMate doubleDualTensorHom
  change rightMate ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Yᘁ : C) ⊗ (Xᘁ : C))ᘁ : C) ((X ⊗ Y)ᘁ : C)
      (((X ⊗ Y)ᘁ : C)ᘁ : C)
      (rightMate (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (𝟙 (X ⊗ Y))) ≫
      rightMate ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C))
        ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Yᘁ : C) ⊗ (Xᘁ : C))ᘁ : C) (𝟙 ((Yᘁ : C) ⊗ (Xᘁ : C))) = _
  rw [← CenterInduction.rightMate_comp, Category.id_comp]

/-- The inverse of the comparison `(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` is the double mate of the identity of
`X ⊗ Y`, from the tensor product pairings to the chosen pairings. -/
theorem inv_doubleDualTensorHom_eq_doubleMate (X Y : C) :
    inv (doubleDualTensorHom X Y) =
      doubleMate (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) (X ⊗ Y)
        ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) (𝟙 (X ⊗ Y)) := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [doubleDualTensorHom_eq_doubleMate, ← doubleMate_comp, Category.comp_id, doubleMate_id]

/-- The comparison of double duals is natural in both objects. -/
theorem doubleDualTensorHom_natural {A B E F : C} (u : A ⟶ E) (v : B ⟶ F) :
    ((u ⊗ₘ v)ᘁ)ᘁ ≫ doubleDualTensorHom E F =
      doubleDualTensorHom A B ≫ ((uᘁ)ᘁ ⊗ₘ (vᘁ)ᘁ) := by
  rw [doubleDualTensorHom_eq_doubleMate, doubleDualTensorHom_eq_doubleMate,
    ← doubleMate_chosen (u ⊗ₘ v), ← doubleMate_chosen u, ← doubleMate_chosen v,
    ← doubleMate_tensorHom, ← doubleMate_comp, ← doubleMate_comp, Category.comp_id,
    Category.id_comp]

/-- The comparisons of double duals are compatible with the associators: the hexagon of a
monoidal functor. -/
theorem doubleDualTensorHom_associativity (X Y Z : C) :
    ((α_ X Y Z).homᘁ)ᘁ ≫ doubleDualTensorHom X (Y ⊗ Z) ≫
        ((Xᘁ : C)ᘁ : C) ◁ doubleDualTensorHom Y Z =
      doubleDualTensorHom (X ⊗ Y) Z ≫ doubleDualTensorHom X Y ▷ ((Zᘁ : C)ᘁ : C) ≫
        (α_ ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) ((Zᘁ : C)ᘁ : C)).hom := by
  rw [doubleDualTensorHom_eq_doubleMate X (Y ⊗ Z), doubleDualTensorHom_eq_doubleMate Y Z,
    doubleDualTensorHom_eq_doubleMate (X ⊗ Y) Z, doubleDualTensorHom_eq_doubleMate X Y,
    ← doubleMate_chosen (α_ X Y Z).hom,
    ← doubleMate_whiskerLeft X (Xᘁ : C) ((Xᘁ : C)ᘁ : C),
    ← doubleMate_whiskerRight _ Z (Zᘁ : C) ((Zᘁ : C)ᘁ : C),
    ← doubleMate_associator_hom X (Xᘁ : C) ((Xᘁ : C)ᘁ : C) Y (Yᘁ : C) ((Yᘁ : C)ᘁ : C) Z
      (Zᘁ : C) ((Zᘁ : C)ᘁ : C),
    ← doubleMate_comp, ← doubleMate_comp, ← doubleMate_comp, ← doubleMate_comp]
  simp

/-- The double dual of a composite. -/
theorem doubleDual_comp {X Y Z : C} (f : X ⟶ Y) (h : Y ⟶ Z) :
    ((f ≫ h)ᘁ)ᘁ = (fᘁ)ᘁ ≫ (hᘁ)ᘁ := by
  rw [comp_rightAdjointMate, comp_rightAdjointMate]

/-- The double dual of an identity. -/
theorem doubleDual_id (X : C) : ((𝟙 X)ᘁ)ᘁ = 𝟙 ((Xᘁ : C)ᘁ : C) := by
  rw [rightAdjointMate_id, rightAdjointMate_id]

end Chosen

section Unit

variable [RightRigidCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual

variable {e : 𝟙_ C ≅ ((𝟙_ C)ᘁ : C)} (he : e = rightDualIso exactPairingUnit HasRightDual.exact)

include he

/-- Let `e : 𝟙 ≅ 𝟙ᘁ` be the comparison of the unit object, which is its own dual, with its
chosen dual. Then `e` followed by the dual of its inverse is the double mate of the identity
of the unit object, from the pairings of the unit object with itself to the chosen pairings. -/
theorem unit_hom_comp_mate_inv_eq_doubleMate :
    e.hom ≫ (e.inv)ᘁ =
      doubleMate (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) ((𝟙_ C)ᘁ : C) (((𝟙_ C)ᘁ : C)ᘁ : C)
        (𝟙 (𝟙_ C)) := by
  subst he
  unfold doubleMate
  change rightMate (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) ≫
      rightMate ((𝟙_ C)ᘁ : C) (((𝟙_ C)ᘁ : C)ᘁ : C) (𝟙_ C) ((𝟙_ C)ᘁ : C)
        (rightMate (𝟙_ C) (𝟙_ C) (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C))) = _
  rw [← CenterInduction.rightMate_comp, Category.comp_id]

/-- The dual of the comparison `e : 𝟙 ≅ 𝟙ᘁ`, followed by the inverse of `e`, is the double mate
of the identity of the unit object, from the chosen pairings to the pairings of the unit object
with itself. -/
theorem unit_mate_hom_comp_inv_eq_doubleMate :
    (e.hom)ᘁ ≫ e.inv =
      doubleMate (𝟙_ C) ((𝟙_ C)ᘁ : C) (((𝟙_ C)ᘁ : C)ᘁ : C) (𝟙_ C) (𝟙_ C) (𝟙_ C)
        (𝟙 (𝟙_ C)) := by
  subst he
  unfold doubleMate
  change rightMate (𝟙_ C) ((𝟙_ C)ᘁ : C) ((𝟙_ C)ᘁ : C) (((𝟙_ C)ᘁ : C)ᘁ : C)
        (rightMate (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C))) ≫
      rightMate (𝟙_ C) (𝟙_ C) (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙 (𝟙_ C)) = _
  rw [← CenterInduction.rightMate_comp, Category.id_comp]

/-- The comparisons of double duals are compatible with the left unitors: the left unit law of
a monoidal functor, whose comparison `𝟙ᘁᘁ ⟶ 𝟙` is the dual of `e` followed by the inverse of
`e`. -/
theorem doubleDualTensorHom_left_unitality (X : C) :
    ((λ_ X).homᘁ)ᘁ =
      doubleDualTensorHom (𝟙_ C) X ≫ ((e.hom)ᘁ ≫ e.inv) ▷ ((Xᘁ : C)ᘁ : C) ≫
        (λ_ ((Xᘁ : C)ᘁ : C)).hom := by
  rw [unit_mate_hom_comp_inv_eq_doubleMate he, doubleDualTensorHom_eq_doubleMate,
    ← doubleMate_chosen (λ_ X).hom, ← doubleMate_whiskerRight _ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C),
    ← doubleMate_leftUnitor_hom X (Xᘁ : C) ((Xᘁ : C)ᘁ : C), ← doubleMate_comp,
    ← doubleMate_comp]
  simp

/-- The comparisons of double duals are compatible with the right unitors: the right unit law
of a monoidal functor. -/
theorem doubleDualTensorHom_right_unitality (X : C) :
    ((ρ_ X).homᘁ)ᘁ =
      doubleDualTensorHom X (𝟙_ C) ≫ ((Xᘁ : C)ᘁ : C) ◁ ((e.hom)ᘁ ≫ e.inv) ≫
        (ρ_ ((Xᘁ : C)ᘁ : C)).hom := by
  rw [unit_mate_hom_comp_inv_eq_doubleMate he, doubleDualTensorHom_eq_doubleMate,
    ← doubleMate_chosen (ρ_ X).hom, ← doubleMate_whiskerLeft X (Xᘁ : C) ((Xᘁ : C)ᘁ : C),
    ← doubleMate_rightUnitor_hom X (Xᘁ : C) ((Xᘁ : C)ᘁ : C), ← doubleMate_comp,
    ← doubleMate_comp]
  simp

end Unit

section Cover

variable [RightRigidCategory C] {X Y Z : C}

/-- If an isomorphism `e : X ≅ Y` intertwines `a : X ⟶ Xᘁᘁ` and `b : Y ⟶ Yᘁᘁ`, so does its
inverse. -/
theorem inv_comp_eq_comp_doubleDual_inv (e : X ≅ Y) {a : X ⟶ ((Xᘁ : C)ᘁ : C)}
    {b : Y ⟶ ((Yᘁ : C)ᘁ : C)} (h : e.hom ≫ b = a ≫ (e.homᘁ)ᘁ) :
    e.inv ≫ a = b ≫ (e.invᘁ)ᘁ := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, ← doubleDual_comp, Iso.hom_inv_id,
    doubleDual_id, Category.comp_id]

/-- If `f` intertwines `b : Y ⟶ Yᘁᘁ` and `b' : Y' ⟶ Y'ᘁᘁ`, then `X ◁ f` intertwines the
morphisms `X ⊗ Y ⟶ (X ⊗ Y)ᘁᘁ` and `X ⊗ Y' ⟶ (X ⊗ Y')ᘁᘁ` made of `a ⊗ b` and `a ⊗ b'`. -/
theorem whiskerLeft_comp_tensorHom_comp_inv_doubleDualTensorHom (a : X ⟶ ((Xᘁ : C)ᘁ : C))
    {Y Y' : C} {b : Y ⟶ ((Yᘁ : C)ᘁ : C)} {b' : Y' ⟶ ((Y'ᘁ : C)ᘁ : C)} {f : Y ⟶ Y'}
    (hf : f ≫ b' = b ≫ (fᘁ)ᘁ) :
    X ◁ f ≫ (a ⊗ₘ b') ≫ inv (doubleDualTensorHom X Y') =
      ((a ⊗ₘ b) ≫ inv (doubleDualTensorHom X Y)) ≫ ((X ◁ f)ᘁ)ᘁ := by
  have h := doubleDualTensorHom_natural (𝟙 X) f
  rw [id_tensorHom, doubleDual_id, id_tensorHom] at h
  rw [← cancel_mono (doubleDualTensorHom X Y'), Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, Category.assoc, Category.assoc, h,
    IsIso.inv_hom_id_assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, hf]

/-- If `f` intertwines `a : X ⟶ Xᘁᘁ` and `a' : X' ⟶ X'ᘁᘁ`, then `f ▷ Y` intertwines the
morphisms `X ⊗ Y ⟶ (X ⊗ Y)ᘁᘁ` and `X' ⊗ Y ⟶ (X' ⊗ Y)ᘁᘁ` made of `a ⊗ b` and `a' ⊗ b`. -/
theorem whiskerRight_comp_tensorHom_comp_inv_doubleDualTensorHom {X X' : C}
    {a : X ⟶ ((Xᘁ : C)ᘁ : C)} {a' : X' ⟶ ((X'ᘁ : C)ᘁ : C)} {f : X ⟶ X'}
    (hf : f ≫ a' = a ≫ (fᘁ)ᘁ) (b : Y ⟶ ((Yᘁ : C)ᘁ : C)) :
    f ▷ Y ≫ (a' ⊗ₘ b) ≫ inv (doubleDualTensorHom X' Y) =
      ((a ⊗ₘ b) ≫ inv (doubleDualTensorHom X Y)) ≫ ((f ▷ Y)ᘁ)ᘁ := by
  have h := doubleDualTensorHom_natural f (𝟙 Y)
  rw [tensorHom_id, doubleDual_id, tensorHom_id] at h
  rw [← cancel_mono (doubleDualTensorHom X' Y), Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, Category.assoc, Category.assoc, h,
    IsIso.inv_hom_id_assoc, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, hf]

/-- The associator intertwines the morphisms `(X ⊗ Y) ⊗ Z ⟶ ((X ⊗ Y) ⊗ Z)ᘁᘁ` and
`X ⊗ (Y ⊗ Z) ⟶ (X ⊗ (Y ⊗ Z))ᘁᘁ` made of `(a ⊗ b) ⊗ c` and `a ⊗ (b ⊗ c)`. -/
theorem associator_hom_comp_tensorHom_comp_inv_doubleDualTensorHom
    (a : X ⟶ ((Xᘁ : C)ᘁ : C)) (b : Y ⟶ ((Yᘁ : C)ᘁ : C)) (c : Z ⟶ ((Zᘁ : C)ᘁ : C)) :
    (α_ X Y Z).hom ≫ (a ⊗ₘ ((b ⊗ₘ c) ≫ inv (doubleDualTensorHom Y Z))) ≫
        inv (doubleDualTensorHom X (Y ⊗ Z)) =
      ((((a ⊗ₘ b) ≫ inv (doubleDualTensorHom X Y)) ⊗ₘ c) ≫
        inv (doubleDualTensorHom (X ⊗ Y) Z)) ≫ ((α_ X Y Z).homᘁ)ᘁ := by
  rw [← cancel_mono (doubleDualTensorHom X (Y ⊗ Z) ≫
    ((Xᘁ : C)ᘁ : C) ◁ doubleDualTensorHom Y Z)]
  simp only [Category.assoc]
  rw [doubleDualTensorHom_associativity, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, ← tensorHom_id, ← Category.assoc (_ ⊗ₘ c),
    tensorHom_comp_tensorHom, Category.comp_id, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, associator_naturality]

/-- Let `g` be a family of isomorphisms `X ≅ Xᘁᘁᘁᘁ` compatible with the tensor product. If
`a ≫ aᘁᘁ = g X` and `b ≫ bᘁᘁ = g Y`, then the morphism `ψ : X ⊗ Y ⟶ (X ⊗ Y)ᘁᘁ` made of `a ⊗ b`
satisfies `ψ ≫ ψᘁᘁ = g (X ⊗ Y)`. -/
theorem tensorHom_comp_inv_doubleDualTensorHom_comp_doubleDual
    {g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}
    (ht : ∀ X Y : C, (g (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
      doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) = (g X).hom ⊗ₘ (g Y).hom)
    {a : X ⟶ ((Xᘁ : C)ᘁ : C)} {b : Y ⟶ ((Yᘁ : C)ᘁ : C)} (ha : a ≫ (aᘁ)ᘁ = (g X).hom)
    (hb : b ≫ (bᘁ)ᘁ = (g Y).hom) :
    ((a ⊗ₘ b) ≫ inv (doubleDualTensorHom X Y)) ≫
        ((((a ⊗ₘ b) ≫ inv (doubleDualTensorHom X Y))ᘁ)ᘁ) = (g (X ⊗ Y)).hom := by
  have h1 : ((a ⊗ₘ b)ᘁ)ᘁ = doubleDualTensorHom X Y ≫ ((aᘁ)ᘁ ⊗ₘ (bᘁ)ᘁ) ≫
      inv (doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C)) := by
    rw [← Category.assoc, ← doubleDualTensorHom_natural, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have h2 : (g X).hom ⊗ₘ (g Y).hom = (a ⊗ₘ b) ≫ ((aᘁ)ᘁ ⊗ₘ (bᘁ)ᘁ) := by
    rw [tensorHom_comp_tensorHom, ha, hb]
  rw [doubleDual_comp, h1, Category.assoc, Category.assoc, Category.assoc,
    IsIso.inv_hom_id_assoc, ← Category.assoc (a ⊗ₘ b), ← h2, ← ht, Category.assoc,
    Category.assoc, IsIso.hom_inv_id_assoc, ← doubleDual_comp, IsIso.hom_inv_id, doubleDual_id,
    Category.comp_id]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- Let `υ : 𝟙 ≅ 𝟙ᘁᘁ` be an isomorphism whose inverse satisfies the left unit law of a monoidal
functor with the comparisons of double duals. Then the left unitor intertwines the morphism
`𝟙 ⊗ X ⟶ (𝟙 ⊗ X)ᘁᘁ` made of `υ ⊗ a`, and the morphism `a`. -/
theorem leftUnitor_hom_comp_eq_tensorHom_comp_inv_doubleDualTensorHom
    (υ : 𝟙_ C ≅ (((𝟙_ C)ᘁ : C)ᘁ : C))
    (hl : ∀ X : C, ((λ_ X).homᘁ)ᘁ =
      doubleDualTensorHom (𝟙_ C) X ≫ υ.inv ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ ((Xᘁ : C)ᘁ : C)).hom)
    (a : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    (λ_ X).hom ≫ a =
      ((υ.hom ⊗ₘ a) ≫ inv (doubleDualTensorHom (𝟙_ C) X)) ≫ ((λ_ X).homᘁ)ᘁ := by
  rw [hl, Category.assoc, IsIso.inv_hom_id_assoc, ← tensorHom_id, ← Category.assoc,
    tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.comp_id, id_tensorHom,
    leftUnitor_naturality]

/-- Let `υ : 𝟙 ≅ 𝟙ᘁᘁ` be an isomorphism whose inverse satisfies the right unit law of a monoidal
functor with the comparisons of double duals. Then the right unitor intertwines the morphism
`X ⊗ 𝟙 ⟶ (X ⊗ 𝟙)ᘁᘁ` made of `a ⊗ υ`, and the morphism `a`. -/
theorem rightUnitor_hom_comp_eq_tensorHom_comp_inv_doubleDualTensorHom
    (υ : 𝟙_ C ≅ (((𝟙_ C)ᘁ : C)ᘁ : C))
    (hr : ∀ X : C, ((ρ_ X).homᘁ)ᘁ =
      doubleDualTensorHom X (𝟙_ C) ≫ ((Xᘁ : C)ᘁ : C) ◁ υ.inv ≫ (ρ_ ((Xᘁ : C)ᘁ : C)).hom)
    (a : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    (ρ_ X).hom ≫ a =
      ((a ⊗ₘ υ.hom) ≫ inv (doubleDualTensorHom X (𝟙_ C))) ≫ ((ρ_ X).homᘁ)ᘁ := by
  rw [hr, Category.assoc, IsIso.inv_hom_id_assoc, ← id_tensorHom, ← Category.assoc,
    tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.comp_id, tensorHom_id,
    rightUnitor_naturality]

/-- A natural family `g` of isomorphisms `X ≅ Xᘁᘁᘁᘁ` that is compatible with the tensor product
is compatible with the unit object: `g 𝟙` is `υ ≫ υᘁᘁ` for every isomorphism `υ : 𝟙 ≅ 𝟙ᘁᘁ`
whose inverse satisfies the left unit law of a monoidal functor with the comparisons of double
duals. -/
theorem comp_doubleDual_eq_of_left_unitality
    {g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}
    (hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (ht : ∀ X Y : C, (g (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
      doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) = (g X).hom ⊗ₘ (g Y).hom)
    (υ : 𝟙_ C ≅ (((𝟙_ C)ᘁ : C)ᘁ : C))
    (hl : ∀ X : C, ((λ_ X).homᘁ)ᘁ =
      doubleDualTensorHom (𝟙_ C) X ≫ υ.inv ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ ((Xᘁ : C)ᘁ : C)).hom) :
    υ.hom ≫ (υ.homᘁ)ᘁ = (g (𝟙_ C)).hom := by
  have hN := doubleDualTensorHom_natural υ.inv (𝟙 (((𝟙_ C)ᘁ : C)ᘁ : C))
  rw [tensorHom_id, doubleDual_id, tensorHom_id] at hN
  -- the fourth dual of the left unitor of the unit object
  have h4 : ((((λ_ (𝟙_ C)).homᘁ)ᘁ)ᘁ)ᘁ =
      ((doubleDualTensorHom (𝟙_ C) (𝟙_ C))ᘁ)ᘁ ≫
        doubleDualTensorHom (((𝟙_ C)ᘁ : C)ᘁ : C) (((𝟙_ C)ᘁ : C)ᘁ : C) ≫
        ((υ.invᘁ)ᘁ ≫ υ.inv) ▷ (((((𝟙_ C)ᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C) ≫
        (λ_ (((((𝟙_ C)ᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)).hom := by
    rw [hl (𝟙_ C), doubleDual_comp, doubleDual_comp, hl (((𝟙_ C)ᘁ : C)ᘁ : C),
      ← Category.assoc (((υ.inv ▷ _)ᘁ)ᘁ), hN, comp_whiskerRight]
    simp only [Category.assoc]
  -- the scalar `s = g 𝟙 ≫ (υ⁻¹)ᘁᘁ ≫ υ⁻¹` satisfies `s ▷ 𝟙 = 𝟙`
  have h5 : ((g (𝟙_ C)).hom ≫ (υ.invᘁ)ᘁ ≫ υ.inv) ▷ 𝟙_ C = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    have h6 := hn (λ_ (𝟙_ C)).hom
    rw [h4, ← Category.assoc, ← Category.assoc, Category.assoc (g (𝟙_ C ⊗ 𝟙_ C)).hom, ht,
      ← leftUnitor_naturality, ← Category.assoc, cancel_mono, tensorHom_def,
      Category.assoc, whisker_exchange, ← Category.assoc, ← comp_whiskerRight] at h6
    rw [← cancel_mono (𝟙_ C ◁ (g (𝟙_ C)).hom), Category.id_comp, ← h6]
  have h7 : (g (𝟙_ C)).hom ≫ (υ.invᘁ)ᘁ ≫ υ.inv = 𝟙 (𝟙_ C) := by
    rw [← cancel_epi (ρ_ (𝟙_ C)).hom, ← rightUnitor_naturality, h5, Category.id_comp,
      Category.comp_id]
  calc υ.hom ≫ (υ.homᘁ)ᘁ
      = ((g (𝟙_ C)).hom ≫ (υ.invᘁ)ᘁ ≫ υ.inv) ≫ υ.hom ≫ (υ.homᘁ)ᘁ := by
        rw [h7, Category.id_comp]
    _ = (g (𝟙_ C)).hom := by
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← doubleDual_comp,
          Iso.inv_hom_id, doubleDual_id, Category.comp_id]

end Cover

end CategoryTheory
