import Canon.TensorCat.RightModule.Local
import Canon.TensorCat.RightModule.Monoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Retract

/-!
# The class of local modules among right modules

Over a commutative algebra `A` in a braided monoidal category with coequalizers preserved by the
tensor product, the class of local modules among right modules contains `A` and is closed under
`⊗_A`, isomorphisms, retracts and duals on either side.

For duals the double braiding of the pairing `M ⊗ N ⟶ A` with `A` does not change the product
with `A`, by commutativity; so if one factor is local, the two actions on the other factor agree
after pairing, and the zigzag identity lets the pairing be cancelled.

## Main results

* `TensorCat.LocalMod.ofRightMod`: a local right module as an object of `LocalMod A`.
* `TensorCat.RightMod.isLocal_tensor`, `TensorCat.RightMod.isLocal_unit`.
* `TensorCat.RightMod.isLocal_retract`.
* `TensorCat.RightMod.isLocal_of_exactPairing_left`,
  `TensorCat.RightMod.isLocal_of_exactPairing_right`.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

namespace LocalMod

/-- A local right module as an object of the category of local modules. -/
def ofRightMod (M : RightMod A) (h : RightMod.isLocal A M) : LocalMod A :=
  ⟨M.X, M.act, M.act_one, M.act_mul, h⟩

end LocalMod

namespace RightMod

/-- A retract of a local module is local. -/
theorem isLocal_retract {M N : RightMod A} (r : Retract M N) (h : isLocal A N) :
    isLocal A M := by
  have hri : r.i.1 ≫ r.r.1 = 𝟙 M.X := congrArg Subtype.val r.retract
  have he : M.act = r.i.1 ▷ A ≫ N.act ≫ r.r.1 := by
    have := congrArg (· ≫ r.r.1) r.i.2
    simp only [Category.assoc] at this
    rwa [hri, Category.comp_id] at this
  show (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act = M.act
  rw [he, ← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc]
  have hN : ((β_ N.X A).hom ≫ (β_ A N.X).hom ≫ N.act) ≫ r.r.1 = N.act ≫ r.r.1 :=
    congrArg (· ≫ r.r.1) h
  simp only [Category.assoc] at hN
  rw [hN]

/-- Locality of modules is invariant under isomorphism. -/
instance isLocal_isClosedUnderIsomorphisms : (isLocal A).IsClosedUnderIsomorphisms where
  of_iso e h := isLocal_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ h

variable [IsCommMonObj A]

/-- The double braiding with `A` of the source of a morphism to `A`, followed by that morphism
and the multiplication, is the morphism followed by the multiplication, if `A` is commutative. -/
theorem pairing_monodromy {Z : C} (e : Z ⟶ A) :
    (β_ Z A).hom ≫ (β_ A Z).hom ≫ e ▷ A ≫ μ[A] = e ▷ A ≫ μ[A] := by
  rw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc,
    IsCommMonObj.mul_comm, IsCommMonObj.mul_comm]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The unit of `C_A` is local. -/
theorem isLocal_unit : isLocal A (𝟙_ (RightMod A)) :=
  (LocalMod.unit A).act_local

/-- The tensor product over `A` of two local modules is local. -/
theorem isLocal_tensor {M N : RightMod A} (hM : isLocal A M) (hN : isLocal A N) :
    isLocal A (M ⊗ N) :=
  LocalMod.tensor_local (LocalMod.ofRightMod M hM) (LocalMod.ofRightMod N hN)

/-- Local modules contain the unit and are closed under products. -/
instance isLocal_isMonoidal : (isLocal A).IsMonoidal where
  prop_unit := isLocal_unit
  prop_tensor _ _ := isLocal_tensor

/-- The projection onto the relative product stays an epimorphism after whiskering on the left. -/
instance epi_whiskerLeft_tensorπ (M N : RightMod A) (Z : C) : Epi (Z ◁ tensorπ M N) :=
  inferInstanceAs (Epi ((tensorLeft Z).map (coequalizer.π _ _)))

/-- The projection onto the relative product stays an epimorphism after whiskering on the right. -/
instance epi_tensorπ_whiskerRight (M N : RightMod A) (Z : C) : Epi (tensorπ M N ▷ Z) :=
  inferInstanceAs (Epi ((tensorRight Z).map (coequalizer.π _ _)))

variable {X Y : RightMod A}

set_option backward.isDefEq.respectTransparency false in
/-- The pairing on the underlying objects of a morphism `Y ⊗_A X ⟶ A` absorbs the action on `X`
as a multiplication. -/
theorem pairing_act (ε : Y ⊗ X ⟶ 𝟙_ (RightMod A)) :
    Y.X ◁ X.act ≫ tensorπ Y X ≫ ε.1 =
      (α_ Y.X X.X A).inv ≫ (tensorπ Y X ≫ ε.1) ▷ A ≫ μ[A] := by
  have h : (Y ⊗ X).act ≫ ε.1 = ε.1 ▷ A ≫ μ[A] := ε.2
  rw [comp_whiskerRight, Category.assoc, ← h, tensorπ_act_assoc, Iso.inv_hom_id_assoc]

variable (X Y)
variable [ExactPairing X Y]

set_option backward.isDefEq.respectTransparency false in
/-- The zigzag identity of an exact pairing of right modules, on the underlying object of the
first module. -/
theorem zigzag_left :
    (λ_ X.X).inv ≫ η[A] ▷ X.X ≫ (η_ X Y).1 ▷ X.X ≫ tensorπ (X ⊗ Y) X ≫ (α_ X Y X).hom.1 ≫
      (X ◁ ε_ X Y).1 ≫ (ρ_ X).hom.1 = 𝟙 X.X := by
  have h : η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = (λ_ X).hom := by
    rw [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id, Category.comp_id]
  have h' := congrArg (fun f => tensorπ (𝟙_ (RightMod A)) X ≫ f) (congrArg Subtype.val h)
  simp only [comp_val] at h'
  rw [reassoc_of% (tensorπ_whiskerRight (η_ X Y) X), tensorπ_leftUnitor] at h'
  rw [h', lact_one, Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
/-- The zigzag identity of an exact pairing of right modules, on the underlying object of the
second module. -/
theorem zigzag_right :
    (ρ_ Y.X).inv ≫ Y.X ◁ η[A] ≫ Y.X ◁ (η_ X Y).1 ≫ tensorπ Y (X ⊗ Y) ≫ (α_ Y X Y).inv.1 ≫
      (ε_ X Y ▷ Y).1 ≫ (λ_ Y).hom.1 = 𝟙 Y.X := by
  have h : Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom = (ρ_ Y).hom := by
    rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id, Category.comp_id]
  have h' := congrArg (fun f => tensorπ Y (𝟙_ (RightMod A)) ≫ f) (congrArg Subtype.val h)
  simp only [comp_val] at h'
  rw [reassoc_of% (tensorπ_whiskerLeft Y (η_ X Y)), tensorπ_rightUnitor] at h'
  rw [h', Y.act_one, Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms into the first module of an exact pairing are detected by the pairing with the
second module. -/
theorem eq_of_whiskerLeft_pairing_eq {B : C} (f g : B ⟶ X.X)
    (h : Y.X ◁ f ≫ tensorπ Y X ≫ (ε_ X Y).1 = Y.X ◁ g ≫ tensorπ Y X ≫ (ε_ X Y).1) : f = g := by
  let G : (X ⊗ Y).X ⊗ X.X ⟶ X.X :=
    tensorπ (X ⊗ Y) X ≫ (α_ X Y X).hom.1 ≫ (X ◁ ε_ X Y).1 ≫ (ρ_ X).hom.1
  have hG : tensorπ X Y ▷ X.X ≫ G =
      (α_ X.X Y.X X.X).hom ≫ X.X ◁ (tensorπ Y X ≫ (ε_ X Y).1) ≫ X.act := by
    simp only [G, tensorπ_associator_assoc, reassoc_of% (tensorπ_whiskerLeft X (ε_ X Y)),
      tensorπ_rightUnitor, whiskerLeft_comp, Category.assoc]
  have key : (X ⊗ Y).X ◁ f ≫ G = (X ⊗ Y).X ◁ g ≫ G := by
    rw [← cancel_epi (tensorπ X Y ▷ B), ← whisker_exchange_assoc, ← whisker_exchange_assoc, hG,
      associator_naturality_right_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, h]
  have z := zigzag_left X Y
  change (λ_ X.X).inv ≫ η[A] ▷ X.X ≫ (η_ X Y).1 ▷ X.X ≫ G = 𝟙 X.X at z
  rw [← Category.comp_id f, ← Category.comp_id g, ← z, leftUnitor_inv_naturality_assoc,
    leftUnitor_inv_naturality_assoc]
  simp only [whisker_exchange_assoc, key]

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms into the second module of an exact pairing are detected by the pairing with the
first module. -/
theorem eq_of_whiskerRight_pairing_eq {B : C} (f g : B ⟶ Y.X)
    (h : f ▷ X.X ≫ tensorπ Y X ≫ (ε_ X Y).1 = g ▷ X.X ≫ tensorπ Y X ≫ (ε_ X Y).1) : f = g := by
  let G : Y.X ⊗ (X ⊗ Y).X ⟶ Y.X :=
    tensorπ Y (X ⊗ Y) ≫ (α_ Y X Y).inv.1 ≫ (ε_ X Y ▷ Y).1 ≫ (λ_ Y).hom.1
  have hG : Y.X ◁ tensorπ X Y ≫ G =
      (α_ Y.X X.X Y.X).inv ≫ (tensorπ Y X ≫ (ε_ X Y).1) ▷ Y.X ≫ (β_ A Y.X).hom ≫ Y.act := by
    simp only [G, tensorπ_associator_inv_assoc, reassoc_of% (tensorπ_whiskerRight (ε_ X Y) Y),
      tensorπ_leftUnitor, comp_whiskerRight, Category.assoc]
  have key : f ▷ (X ⊗ Y).X ≫ G = g ▷ (X ⊗ Y).X ≫ G := by
    rw [← cancel_epi (B ◁ tensorπ X Y), whisker_exchange_assoc, whisker_exchange_assoc, hG,
      associator_inv_naturality_left_assoc, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, h]
  have z := zigzag_right X Y
  change (ρ_ Y.X).inv ≫ Y.X ◁ η[A] ≫ Y.X ◁ (η_ X Y).1 ≫ G = 𝟙 Y.X at z
  rw [← Category.comp_id f, ← Category.comp_id g, ← z, rightUnitor_inv_naturality_assoc,
    rightUnitor_inv_naturality_assoc]
  simp only [← whisker_exchange_assoc, key]

set_option backward.isDefEq.respectTransparency false in
/-- If the second module of an exact pairing of right modules is local, so is the first. -/
theorem isLocal_of_exactPairing_left (h : isLocal A Y) : isLocal A X := by
  let e : Y.X ⊗ X.X ⟶ A := tensorπ Y X ≫ (ε_ X Y).1
  refine eq_of_whiskerLeft_pairing_eq X Y _ _ ?_
  have hc : Y.act ▷ X.X ≫ e = (α_ Y.X A X.X).hom ≫ Y.X ◁ (β_ A X.X).hom ≫ Y.X ◁ X.act ≫ e := by
    simp only [e]
    rw [reassoc_of% (tensorπ_condition Y X), whiskerLeft_comp, Category.assoc]
  have ha : Y.X ◁ X.act ≫ e = (α_ Y.X X.X A).inv ≫ e ▷ A ≫ μ[A] := pairing_act (ε_ X Y)
  have hl : Y.X ◁ (β_ A X.X).hom ≫ Y.X ◁ X.act ≫ e = (α_ Y.X A X.X).inv ≫
      (β_ Y.X A).hom ▷ X.X ≫ (β_ A Y.X).hom ▷ X.X ≫ (α_ Y.X A X.X).hom ≫
        Y.X ◁ (β_ A X.X).hom ≫ Y.X ◁ X.act ≫ e := by
    have h' : Y.act = (β_ Y.X A).hom ≫ (β_ A Y.X).hom ≫ Y.act := h.symm
    conv_lhs => rw [← Iso.inv_hom_id_assoc (α_ Y.X A X.X)
      (Y.X ◁ (β_ A X.X).hom ≫ Y.X ◁ X.act ≫ e), ← hc, h']
    simp only [comp_whiskerRight, Category.assoc, hc]
  simp only [whiskerLeft_comp, Category.assoc]
  change Y.X ◁ (β_ X.X A).hom ≫ Y.X ◁ (β_ A X.X).hom ≫ Y.X ◁ X.act ≫ e = Y.X ◁ X.act ≫ e
  rw [hl, ha, ← cancel_epi (α_ Y.X X.X A).hom, Iso.hom_inv_id_assoc]
  conv_rhs => rw [← pairing_monodromy e, braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- If the first module of an exact pairing of right modules is local, so is the second. -/
theorem isLocal_of_exactPairing_right (h : isLocal A X) : isLocal A Y := by
  let e : Y.X ⊗ X.X ⟶ A := tensorπ Y X ≫ (ε_ X Y).1
  refine eq_of_whiskerRight_pairing_eq X Y _ _ ?_
  have hc : Y.act ▷ X.X ≫ e = (α_ Y.X A X.X).hom ≫ Y.X ◁ (β_ A X.X).hom ≫ Y.X ◁ X.act ≫ e := by
    simp only [e]
    rw [reassoc_of% (tensorπ_condition Y X), whiskerLeft_comp, Category.assoc]
  have ha : Y.X ◁ X.act ≫ e = (α_ Y.X X.X A).inv ≫ e ▷ A ≫ μ[A] := pairing_act (ε_ X Y)
  have hl : Y.X ◁ X.act ≫ e = Y.X ◁ (β_ X.X A).hom ≫ Y.X ◁ (β_ A X.X).hom ≫
      Y.X ◁ X.act ≫ e := by
    simp only [← whiskerLeft_comp_assoc]
    rw [show (β_ X.X A).hom ≫ (β_ A X.X).hom ≫ X.act = X.act from h]
  simp only [comp_whiskerRight, Category.assoc]
  change (β_ Y.X A).hom ▷ X.X ≫ (β_ A Y.X).hom ▷ X.X ≫ Y.act ▷ X.X ≫ e = Y.act ▷ X.X ≫ e
  rw [hc]
  rw [← cancel_epi (α_ Y.X A X.X).inv, Iso.inv_hom_id_assoc,
    ← cancel_epi (Y.X ◁ (β_ X.X A).hom), ← hl, ha, ← cancel_epi (α_ Y.X X.X A).hom,
    Iso.hom_inv_id_assoc]
  conv_rhs => rw [← pairing_monodromy e, braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end RightMod

end TensorCat
