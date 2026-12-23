import Canon.Lemmas.TensorCat.DualCoend
import Canon.TensorCat.DualCoendMul

/-!
# Quotients of the coend of `X ⊗ X∨`

The coend `F = ∫ X ⊗ X∨` of a category with duals and its quotients, such as the quotient by the
annihilator of a pairing, have legs `X ⊗ X∨ ⟶ F` that are dinatural and jointly epimorphic. What
is proved on the legs of the coend holds for them.

## Main definitions

* `TensorCat.IsLegFamily i`: the morphisms `i_X` are dinatural and jointly epimorphic.
* `TensorCat.IsLegMul i m`: on the legs, `m` is the multiplication of the coend.

## Main results

* `TensorCat.IsDualCoend.isLegFamily`, `TensorCat.IsDualCoendMul.isLegMul`: the coend.
* `TensorCat.IsLegFamily.left_hom_ext`, `TensorCat.IsLegFamily.right_hom_ext`,
  `TensorCat.IsLegFamily.middle_hom_ext`, `TensorCat.IsLegFamily.pair_hom_ext`: the legs beside
  other objects are jointly epimorphic.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C] {F : C}

/-- The morphisms `i_X : X ⊗ X∨ ⟶ F` are dinatural and jointly epimorphic: the legs of a quotient
of the coend of `X ⊗ X∨`. -/
structure IsLegFamily (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) : Prop where
  /-- The legs are dinatural. -/
  dinatural : ∀ {A B : C} (f : A ⟶ B), f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A
  /-- Morphisms out of `F` are determined by the legs. -/
  hom_ext : ∀ {Z : C} {a b : F ⟶ Z}, (∀ X : C, i X ≫ a = i X ≫ b) → a = b

/-- The legs of the coend. -/
theorem IsDualCoend.isLegFamily {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) :
    IsLegFamily i :=
  ⟨fun f => hF.1 f, fun h => hF.hom_ext h⟩

/-- The morphism `m` multiplies the legs as the multiplication of the coend does. -/
structure IsLegMul [BraidedCategory C] (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (m : F ⊗ F ⟶ F) :
    Prop where
  /-- The first form. -/
  left : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ m = dualCoendBraidLM X Y ≫ i (X ⊗ Y)
  /-- The second form. -/
  right : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ m = dualCoendBraidML X Y ≫ i (Y ⊗ X)

/-- The multiplication of the coend. -/
theorem IsDualCoendMul.isLegMul [BraidedCategory C] {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    {hF : IsDualCoend (𝟭 C) F i} {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hF m) :
    IsLegMul i m :=
  ⟨fun X Y => by simpa using (hm X Y).1, fun X Y => by simpa using (hm X Y).2⟩

variable {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hi : IsLegFamily i)
include hi

namespace IsLegFamily

/-- Morphisms out of `U ⊗ F` are determined by the legs. -/
theorem left_hom_ext {U Z : C} {a b : U ⊗ F ⟶ Z}
    (h : ∀ X : C, U ◁ i X ≫ a = U ◁ i X ≫ b) : a = b := by
  apply (tensorLeftHomEquiv F (ᘁU : C) U Z).injective
  refine hi.hom_ext fun X => ?_
  apply (tensorLeftHomEquiv _ (ᘁU : C) U Z).symm.injective
  rw [tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_naturality,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact h X

/-- Morphisms out of `F ⊗ W` are determined by the legs. -/
theorem right_hom_ext [RightRigidCategory C] {W Z : C} {a b : F ⊗ W ⟶ Z}
    (h : ∀ X : C, i X ▷ W ≫ a = i X ▷ W ≫ b) : a = b := by
  apply (tensorRightHomEquiv F W (Wᘁ : C) Z).injective
  refine hi.hom_ext fun X => ?_
  apply (tensorRightHomEquiv _ W (Wᘁ : C) Z).symm.injective
  rw [tensorRightHomEquiv_symm_naturality, tensorRightHomEquiv_symm_naturality,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact h X

/-- Morphisms out of `(U ⊗ F) ⊗ W` are determined by the legs. -/
theorem middle_hom_ext [RightRigidCategory C] {U W Z : C} {a b : (U ⊗ F) ⊗ W ⟶ Z}
    (h : ∀ X : C, (U ◁ i X) ▷ W ≫ a = (U ◁ i X) ▷ W ≫ b) : a = b := by
  apply (tensorRightHomEquiv (U ⊗ F) W (Wᘁ : C) Z).injective
  refine hi.left_hom_ext fun X => ?_
  apply (tensorRightHomEquiv (U ⊗ (X ⊗ (ᘁX : C))) W (Wᘁ : C) Z).symm.injective
  rw [tensorRightHomEquiv_symm_naturality, tensorRightHomEquiv_symm_naturality,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact h X

/-- Morphisms out of `F ⊗ F` are determined by the legs. -/
theorem pair_hom_ext [RightRigidCategory C] {Z : C} {a b : F ⊗ F ⟶ Z}
    (h : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ a = (i X ⊗ₘ i Y) ≫ b) : a = b :=
  hi.right_hom_ext fun X => hi.left_hom_ext fun Y => by
    simpa only [MonoidalCategory.tensorHom_def', Category.assoc] using h X Y

end IsLegFamily

end TensorCat
