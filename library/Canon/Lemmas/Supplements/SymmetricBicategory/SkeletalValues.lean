import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.Supplements.SymmetricBicategory.Skeletal

/-!
# Inverse associators and braidings of skeletal monoidal bicategories

The cells from which the laws of a braided monoidal bicategory are pasted, evaluated in
`Skeletal G H A`. There the unit `1 ≅ a ≫ a•` of the associator has the labels `u` and the unit
`1 ≅ b ≫ b•` of the braiding has the labels `v`; so the counits have the labels `-u` and `-v`.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Supplements.Skeletal

variable {G H A : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A] (ω : H →+ H →+ A)
  (u : G → G → G → A) {a b c d a' b' c' : Skeletal G H A}

/-! ### The inverse associator -/

@[simp]
theorem deg_assocInvApp (a b c : Skeletal G H A) :
    deg ((tensorAssociator ω u).assocInvApp a b c) = 0 := neg_zero

@[simp]
theorem lbl_assocInvNat (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    lbl ((tensorAssociator ω u).assocInvNat f g h).hom = 0 := neg_zero

@[simp]
theorem lbl_assocUnitIso (a b c : Skeletal G H A) :
    lbl ((tensorAssociator ω u).assocUnitIso a b c).hom = u a.pt b.pt c.pt := rfl

@[simp]
theorem lbl_assocCounitIso (a b c : Skeletal G H A) :
    lbl ((tensorAssociator ω u).assocCounitIso a b c).hom = -u a.pt b.pt c.pt := rfl

@[simp]
theorem lbl_assocAdjunction_unit (a b c : Skeletal G H A) :
    lbl ((tensorAssociator ω u).assocAdjunction a b c).unit = u a.pt b.pt c.pt := rfl

@[simp]
theorem lbl_assocAdjunction_counit (a b c : Skeletal G H A) :
    lbl ((tensorAssociator ω u).assocAdjunction a b c).counit = -u a.pt b.pt c.pt := rfl

/-- The unit of the reversed adjunction `a• ⊣ a` is the inverse of the counit of `a ⊣ a•`. -/
@[simp]
theorem lbl_assocInvAdjunction_unit (a b c : Skeletal G H A) :
    lbl ((tensorAssociator ω u).assocInvAdjunction a b c).unit = u a.pt b.pt c.pt := by
  simp [TensorAssociator.assocInvAdjunction]

/-- The counit of the reversed adjunction `a• ⊣ a` is the inverse of the unit of `a ⊣ a•`. -/
@[simp]
theorem lbl_assocInvAdjunction_counit (a b c : Skeletal G H A) :
    lbl ((tensorAssociator ω u).assocInvAdjunction a b c).counit = -u a.pt b.pt c.pt := by
  simp [TensorAssociator.assocInvAdjunction]

/-! ### Cells tensored with an object -/

@[simp]
theorem lbl_whiskerTensorLeft {f : b ⟶ c} {g : c ⟶ b} (e : 𝟙 b ≅ f ≫ g) :
    lbl ((tensorAssociator ω u).whiskerTensorLeft a e).hom = lbl e.hom := by
  simp [TensorAssociator.whiskerTensorLeft]

@[simp]
theorem lbl_whiskerTensorRight {f : b ⟶ c} {g : c ⟶ b} (e : 𝟙 b ≅ f ≫ g) :
    lbl ((tensorAssociator ω u).whiskerTensorRight e a).hom = lbl e.hom := by
  simp [TensorAssociator.whiskerTensorRight]

/-- The interchange cells of the tensor product are the values of the form `ω`. -/
@[simp]
theorem lbl_tensorInterchange (f : a ⟶ b) (g : c ⟶ d) :
    lbl ((tensorAssociator ω u).tensorInterchange f g).hom = ω (deg g) (deg f) := by
  simp [TensorAssociator.tensorInterchange]

/-! ### The braiding -/

section Braiding

variable (hω : ∀ x y, ω x y = -ω y x) (χ : G → G → H) (v : G → G → A)

@[simp]
theorem deg_bApp (a b : Skeletal G H A) :
    deg (Braiding.bApp (braiding ω hω u χ v) a b) = χ a.pt b.pt := rfl

@[simp]
theorem deg_bInvApp (a b : Skeletal G H A) :
    deg (Braiding.bInvApp (braiding ω hω u χ v) a b) = -χ a.pt b.pt := rfl

@[simp]
theorem lbl_bNat (f : a ⟶ a') (g : b ⟶ b') :
    lbl (Braiding.bNat (braiding ω hω u χ v) f g).hom = ω (deg g) (deg f) := rfl

@[simp]
theorem lbl_bInvNat (f : a ⟶ a') (g : b ⟶ b') :
    lbl (Braiding.bInvNat (braiding ω hω u χ v) f g).hom = -ω (deg g) (deg f) := rfl

@[simp]
theorem lbl_bCounitIso (a b : Skeletal G H A) :
    lbl (Braiding.bCounitIso (braiding ω hω u χ v) a b).hom = -v a.pt b.pt := rfl

@[simp]
theorem lbl_bAdjunction_unit (a b : Skeletal G H A) :
    lbl (Braiding.bAdjunction (braiding ω hω u χ v) a b).unit = v a.pt b.pt := rfl

@[simp]
theorem lbl_bAdjunction_counit (a b : Skeletal G H A) :
    lbl (Braiding.bAdjunction (braiding ω hω u χ v) a b).counit = -v a.pt b.pt := rfl

end Braiding

end Supplements.Skeletal
