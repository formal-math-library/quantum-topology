import Canon.TensorCat.Centralizer
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Lemmas on centralizers in braided monoidal categories

Basic facts about `TensorCat.Centralize`, `TensorCat.centralizer` and
`TensorCat.mugerCenter`: the relation is symmetric, the unit object centralizes everything,
and the objects centralizing a given object are closed under tensor products, retracts,
isomorphisms, finite direct sums and duals.  Hence every centralizer is a replete monoidal
class of objects, closed under retracts.  Taking centralizers reverses inclusions.
-/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-! ### The relation `Centralize` -/

/-- Unfolding of `Centralize`: the double braiding is the identity. -/
theorem centralize_iff {X Y : C} :
    Centralize X Y ↔ (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  Iff.rfl

/-- If `X` and `Y` centralize each other, the braiding `c_{Y,X}` is the inverse of `c_{X,Y}`. -/
theorem Centralize.braiding_hom_eq_inv {X Y : C} (h : Centralize X Y) :
    (β_ Y X).hom = (β_ X Y).inv := by
  have := (Iso.eq_inv_comp (β_ X Y)).mpr h
  simpa using this

/-- Two objects centralize each other as soon as one braiding is the inverse of the other. -/
theorem centralize_of_braiding_hom_eq_inv {X Y : C} (h : (β_ Y X).hom = (β_ X Y).inv) :
    Centralize X Y := by
  unfold Centralize
  rw [h, Iso.hom_inv_id]

/-- Centralizing is a symmetric relation. -/
theorem Centralize.symm {X Y : C} (h : Centralize X Y) : Centralize Y X := by
  unfold Centralize
  rw [h.braiding_hom_eq_inv, Iso.inv_hom_id]

/-- Centralizing is a symmetric relation, as an equivalence. -/
theorem centralize_comm {X Y : C} : Centralize X Y ↔ Centralize Y X :=
  ⟨Centralize.symm, Centralize.symm⟩

/-- The unit object centralizes every object. -/
theorem centralize_unit_left (Y : C) : Centralize (𝟙_ C) Y := by
  unfold Centralize
  simp

/-- Every object centralizes the unit object. -/
theorem centralize_unit_right (X : C) : Centralize X (𝟙_ C) :=
  (centralize_unit_left X).symm

/-- The double braiding is natural in its first argument. -/
theorem doubleBraiding_naturality_left {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (β_ X' Y).hom ≫ (β_ Y X').hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ f ▷ Y := by
  rw [braiding_naturality_left_assoc, braiding_naturality_right]

/-- If `X₁` centralizes `Y`, the double braiding of `X₁ ⊗ X₂` with `Y` is the double braiding
of `X₂` with `Y`, whiskered by `X₁` and conjugated by the associator. -/
theorem Centralize.doubleBraiding_tensor_left {X₁ X₂ Y : C} (h₁ : Centralize X₁ Y) :
    (β_ (X₁ ⊗ X₂) Y).hom ≫ (β_ Y (X₁ ⊗ X₂)).hom =
      (α_ X₁ X₂ Y).hom ≫ X₁ ◁ ((β_ X₂ Y).hom ≫ (β_ Y X₂).hom) ≫ (α_ X₁ X₂ Y).inv := by
  unfold Centralize at h₁
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, h₁]
  simp

/-- The objects centralizing `Y` are closed under tensor products. -/
theorem Centralize.tensor_left {X₁ X₂ Y : C} (h₁ : Centralize X₁ Y) (h₂ : Centralize X₂ Y) :
    Centralize (X₁ ⊗ X₂) Y := by
  unfold Centralize
  rw [h₁.doubleBraiding_tensor_left, h₂]
  simp

/-- The objects centralized by `X` are closed under tensor products. -/
theorem Centralize.tensor_right {X Y₁ Y₂ : C} (h₁ : Centralize X Y₁) (h₂ : Centralize X Y₂) :
    Centralize X (Y₁ ⊗ Y₂) :=
  (h₁.symm.tensor_left h₂.symm).symm

/-- A retract of an object centralizing `Y` centralizes `Y`. -/
theorem Centralize.of_retract {X X' Y : C} (r : Retract X' X) (h : Centralize X Y) :
    Centralize X' Y := by
  unfold Centralize at h ⊢
  have h1 : (β_ X' Y).hom ≫ (β_ Y X').hom =
      (r.i ≫ r.r) ▷ Y ≫ (β_ X' Y).hom ≫ (β_ Y X').hom := by
    rw [r.retract]
    simp
  rw [h1, comp_whiskerRight, Category.assoc, doubleBraiding_naturality_left, reassoc_of% h,
    ← comp_whiskerRight, r.retract, id_whiskerRight]

/-- An object isomorphic to one centralizing `Y` centralizes `Y`. -/
theorem Centralize.of_iso_left {X X' Y : C} (e : X ≅ X') (h : Centralize X Y) :
    Centralize X' Y :=
  h.of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩

/-- An object isomorphic to one centralized by `X` is centralized by `X`. -/
theorem Centralize.of_iso_right {X Y Y' : C} (e : Y ≅ Y') (h : Centralize X Y) :
    Centralize X Y' :=
  (h.symm.of_iso_left e).symm

/-- Centralizing is invariant under isomorphism in both arguments. -/
theorem centralize_congr {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    Centralize X Y ↔ Centralize X' Y' :=
  ⟨fun h => (h.of_iso_left e).of_iso_right e',
    fun h => (h.of_iso_left e.symm).of_iso_right e'.symm⟩

/-- A right dual of an object centralizing `Y` centralizes `Y`. -/
theorem Centralize.of_exactPairing {X X' Y : C} [ExactPairing X X'] (h : Centralize X Y) :
    Centralize X' Y := by
  have key : X ◁ ((β_ X' Y).hom ≫ (β_ Y X').hom) =
      (α_ X X' Y).inv ≫ ((β_ (X ⊗ X') Y).hom ≫ (β_ Y (X ⊗ X')).hom) ≫ (α_ X X' Y).hom := by
    rw [h.doubleBraiding_tensor_left]
    simp
  have hu : (β_ (𝟙_ C) Y).hom ≫ (β_ Y (𝟙_ C)).hom = 𝟙 _ := centralize_unit_left Y
  have hn := doubleBraiding_naturality_left (η_ X X') Y
  have h2 : η_ X X' ▷ Y ≫ (α_ X X' Y).hom ≫ X ◁ ((β_ X' Y).hom ≫ (β_ Y X').hom) =
      η_ X X' ▷ Y ≫ (α_ X X' Y).hom := by
    rw [key, Iso.hom_inv_id_assoc, Category.assoc, reassoc_of% hn, reassoc_of% hu]
  apply (tensorLeftHomEquiv Y X X' (X' ⊗ Y)).injective
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  rw [h2]
  simp

/-- A left dual of an object centralizing `Y` centralizes `Y`. -/
theorem Centralize.of_exactPairing_left {X X' Y : C} [ExactPairing X' X] (h : Centralize X Y) :
    Centralize X' Y :=
  letI : ExactPairing X X' := exactPairing_swap X' X
  h.of_exactPairing

/-- The point of a biproduct of finitely many objects centralizing `Y` centralizes `Y`. -/
theorem Centralize.of_isBilimit [Preadditive C] [MonoidalPreadditive C] {J : Type*} [Fintype J]
    {f : J → C} {b : Bicone f} (hb : b.IsBilimit) {Y : C} (h : ∀ j, Centralize (f j) Y) :
    Centralize b.pt Y := by
  unfold Centralize
  have h1 : (β_ b.pt Y).hom ≫ (β_ Y b.pt).hom =
      (∑ j : J, b.π j ≫ b.ι j) ▷ Y ≫ (β_ b.pt Y).hom ≫ (β_ Y b.pt).hom := by
    rw [IsBilimit.total hb]
    simp
  rw [h1, sum_whiskerRight, Preadditive.sum_comp]
  have h2 : ∀ j : J, (b.π j ≫ b.ι j) ▷ Y ≫ (β_ b.pt Y).hom ≫ (β_ Y b.pt).hom =
      (b.π j ≫ b.ι j) ▷ Y := by
    intro j
    have hj : (β_ (f j) Y).hom ≫ (β_ Y (f j)).hom = 𝟙 _ := h j
    rw [comp_whiskerRight, Category.assoc, doubleBraiding_naturality_left, reassoc_of% hj]
  rw [Finset.sum_congr rfl fun j _ => h2 j, ← sum_whiskerRight, IsBilimit.total hb,
    id_whiskerRight]

/-- Each summand of a biproduct centralizing `Y` centralizes `Y`. -/
theorem Centralize.of_bicone_pt [HasZeroMorphisms C] {J : Type*} {f : J → C} {b : Bicone f}
    {Y : C} (h : Centralize b.pt Y) (j : J) : Centralize (f j) Y :=
  h.of_retract ⟨b.ι j, b.π j, bicone_ι_π_self b j⟩

/-! ### Centralizers of classes of objects -/

/-- Membership in a centralizer, unfolded. -/
theorem centralizer_iff {P : ObjectProperty C} {X : C} :
    centralizer P X ↔ ∀ Y : C, P Y → Centralize X Y :=
  Iff.rfl

/-- Taking centralizers reverses inclusions. -/
theorem centralizer_anti {P Q : ObjectProperty C} (h : P ≤ Q) : centralizer Q ≤ centralizer P :=
  fun _ hX Y hY => hX Y (h Y hY)

/-- Every class of objects is contained in its double centralizer. -/
theorem le_centralizer_centralizer (P : ObjectProperty C) : P ≤ centralizer (centralizer P) :=
  fun _ hX _ hY => (hY _ hX).symm

/-- The triple centralizer is the centralizer. -/
theorem centralizer_centralizer_centralizer (P : ObjectProperty C) :
    centralizer (centralizer (centralizer P)) = centralizer P :=
  le_antisymm (centralizer_anti (le_centralizer_centralizer P))
    (le_centralizer_centralizer (centralizer P))

/-- A class between `P` and its double centralizer has the same centralizer as `P`. -/
theorem centralizer_eq_of_le_of_le {P Q : ObjectProperty C} (h₁ : P ≤ Q)
    (h₂ : Q ≤ centralizer (centralizer P)) : centralizer Q = centralizer P :=
  le_antisymm (centralizer_anti h₁)
    ((centralizer_centralizer_centralizer P).symm.le.trans (centralizer_anti h₂))

/-- The centralizer of a union is the intersection of the centralizers. -/
theorem centralizer_sup (P Q : ObjectProperty C) :
    centralizer (P ⊔ Q) = centralizer P ⊓ centralizer Q := by
  ext X
  constructor
  · intro h
    exact ⟨fun Z hZ => h Z (Or.inl hZ), fun Z hZ => h Z (Or.inr hZ)⟩
  · rintro ⟨h₁, h₂⟩ Y (hY | hY)
    · exact h₁ Y hY
    · exact h₂ Y hY

/-- The centralizer of the empty class is the class of all objects. -/
theorem centralizer_bot : centralizer (⊥ : ObjectProperty C) = ⊤ := by
  ext X
  exact ⟨fun _ => trivial, fun _ _ hY => hY.elim⟩

/-- The unit object lies in every centralizer. -/
theorem centralizer_unit (P : ObjectProperty C) : centralizer P (𝟙_ C) :=
  fun Y _ => centralize_unit_left Y

/-- Centralizers are closed under tensor products. -/
theorem centralizer_tensor {P : ObjectProperty C} {X₁ X₂ : C} (h₁ : centralizer P X₁)
    (h₂ : centralizer P X₂) : centralizer P (X₁ ⊗ X₂) :=
  fun Y hY => (h₁ Y hY).tensor_left (h₂ Y hY)

/-- Centralizers are closed under retracts. -/
theorem centralizer_of_retract {P : ObjectProperty C} {X X' : C} (r : Retract X' X)
    (h : centralizer P X) : centralizer P X' :=
  fun Y hY => (h Y hY).of_retract r

/-- Centralizers are closed under isomorphisms. -/
theorem centralizer_of_iso {P : ObjectProperty C} {X X' : C} (e : X ≅ X')
    (h : centralizer P X) : centralizer P X' :=
  fun Y hY => (h Y hY).of_iso_left e

/-- Centralizers are closed under right duals. -/
theorem centralizer_of_exactPairing {P : ObjectProperty C} {X X' : C} [ExactPairing X X']
    (h : centralizer P X) : centralizer P X' :=
  fun Y hY => (h Y hY).of_exactPairing

/-- Centralizers are closed under left duals. -/
theorem centralizer_of_exactPairing_left {P : ObjectProperty C} {X X' : C} [ExactPairing X' X]
    (h : centralizer P X) : centralizer P X' :=
  fun Y hY => (h Y hY).of_exactPairing_left

/-- Centralizers are closed under finite direct sums. -/
theorem centralizer_of_isBilimit [Preadditive C] [MonoidalPreadditive C] {P : ObjectProperty C}
    {J : Type*} [Fintype J] {f : J → C} {b : Bicone f} (hb : b.IsBilimit)
    (h : ∀ j, centralizer P (f j)) : centralizer P b.pt :=
  fun Y hY => Centralize.of_isBilimit hb fun j => h j Y hY

/-! ### The Müger centre -/

variable (C) in
/-- An object is transparent when it centralizes every object. -/
theorem mugerCenter_iff {X : C} : mugerCenter C X ↔ ∀ Y : C, Centralize X Y :=
  ⟨fun h Y => h Y trivial, fun h Y _ => h Y⟩

variable (C) in
/-- The Müger centre is contained in every centralizer. -/
theorem mugerCenter_le_centralizer (P : ObjectProperty C) : mugerCenter C ≤ centralizer P :=
  centralizer_anti le_top

variable (C) in
/-- The unit object is transparent. -/
theorem mugerCenter_unit : mugerCenter C (𝟙_ C) :=
  centralizer_unit ⊤

variable (C) in
/-- The Müger centre is the class of all objects exactly when every double braiding is an
identity, that is when the braiding is symmetric. -/
theorem mugerCenter_eq_top_iff :
    mugerCenter C = ⊤ ↔ ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · intro h X Y
    have hX : mugerCenter C X := by rw [h]; trivial
    exact hX Y trivial
  · intro h
    ext X
    exact ⟨fun _ => trivial, fun _ Y _ => h X Y⟩

end TensorCat
