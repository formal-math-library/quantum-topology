/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
import Canon.Other.Proofs.Category.FormalSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The formal series over a category form a category

For a preadditive category `C` we verify that `C[[t]]` (`Canon.Category.FormalSeries`) is a
preadditive category, and give the constant series and, when `C` is monoidal, the tensoring of a
series by an object.
-/

open CategoryTheory MonoidalCategory Finset

namespace Canon

universe v u

namespace FormalSeriesCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `C[[t]]` is a category. -/
instance : Category.{v} (FormalSeriesCat C) where
  id_comp f := by
    ext n
    rw [coeff_comp, sum_eq_single (0, n)]
    · simp [coeff_id]
    · rintro ⟨i, j⟩ hp hne
      have : i ≠ 0 := by rintro rfl; simp_all
      simp [coeff_id, this]
    · simp
  comp_id f := by
    ext n
    rw [coeff_comp, sum_eq_single (n, 0)]
    · simp [coeff_id]
    · rintro ⟨i, j⟩ hp hne
      have : j ≠ 0 := by rintro rfl; simp_all
      simp [coeff_id, this]
    · simp
  assoc f g h := by
    ext n
    simp only [coeff_comp, Preadditive.sum_comp, Preadditive.comp_sum, sum_sigma',
      Category.assoc]
    apply sum_nbij' (fun ⟨⟨_, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
      (fun ⟨⟨i, _⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) <;>
      aesop (add simp [add_assoc])

/-- `C[[t]]` has coefficientwise sums. -/
instance : Preadditive (FormalSeriesCat C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (ℕ → (X.obj ⟶ Y.obj)))
  add_comp P Q R (f f' : ℕ → (P.obj ⟶ Q.obj)) g := funext fun n ↦ by
    change ∑ p ∈ antidiagonal n, (f p.1 + f' p.1) ≫ coeff g p.2 =
      (∑ p ∈ antidiagonal n, f p.1 ≫ coeff g p.2) + ∑ p ∈ antidiagonal n, f' p.1 ≫ coeff g p.2
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ Preadditive.add_comp _ _ _ _ _ _
  comp_add P Q R f (g g' : ℕ → (Q.obj ⟶ R.obj)) := funext fun n ↦ by
    change ∑ p ∈ antidiagonal n, coeff f p.1 ≫ (g p.2 + g' p.2) =
      (∑ p ∈ antidiagonal n, coeff f p.1 ≫ g p.2) + ∑ p ∈ antidiagonal n, coeff f p.1 ≫ g' p.2
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ Preadditive.comp_add _ _ _ _ _ _

theorem coeff_add {X Y : FormalSeriesCat C} (f g : X ⟶ Y) (n : ℕ) :
    coeff (f + g) n = coeff f n + coeff g n := rfl

theorem coeff_comp_zero {X Y Z : FormalSeriesCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coeff (f ≫ g) 0 = coeff f 0 ≫ coeff g 0 := by
  simp [coeff_comp]

/-- The constant series at a morphism of `C`. -/
def const {X Y : C} (f : X ⟶ Y) : of X ⟶ of Y :=
  fun n ↦ if n = 0 then f else 0

theorem coeff_const {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    coeff (const f) n = if n = 0 then f else 0 := rfl

theorem const_id (X : C) : const (𝟙 X) = 𝟙 (of X) := rfl

theorem const_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    const f ≫ const g = const (f ≫ g) := by
  ext n
  rw [coeff_comp, sum_eq_single (0, n)]
  · simp only [coeff_const, if_pos]
    split_ifs <;> simp
  · rintro ⟨i, j⟩ hp hne
    have : i ≠ 0 := by rintro rfl; simp_all
    simp [coeff_const, this]
  · simp

/-- The constant series at an isomorphism of `C`. -/
def constIso {X Y : C} (e : X ≅ Y) : of X ≅ of Y where
  hom := const e.hom
  inv := const e.inv
  hom_inv_id := by rw [const_comp, e.hom_inv_id, const_id]
  inv_hom_id := by rw [const_comp, e.inv_hom_id, const_id]

theorem constIso_hom {X Y : C} (e : X ≅ Y) : (constIso e).hom = const e.hom := rfl

variable [MonoidalCategory C]

/-- Tensoring a series on the left by an object, coefficient by coefficient. -/
def whiskerLeft (W : C) {X Y : FormalSeriesCat C} (f : X ⟶ Y) :
    of (W ⊗ X.obj) ⟶ of (W ⊗ Y.obj) :=
  fun n ↦ W ◁ coeff f n

/-- Tensoring a series on the right by an object, coefficient by coefficient. -/
def whiskerRight {X Y : FormalSeriesCat C} (f : X ⟶ Y) (W : C) :
    of (X.obj ⊗ W) ⟶ of (Y.obj ⊗ W) :=
  fun n ↦ coeff f n ▷ W

theorem coeff_whiskerLeft (W : C) {X Y : FormalSeriesCat C} (f : X ⟶ Y) (n : ℕ) :
    coeff (whiskerLeft W f) n = W ◁ coeff f n := rfl

theorem coeff_whiskerRight {X Y : FormalSeriesCat C} (f : X ⟶ Y) (W : C) (n : ℕ) :
    coeff (whiskerRight f W) n = coeff f n ▷ W := rfl

theorem whiskerLeft_const [MonoidalPreadditive C] (W : C) {X Y : C} (f : X ⟶ Y) :
    whiskerLeft W (const f) = const (W ◁ f) := by
  ext n
  rw [coeff_whiskerLeft, coeff_const, coeff_const]
  split_ifs <;> simp

theorem whiskerRight_const [MonoidalPreadditive C] {X Y : C} (f : X ⟶ Y) (W : C) :
    whiskerRight (const f) W = const (f ▷ W) := by
  ext n
  rw [coeff_whiskerRight, coeff_const, coeff_const]
  split_ifs <;> simp

end FormalSeriesCat

end Canon
