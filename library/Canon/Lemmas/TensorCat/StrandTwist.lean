import Canon.Lemmas.TensorCat.Centralizer
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Double braidings of one strand of a tensor product

In a braided monoidal category `C`, the double braiding `c_{B,A} ∘ c_{A,B}` of two neighbouring
strands of a tensor product of three or four objects is an endomorphism of the product that is
natural in every strand.

* `TensorCat.twistLeft X A M`: the endomorphism of `X ⊗ (A ⊗ M)` that braids `X` twice with
  `A`.
* `TensorCat.twistRight A M X`: the endomorphism of `(A ⊗ M) ⊗ X` that braids `M` twice with
  `X`.
* `TensorCat.twistMid A M N P`: the endomorphism of `(A ⊗ M) ⊗ (N ⊗ P)` that braids `M` twice
  with `N`.
* `TensorCat.whiskerLeft_comp_μ_map_δ`, `TensorCat.whiskerRight_comp_μ_map_δ`: for a monoidal
  functor `ι`, the endomorphism `μ ≫ ι t ≫ δ` of `ι A ⊗ ι B` induced by an endomorphism `t` of
  `A ⊗ B` is natural in `B` and in `A` when `t` is.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

section Functor

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (ι : C ⥤ D) [ι.Monoidal]

/-- The endomorphism of `ι A ⊗ ι B` induced by an endomorphism of `A ⊗ B` is natural in `B`
when the endomorphism is. -/
theorem whiskerLeft_comp_μ_map_δ {A B B' : C} (g : B ⟶ B') {t : A ⊗ B ⟶ A ⊗ B}
    {t' : A ⊗ B' ⟶ A ⊗ B'} (h : A ◁ g ≫ t' = t ≫ A ◁ g) :
    ι.obj A ◁ ι.map g ≫ μ ι A B' ≫ ι.map t' ≫ δ ι A B' =
      (μ ι A B ≫ ι.map t ≫ δ ι A B) ≫ ι.obj A ◁ ι.map g := by
  rw [μ_natural_right_assoc, ← ι.map_comp_assoc, h, ι.map_comp_assoc, ← δ_natural_right]
  simp only [Category.assoc]

/-- The endomorphism of `ι A ⊗ ι B` induced by an endomorphism of `A ⊗ B` is natural in `A`
when the endomorphism is. -/
theorem whiskerRight_comp_μ_map_δ {A A' B : C} (f : A ⟶ A') {t : A ⊗ B ⟶ A ⊗ B}
    {t' : A' ⊗ B ⟶ A' ⊗ B} (h : f ▷ B ≫ t' = t ≫ f ▷ B) :
    ι.map f ▷ ι.obj B ≫ μ ι A' B ≫ ι.map t' ≫ δ ι A' B =
      (μ ι A B ≫ ι.map t ≫ δ ι A B) ≫ ι.map f ▷ ι.obj B := by
  rw [μ_natural_left_assoc, ← ι.map_comp_assoc, h, ι.map_comp_assoc, ← δ_natural_left]
  simp only [Category.assoc]

end Functor

variable [BraidedCategory C]

/-- The double braiding is natural in its second strand. -/
theorem doubleBraiding_naturality_snd (X : C) {A B : C} (f : A ⟶ B) :
    X ◁ f ≫ (β_ X B).hom ≫ (β_ B X).hom = ((β_ X A).hom ≫ (β_ A X).hom) ≫ X ◁ f := by
  rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left,
    Category.assoc]

/-- The endomorphism of `X ⊗ (A ⊗ M)` that braids `X` twice with `A`:
`(c_{A,X} ∘ c_{X,A}) ⊗ M`. -/
def twistLeft (X A M : C) : X ⊗ (A ⊗ M) ⟶ X ⊗ (A ⊗ M) :=
  (α_ X A M).inv ≫ ((β_ X A).hom ≫ (β_ A X).hom) ▷ M ≫ (α_ X A M).hom

/-- The left twist is natural in the strand on the left. -/
theorem twistLeft_naturality_left {X Y : C} (x : X ⟶ Y) (A M : C) :
    x ▷ (A ⊗ M) ≫ twistLeft Y A M = twistLeft X A M ≫ x ▷ (A ⊗ M) := by
  unfold twistLeft
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    doubleBraiding_naturality_left, ← Category.assoc (β_ X A).hom, comp_whiskerRight_assoc,
    associator_naturality_left]
  simp only [Category.assoc]

/-- The left twist is natural in the middle object. -/
theorem twistLeft_naturality_mid (X : C) {A B : C} (f : A ⟶ B) (M : C) :
    X ◁ (f ▷ M) ≫ twistLeft X B M = twistLeft X A M ≫ X ◁ (f ▷ M) := by
  unfold twistLeft
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    doubleBraiding_naturality_snd, comp_whiskerRight_assoc, associator_naturality_middle]
  simp only [Category.assoc]

/-- The left twist is natural in the object on the right. -/
theorem twistLeft_naturality_right (X A : C) {M N : C} (m : M ⟶ N) :
    X ◁ (A ◁ m) ≫ twistLeft X A N = twistLeft X A M ≫ X ◁ (A ◁ m) := by
  unfold twistLeft
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]
  simp only [Category.assoc]

/-- The endomorphism of `(A ⊗ M) ⊗ X` that braids `M` twice with `X`:
`A ⊗ (c_{X,M} ∘ c_{M,X})`. -/
def twistRight (A M X : C) : (A ⊗ M) ⊗ X ⟶ (A ⊗ M) ⊗ X :=
  (α_ A M X).hom ≫ A ◁ ((β_ M X).hom ≫ (β_ X M).hom) ≫ (α_ A M X).inv

/-- The right twist is natural in the object on the left. -/
theorem twistRight_naturality_left {A B : C} (f : A ⟶ B) (M X : C) :
    (f ▷ M) ▷ X ≫ twistRight B M X = twistRight A M X ≫ (f ▷ M) ▷ X := by
  unfold twistRight
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]
  simp only [Category.assoc]

/-- The right twist is natural in the middle object. -/
theorem twistRight_naturality_mid (A : C) {M N : C} (m : M ⟶ N) (X : C) :
    (A ◁ m) ▷ X ≫ twistRight A N X = twistRight A M X ≫ (A ◁ m) ▷ X := by
  unfold twistRight
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    doubleBraiding_naturality_left, ← Category.assoc (β_ M X).hom, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle]
  simp only [Category.assoc]

/-- The endomorphism of `(A ⊗ M) ⊗ (N ⊗ P)` that braids `M` twice with `N`:
`A ⊗ (c_{N,M} ∘ c_{M,N}) ⊗ P`. -/
def twistMid (A M N P : C) : (A ⊗ M) ⊗ (N ⊗ P) ⟶ (A ⊗ M) ⊗ (N ⊗ P) :=
  (α_ A M (N ⊗ P)).hom ≫ A ◁ twistLeft M N P ≫ (α_ A M (N ⊗ P)).inv

/-- The middle twist is natural in the first object. -/
theorem twistMid_naturality_first {A B : C} (f : A ⟶ B) (M N P : C) :
    (f ▷ M) ▷ (N ⊗ P) ≫ twistMid B M N P = twistMid A M N P ≫ (f ▷ M) ▷ (N ⊗ P) := by
  unfold twistMid
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]
  simp only [Category.assoc]

/-- The middle twist is natural in the second object. -/
theorem twistMid_naturality_second (A : C) {M M' : C} (m : M ⟶ M') (N P : C) :
    (A ◁ m) ▷ (N ⊗ P) ≫ twistMid A M' N P = twistMid A M N P ≫ (A ◁ m) ▷ (N ⊗ P) := by
  unfold twistMid
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    twistLeft_naturality_left, whiskerLeft_comp_assoc, associator_inv_naturality_middle]
  simp only [Category.assoc]

/-- The middle twist is natural in the third object. -/
theorem twistMid_naturality_third (A M : C) {N N' : C} (n : N ⟶ N') (P : C) :
    (A ⊗ M) ◁ (n ▷ P) ≫ twistMid A M N' P = twistMid A M N P ≫ (A ⊗ M) ◁ (n ▷ P) := by
  unfold twistMid
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    twistLeft_naturality_mid, whiskerLeft_comp_assoc, associator_inv_naturality_right]
  simp only [Category.assoc]

/-- The middle twist is natural in the fourth object. -/
theorem twistMid_naturality_fourth (A M N : C) {P P' : C} (p : P ⟶ P') :
    (A ⊗ M) ◁ (N ◁ p) ≫ twistMid A M N P' = twistMid A M N P ≫ (A ⊗ M) ◁ (N ◁ p) := by
  unfold twistMid
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    twistLeft_naturality_right, whiskerLeft_comp_assoc, associator_inv_naturality_right]
  simp only [Category.assoc]

end TensorCat
