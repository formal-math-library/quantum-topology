/-
The associator and the braiding of a trivial square-zero extension in degree one.
-/
import Canon.Lemmas.Links3.TensorCat.BiproductWhisker
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The associator and the braiding of a square-zero extension in degree one

For pairs `(a, m)`, `(b, n)`, `(c, p)` of objects of an additive monoidal category, the part of
degree one of `((a, m) ⊗ (b, n)) ⊗ (c, p)` is `(a ⊗ b) ⊗ p ⊞ (a ⊗ n ⊞ m ⊗ b) ⊗ c`.

* `Published3.Links.SquareZero.associatorOne`: the associator on its three summands.
* `Published3.Links.SquareZero.braidingOne`: the braiding on the two summands of the part of degree
  one of `(a, m) ⊗ (b, n)`.
-/

noncomputable section

universe v u

namespace Published3.Links.SquareZero

open CategoryTheory Limits MonoidalCategory
open Published3.Links.BiproductWhisker

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [MonoidalCategory C]

section Associator

variable [MonoidalPreadditive C]

/-- The associator in degree one: on each of the three summands it is the associator of `C`. -/
def associatorOne (a m b n c p : C) :
    (a ⊗ b) ⊗ p ⊞ (a ⊗ n ⊞ m ⊗ b) ⊗ c ≅ a ⊗ (b ⊗ p ⊞ n ⊗ c) ⊞ m ⊗ (b ⊗ c) where
  hom := biprod.desc ((α_ a b p).hom ≫ a ◁ biprod.inl ≫ biprod.inl)
    (biprod.fst ▷ c ≫ (α_ a n c).hom ≫ a ◁ biprod.inr ≫ biprod.inl +
      biprod.snd ▷ c ≫ (α_ m b c).hom ≫ biprod.inr)
  inv := biprod.desc
    (a ◁ biprod.fst ≫ (α_ a b p).inv ≫ biprod.inl +
      a ◁ biprod.snd ≫ (α_ a n c).inv ≫ biprod.inl ▷ c ≫ biprod.inr)
    ((α_ m b c).inv ≫ biprod.inr ▷ c ≫ biprod.inr)
  hom_inv_id := biprod.hom_ext' _ _ (by simp) (whiskerRight_biprod_ext (by simp) (by simp))
  inv_hom_id := biprod.hom_ext' _ _ (whiskerLeft_biprod_ext (by simp) (by simp)) (by simp)

variable (a m b n c p w : C)

@[reassoc (attr := simp)]
theorem inl_associatorOne :
    biprod.inl ≫ (associatorOne a m b n c p).hom =
      (α_ a b p).hom ≫ a ◁ biprod.inl ≫ biprod.inl := by
  simp [associatorOne]

@[reassoc (attr := simp)]
theorem inl_inr_associatorOne :
    biprod.inl ▷ c ≫ biprod.inr ≫ (associatorOne a m b n c p).hom =
      (α_ a n c).hom ≫ a ◁ biprod.inr ≫ biprod.inl := by
  simp [associatorOne]

@[reassoc (attr := simp)]
theorem inr_inr_associatorOne :
    biprod.inr ▷ c ≫ biprod.inr ≫ (associatorOne a m b n c p).hom =
      (α_ m b c).hom ≫ biprod.inr := by
  simp [associatorOne]

@[reassoc (attr := simp)]
theorem inr_associatorOne_inv :
    biprod.inr ≫ (associatorOne a m b n c p).inv =
      (α_ m b c).inv ≫ biprod.inr ▷ c ≫ biprod.inr := by
  simp [associatorOne]

@[reassoc (attr := simp)]
theorem inr_inl_associatorOne_inv :
    a ◁ biprod.inr ≫ biprod.inl ≫ (associatorOne a m b n c p).inv =
      (α_ a n c).inv ≫ biprod.inl ▷ c ≫ biprod.inr := by
  simp [associatorOne]

@[reassoc (attr := simp)]
theorem inl_inl_associatorOne_inv :
    a ◁ biprod.inl ≫ biprod.inl ≫ (associatorOne a m b n c p).inv =
      (α_ a b p).inv ≫ biprod.inl := by
  simp [associatorOne]

@[reassoc (attr := simp)]
theorem whiskerLeft_inl_associatorOne :
    w ◁ biprod.inl ≫ w ◁ (associatorOne a m b n c p).hom =
      w ◁ (α_ a b p).hom ≫ w ◁ a ◁ biprod.inl ≫ w ◁ biprod.inl := by
  rw [← whiskerLeft_comp, inl_associatorOne, whiskerLeft_comp, whiskerLeft_comp]

@[reassoc (attr := simp)]
theorem whiskerLeft_inl_inr_associatorOne :
    w ◁ biprod.inl ▷ c ≫ w ◁ biprod.inr ≫ w ◁ (associatorOne a m b n c p).hom =
      w ◁ (α_ a n c).hom ≫ w ◁ a ◁ biprod.inr ≫ w ◁ biprod.inl := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, inl_inr_associatorOne, whiskerLeft_comp,
    whiskerLeft_comp]

@[reassoc (attr := simp)]
theorem whiskerLeft_inr_inr_associatorOne :
    w ◁ biprod.inr ▷ c ≫ w ◁ biprod.inr ≫ w ◁ (associatorOne a m b n c p).hom =
      w ◁ (α_ m b c).hom ≫ w ◁ biprod.inr := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, inr_inr_associatorOne, whiskerLeft_comp]

@[reassoc (attr := simp)]
theorem inl_associatorOne_whiskerRight :
    biprod.inl ▷ w ≫ (associatorOne a m b n c p).hom ▷ w =
      (α_ a b p).hom ▷ w ≫ (a ◁ biprod.inl) ▷ w ≫ biprod.inl ▷ w := by
  rw [← comp_whiskerRight, inl_associatorOne, comp_whiskerRight, comp_whiskerRight]

@[reassoc (attr := simp)]
theorem inl_inr_associatorOne_whiskerRight :
    biprod.inl ▷ c ▷ w ≫ biprod.inr ▷ w ≫ (associatorOne a m b n c p).hom ▷ w =
      (α_ a n c).hom ▷ w ≫ (a ◁ biprod.inr) ▷ w ≫ biprod.inl ▷ w := by
  rw [← comp_whiskerRight, ← comp_whiskerRight, inl_inr_associatorOne, comp_whiskerRight,
    comp_whiskerRight]

@[reassoc (attr := simp)]
theorem inr_inr_associatorOne_whiskerRight :
    biprod.inr ▷ c ▷ w ≫ biprod.inr ▷ w ≫ (associatorOne a m b n c p).hom ▷ w =
      (α_ m b c).hom ▷ w ≫ biprod.inr ▷ w := by
  rw [← comp_whiskerRight, ← comp_whiskerRight, inr_inr_associatorOne, comp_whiskerRight]

end Associator

section Braiding

variable [BraidedCategory C] (a m b n w : C)

/-- The braiding in degree one: on each of the two summands it is the braiding of `C`. -/
def braidingOne : a ⊗ n ⊞ m ⊗ b ≅ b ⊗ m ⊞ n ⊗ a where
  hom := biprod.desc ((β_ a n).hom ≫ biprod.inr) ((β_ m b).hom ≫ biprod.inl)
  inv := biprod.desc ((β_ m b).inv ≫ biprod.inr) ((β_ a n).inv ≫ biprod.inl)

@[reassoc (attr := simp)]
theorem inl_braidingOne :
    biprod.inl ≫ (braidingOne a m b n).hom = (β_ a n).hom ≫ biprod.inr := by
  simp [braidingOne]

@[reassoc (attr := simp)]
theorem inr_braidingOne :
    biprod.inr ≫ (braidingOne a m b n).hom = (β_ m b).hom ≫ biprod.inl := by
  simp [braidingOne]

@[reassoc (attr := simp)]
theorem whiskerLeft_inl_braidingOne :
    w ◁ biprod.inl ≫ w ◁ (braidingOne a m b n).hom = w ◁ (β_ a n).hom ≫ w ◁ biprod.inr := by
  rw [← whiskerLeft_comp, inl_braidingOne, whiskerLeft_comp]

@[reassoc (attr := simp)]
theorem whiskerLeft_inr_braidingOne :
    w ◁ biprod.inr ≫ w ◁ (braidingOne a m b n).hom = w ◁ (β_ m b).hom ≫ w ◁ biprod.inl := by
  rw [← whiskerLeft_comp, inr_braidingOne, whiskerLeft_comp]

@[reassoc (attr := simp)]
theorem inl_braidingOne_whiskerRight :
    biprod.inl ▷ w ≫ (braidingOne a m b n).hom ▷ w = (β_ a n).hom ▷ w ≫ biprod.inr ▷ w := by
  rw [← comp_whiskerRight, inl_braidingOne, comp_whiskerRight]

@[reassoc (attr := simp)]
theorem inr_braidingOne_whiskerRight :
    biprod.inr ▷ w ≫ (braidingOne a m b n).hom ▷ w = (β_ m b).hom ▷ w ≫ biprod.inl ▷ w := by
  rw [← comp_whiskerRight, inr_braidingOne, comp_whiskerRight]

end Braiding

section Identities

omit [Preadditive C] [HasBinaryBiproducts C]

variable (a b c : C)

/-- Associativity of a functor that preserves tensor products by identities. -/
theorem associator_id :
    𝟙 (a ⊗ b) ▷ c ≫ 𝟙 ((a ⊗ b) ⊗ c) ≫ (α_ a b c).hom =
      (α_ a b c).hom ≫ a ◁ 𝟙 (b ⊗ c) ≫ 𝟙 (a ⊗ b ⊗ c) := by
  simp

/-- Left unitality of a functor that preserves tensor products by identities. -/
theorem leftUnitor_id : (λ_ a).hom = 𝟙 (𝟙_ C) ▷ a ≫ 𝟙 (𝟙_ C ⊗ a) ≫ (λ_ a).hom := by
  simp

/-- Right unitality of a functor that preserves tensor products by identities. -/
theorem rightUnitor_id : (ρ_ a).hom = a ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (a ⊗ 𝟙_ C) ≫ (ρ_ a).hom := by
  simp

end Identities

end Published3.Links.SquareZero
