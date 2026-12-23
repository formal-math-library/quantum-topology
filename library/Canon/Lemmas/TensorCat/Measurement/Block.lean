import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Blocks at the front of a right-nested tensor product

A morphism of two or three neighbouring tensor factors acts at the front of a product
`x₀ ⊗ (x₁ ⊗ (x₂ ⊗ R))` whose tail `R` is arbitrary. The lemmas of this file say how these
actions compose, and that a strand slides over a pair of strands created from the unit object.
They are the diagrammatic moves of the proof that charge measurements generate braids.

* `TensorCat.Measurement.atFirst p R`: `p` on the first two factors.
* `TensorCat.Measurement.pairFirst u X`: a pair created by `u : 𝟙 ⟶ a ⊗ b` in front of `X`.
* `TensorCat.Measurement.blockFirst v R`: the morphism `v` onto a block of three factors, put
  in front of the tail.
-/

universe v u

namespace TensorCat.Measurement

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `p : x ⊗ y ⟶ x' ⊗ y'` acting on the first two factors of `x ⊗ (y ⊗ R)`. -/
def atFirst {x y x' y' : C} (p : x ⊗ y ⟶ x' ⊗ y') (R : C) : x ⊗ (y ⊗ R) ⟶ x' ⊗ (y' ⊗ R) :=
  (α_ x y R).inv ≫ p ▷ R ≫ (α_ x' y' R).hom

/-- The pair of factors `a`, `b` created by `u : 𝟙 ⟶ a ⊗ b` in front of `X`. -/
def pairFirst {a b : C} (u : 𝟙_ C ⟶ a ⊗ b) (X : C) : X ⟶ a ⊗ (b ⊗ X) :=
  (λ_ X).inv ≫ u ▷ X ≫ (α_ a b X).hom

/-- A morphism `v : s ⟶ a ⊗ (b ⊗ c)` onto a block of three factors, in front of the tail `R`. -/
def blockFirst {s a b c : C} (v : s ⟶ a ⊗ (b ⊗ c)) (R : C) : s ⊗ R ⟶ a ⊗ (b ⊗ (c ⊗ R)) :=
  v ▷ R ≫ (α_ a (b ⊗ c) R).hom ≫ a ◁ (α_ b c R).hom

/-- The identity acts at the front as the identity. -/
@[simp] theorem atFirst_id (x y R : C) : atFirst (𝟙 (x ⊗ y)) R = 𝟙 (x ⊗ (y ⊗ R)) := by
  simp [atFirst]

/-- Actions at the front compose. -/
@[reassoc] theorem atFirst_comp {x y x' y' x'' y'' : C} (p : x ⊗ y ⟶ x' ⊗ y')
    (q : x' ⊗ y' ⟶ x'' ⊗ y'') (R : C) : atFirst p R ≫ atFirst q R = atFirst (p ≫ q) R := by
  simp [atFirst]

/-- An action at the front commutes with every morphism of the tail. -/
@[reassoc] theorem atFirst_naturality {x y x' y' R R' : C} (p : x ⊗ y ⟶ x' ⊗ y') (f : R ⟶ R') :
    x ◁ y ◁ f ≫ atFirst p R' = atFirst p R ≫ x' ◁ y' ◁ f := by
  simp only [atFirst, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- Creating a pair in front is natural. -/
@[reassoc] theorem pairFirst_naturality {a b X X' : C} (u : 𝟙_ C ⟶ a ⊗ b) (f : X ⟶ X') :
    f ≫ pairFirst u X' = pairFirst u X ≫ a ◁ b ◁ f := by
  simp only [pairFirst, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- An action on a created pair acts on the creation morphism. -/
@[reassoc] theorem pairFirst_atFirst {a b a' b' : C} (u : 𝟙_ C ⟶ a ⊗ b)
    (p : a ⊗ b ⟶ a' ⊗ b') (X : C) :
    pairFirst u X ≫ atFirst p X = pairFirst (u ≫ p) X := by
  simp [pairFirst, atFirst]

/-- A pair created in front of `c ⊗ R` is a block in front of `R`. -/
theorem pairFirst_eq_blockFirst {a b : C} (u : 𝟙_ C ⟶ a ⊗ b) (c R : C) :
    pairFirst u (c ⊗ R) = blockFirst (pairFirst u c) R := by
  simp only [pairFirst, blockFirst]
  monoidal

/-- A pair created behind the first factor `a` of `a ⊗ R` is a block in front of `R`. -/
theorem whiskerLeft_pairFirst_eq_blockFirst {b c : C} (w : 𝟙_ C ⟶ b ⊗ c) (a R : C) :
    a ◁ pairFirst w R = blockFirst ((ρ_ a).inv ≫ a ◁ w) R := by
  simp only [pairFirst, blockFirst]
  monoidal

/-- An action on the first two factors of a block acts on the morphism of the block. -/
@[reassoc] theorem blockFirst_atFirst {s a b a' b' c : C} (v : s ⟶ a ⊗ (b ⊗ c))
    (p : a ⊗ b ⟶ a' ⊗ b') (R : C) :
    blockFirst v R ≫ atFirst p (c ⊗ R) = blockFirst (v ≫ atFirst p c) R := by
  simp only [blockFirst, atFirst, comp_whiskerRight, Category.assoc]
  monoidal

/-- An action on the last two factors of a block acts on the morphism of the block. -/
@[reassoc] theorem blockFirst_whiskerLeft_atFirst {s a b c b' c' : C} (v : s ⟶ a ⊗ (b ⊗ c))
    (p : b ⊗ c ⟶ b' ⊗ c') (R : C) :
    blockFirst v R ≫ a ◁ atFirst p R = blockFirst (v ≫ a ◁ p) R := by
  simp only [blockFirst, atFirst, comp_whiskerRight, Category.assoc]
  monoidal

/-- A strand `x` that crosses a pair created from the unit, first its first and then its second
strand, is the pair created on the other side of `x`, as soon as this holds without a tail. -/
theorem slide_pairFirst {a b x : C} (u : 𝟙_ C ⟶ a ⊗ b) (P : x ⊗ a ⟶ a ⊗ x)
    (Q : x ⊗ b ⟶ b ⊗ x)
    (h : (ρ_ x).inv ≫ x ◁ u ≫ (α_ x a b).inv ≫ P ▷ b ≫ (α_ a x b).hom ≫ a ◁ Q =
      pairFirst u x) (R : C) :
    x ◁ pairFirst u R ≫ atFirst P (b ⊗ R) ≫ a ◁ atFirst Q R = pairFirst u (x ⊗ R) := by
  rw [pairFirst_eq_blockFirst, ← h]
  simp only [pairFirst, blockFirst, atFirst]
  monoidal

variable [BraidedCategory C]

/-- A strand slides over a pair created from the unit with positive crossings. -/
theorem slide_braiding {a b : C} (u : 𝟙_ C ⟶ a ⊗ b) (x R : C) :
    x ◁ pairFirst u R ≫ atFirst (β_ x a).hom (b ⊗ R) ≫ a ◁ atFirst (β_ x b).hom R =
      pairFirst u (x ⊗ R) := by
  refine slide_pairFirst u _ _ ?_ R
  have h : x ◁ u ≫ (β_ x (a ⊗ b)).hom = (β_ x (𝟙_ C)).hom ≫ u ▷ x :=
    BraidedCategory.braiding_naturality_right x u
  rw [BraidedCategory.braiding_tensor_right_hom] at h
  rw [pairFirst]
  have h' := congrArg (fun f => (ρ_ x).inv ≫ f ≫ (α_ a b x).hom) h
  simpa [braiding_tensorUnit_right] using h'

/-- A strand slides over a pair created from the unit with negative crossings. -/
theorem slide_braiding_inv {a b : C} (u : 𝟙_ C ⟶ a ⊗ b) (x R : C) :
    x ◁ pairFirst u R ≫ atFirst (β_ a x).inv (b ⊗ R) ≫ a ◁ atFirst (β_ b x).inv R =
      pairFirst u (x ⊗ R) := by
  refine slide_pairFirst u _ _ ?_ R
  have h : u ▷ x ≫ (β_ (a ⊗ b) x).hom = (β_ (𝟙_ C) x).hom ≫ x ◁ u :=
    BraidedCategory.braiding_naturality_left u x
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  have h' := congrArg (fun f => (λ_ x).inv ≫ f ≫ (α_ x a b).inv ≫ (β_ a x).inv ▷ b ≫
    (α_ a x b).hom ≫ a ◁ (β_ b x).inv) h
  rw [pairFirst]
  simpa using h'.symm

end TensorCat.Measurement
