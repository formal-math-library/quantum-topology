import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.Module

/-!
# Twisting a braiding by the signs of two involutions

Let `s` and `t` be endomorphisms of objects `X` and `Y` of a linear monoidal category over a
field `k` of characteristic zero.  The sign operator `TensorCat.signTwist k s t` is the
endomorphism `(1 + s ⊗ 1 + 1 ⊗ t - s ⊗ t) / 2` of `X ⊗ Y`; for involutions it is `-1` on the
tensor product of the two `-1`-eigenspaces and `1` on the other three.  Composing a braiding
with the sign operators of a family of involutions that is compatible with tensor products
gives a new braiding: the lemmas of this file are the involutivity, the naturality and the
two hexagon identities which that requires.

## Main results

* `TensorCat.signTwist_comp_self`: the sign operator of two involutions is an involution.
* `TensorCat.signTwist_id_left`, `TensorCat.signTwist_id_right`,
  `TensorCat.signTwist_neg_id_neg_id`: its values on `1` and `-1`.
* `TensorCat.signTwist_comp_tensorHom`: the sign operator is natural for morphisms
  intertwining the endomorphisms.
* `TensorCat.signTwist_comp_braiding`: it commutes with a braiding.
* `TensorCat.signTwist_hexagon_forward`, `TensorCat.signTwist_hexagon_reverse`: the two
  hexagon identities for a braiding composed with sign operators.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- For endomorphisms `A` and `B` of an object, the endomorphism `(1 + A + B - A B) / 2`.
When `A` and `B` are commuting involutions it is the involution acting by `-1` where both
`A` and `B` act by `-1`, and by `1` elsewhere. -/
def signPoly {W : C} (A B : W ⟶ W) : W ⟶ W :=
  (2⁻¹ : k) • (𝟙 W + A + B - A ≫ B)

variable {k}

theorem signPoly_comp {W W' : C} {A B : W ⟶ W} {A' B' : W' ⟶ W'} (φ : W ⟶ W')
    (hA : A ≫ φ = φ ≫ A') (hB : B ≫ φ = φ ≫ B') :
    signPoly k A B ≫ φ = φ ≫ signPoly k A' B' := by
  simp only [signPoly, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Category.comp_id, Category.assoc, hA, hB, reassoc_of% hA]

theorem signPoly_comm {W : C} (A B : W ⟶ W) (hAB : A ≫ B = B ≫ A) :
    signPoly k A B = signPoly k B A := by
  simp only [signPoly, hAB]
  module

section CharZero

variable [CharZero k]

theorem signPoly_comp_signPoly {W : C} (A B D : W ⟶ W) (hA : A ≫ A = 𝟙 W)
    (hAB : A ≫ B = B ≫ A) :
    signPoly k A B ≫ signPoly k A D = signPoly k A (B ≫ D) := by
  have h1 : ∀ {Z : C} (f : W ⟶ Z), A ≫ A ≫ f = f := fun f => by
    rw [← Category.assoc, hA, Category.id_comp]
  have h2 : ∀ {Z : C} (f : W ⟶ Z), B ≫ A ≫ f = A ≫ B ≫ f := fun f => by
    rw [← Category.assoc, ← hAB, Category.assoc]
  simp only [signPoly, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Category.comp_id, Category.assoc, h1, h2, hA, ← hAB]
  module

theorem signPoly_comp_signPoly' {W : C} (A B D : W ⟶ W) (hA : A ≫ A = 𝟙 W)
    (hAB : A ≫ B = B ≫ A) (hAD : A ≫ D = D ≫ A) :
    signPoly k B A ≫ signPoly k D A = signPoly k (B ≫ D) A := by
  rw [← signPoly_comm A B hAB, ← signPoly_comm A D hAD, signPoly_comp_signPoly A B D hA hAB]
  exact signPoly_comm _ _ (by rw [reassoc_of% hAB, hAD, Category.assoc])

theorem signPoly_comp_self {W : C} (A B : W ⟶ W) (hA : A ≫ A = 𝟙 W) (hB : B ≫ B = 𝟙 W)
    (hAB : A ≫ B = B ≫ A) : signPoly k A B ≫ signPoly k A B = 𝟙 W := by
  rw [signPoly_comp_signPoly A B B hA hAB, hB]
  simp only [signPoly, Category.comp_id]
  module

end CharZero

variable [MonoidalCategory C]

variable (k) in
/-- The sign operator of an endomorphism `s` of `X` and an endomorphism `t` of `Y`: the
endomorphism `(1 + s ⊗ 1 + 1 ⊗ t - s ⊗ t) / 2` of `X ⊗ Y`.  For involutions `s` and `t` it
acts by `-1` on the tensor product of their `-1`-eigenspaces and by `1` on the tensor
products of the other three pairs of eigenspaces. -/
def signTwist {X Y : C} (s : X ⟶ X) (t : Y ⟶ Y) : X ⊗ Y ⟶ X ⊗ Y :=
  signPoly k (s ▷ Y) (X ◁ t)

variable {X Y Z : C}

theorem signTwist_comp_self [CharZero k] (s : X ⟶ X) (t : Y ⟶ Y) (hs : s ≫ s = 𝟙 X)
    (ht : t ≫ t = 𝟙 Y) : signTwist k s t ≫ signTwist k s t = 𝟙 (X ⊗ Y) :=
  signPoly_comp_self _ _ (by rw [← comp_whiskerRight, hs, id_whiskerRight])
    (by rw [← MonoidalCategory.whiskerLeft_comp, ht, MonoidalCategory.whiskerLeft_id])
    (whisker_exchange s t).symm

theorem signTwist_id_left [CharZero k] (t : Y ⟶ Y) : signTwist k (𝟙 X) t = 𝟙 (X ⊗ Y) := by
  simp only [signTwist, signPoly, id_whiskerRight, Category.id_comp]
  module

theorem signTwist_id_right [CharZero k] (s : X ⟶ X) : signTwist k s (𝟙 Y) = 𝟙 (X ⊗ Y) := by
  simp only [signTwist, signPoly, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  module

theorem signTwist_neg_id_neg_id [CharZero k] [MonoidalPreadditive C] :
    signTwist k (-𝟙 X) (-𝟙 Y) = -𝟙 (X ⊗ Y) := by
  have h1 : (-𝟙 X) ▷ Y = -𝟙 (X ⊗ Y) := by
    rw [← id_whiskerRight]
    exact (tensorRight Y).map_neg
  have h2 : X ◁ (-𝟙 Y) = -𝟙 (X ⊗ Y) := by
    rw [← MonoidalCategory.whiskerLeft_id]
    exact (tensorLeft X).map_neg
  simp only [signTwist, signPoly, h1, h2, Preadditive.comp_neg, Category.comp_id]
  module

theorem signTwist_comp_tensorHom {X' Y' : C} {s : X ⟶ X} {t : Y ⟶ Y} {s' : X' ⟶ X'}
    {t' : Y' ⟶ Y'} (f : X ⟶ X') (g : Y ⟶ Y') (hf : s ≫ f = f ≫ s') (hg : t ≫ g = g ≫ t') :
    signTwist k s t ≫ (f ⊗ₘ g) = (f ⊗ₘ g) ≫ signTwist k s' t' :=
  signPoly_comp _
    (by rw [tensorHom_def, ← comp_whiskerRight_assoc, hf, comp_whiskerRight_assoc,
      Category.assoc, whisker_exchange])
    (by rw [tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, hg,
      MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ← whisker_exchange])

theorem signTwist_comp_braiding [BraidedCategory C] (s : X ⟶ X) (t : Y ⟶ Y) :
    signTwist k s t ≫ (β_ X Y).hom = (β_ X Y).hom ≫ signTwist k t s := by
  rw [signTwist, signTwist, signPoly_comm (t ▷ X) (Y ◁ s) (whisker_exchange t s).symm]
  exact signPoly_comp _ (BraidedCategory.braiding_naturality_left s Y)
    (BraidedCategory.braiding_naturality_right X t)

section Hexagon

variable [MonoidalPreadditive C] [MonoidalLinear k C]

theorem signPoly_whiskerRight {W : C} (A B : W ⟶ W) (Z : C) :
    signPoly k A B ▷ Z = signPoly k (A ▷ Z) (B ▷ Z) := by
  have h : ∀ f g : W ⟶ W, (f - g) ▷ Z = f ▷ Z - g ▷ Z :=
    fun _ _ => (tensorRight Z).map_sub
  simp [signPoly, h]

theorem whiskerLeft_signPoly (Z : C) {W : C} (A B : W ⟶ W) :
    Z ◁ signPoly k A B = signPoly k (Z ◁ A) (Z ◁ B) := by
  have h : ∀ f g : W ⟶ W, Z ◁ (f - g) = Z ◁ f - Z ◁ g :=
    fun _ _ => (tensorLeft Z).map_sub
  simp [signPoly, h]

variable [CharZero k] [BraidedCategory C]

/-- The first hexagon identity for the braiding `c_{X,Y}` composed with the sign operators of
endomorphisms `s`, `t`, `u` of `X`, `Y`, `Z`, of which `s` is an involution, and of `t ⊗ u`
on `Y ⊗ Z`. -/
theorem signTwist_hexagon_forward (s : X ⟶ X) (t : Y ⟶ Y) (u : Z ⟶ Z) (hs : s ≫ s = 𝟙 X) :
    (α_ X Y Z).hom ≫ (signTwist k s (t ⊗ₘ u) ≫ (β_ X (Y ⊗ Z)).hom) ≫ (α_ Y Z X).hom =
      (signTwist k s t ≫ (β_ X Y).hom) ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ (signTwist k s u ≫ (β_ X Z).hom) := by
  have h1 : signPoly k (s ▷ Y ▷ Z) ((X ◁ t) ▷ Z ≫ (X ⊗ Y) ◁ u) ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ signTwist k s (t ⊗ₘ u) :=
    signPoly_comp _ (associator_naturality_left s Y Z) (by simp [tensorHom_def])
  have h2 : signPoly k (s ▷ Y ▷ Z) ((X ⊗ Y) ◁ u) ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom =
      ((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom) ≫ signPoly k (Y ◁ s ▷ Z) (Y ◁ X ◁ u) :=
    signPoly_comp _
      (by rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
        comp_whiskerRight_assoc, associator_naturality_middle, Category.assoc])
      (by rw [whisker_exchange_assoc, associator_naturality_right, Category.assoc])
  have h3 : signPoly k (s ▷ Y ▷ Z) ((X ◁ t) ▷ Z) ≫ signPoly k (s ▷ Y ▷ Z) ((X ⊗ Y) ◁ u) =
      signPoly k (s ▷ Y ▷ Z) ((X ◁ t) ▷ Z ≫ (X ⊗ Y) ◁ u) :=
    signPoly_comp_signPoly _ _ _
      (by rw [← comp_whiskerRight, ← comp_whiskerRight, hs, id_whiskerRight, id_whiskerRight])
      (by rw [← comp_whiskerRight, ← comp_whiskerRight, whisker_exchange])
  calc (α_ X Y Z).hom ≫ (signTwist k s (t ⊗ₘ u) ≫ (β_ X (Y ⊗ Z)).hom) ≫ (α_ Y Z X).hom
      = signPoly k (s ▷ Y ▷ Z) ((X ◁ t) ▷ Z ≫ (X ⊗ Y) ◁ u) ≫
          (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom := by
        rw [reassoc_of% h1, Category.assoc]
    _ = signPoly k (s ▷ Y ▷ Z) ((X ◁ t) ▷ Z) ≫ (signPoly k (s ▷ Y ▷ Z) ((X ⊗ Y) ◁ u) ≫
          (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom) ≫ Y ◁ (β_ X Z).hom := by
        rw [BraidedCategory.hexagon_forward, ← h3]
        simp only [Category.assoc]
    _ = (signTwist k s t ≫ (β_ X Y).hom) ▷ Z ≫ (α_ Y X Z).hom ≫
          Y ◁ (signTwist k s u ≫ (β_ X Z).hom) := by
        rw [h2]
        simp only [signTwist, signPoly_whiskerRight, whiskerLeft_signPoly, comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The second hexagon identity for the braiding `c_{X,Y}` composed with the sign operators
of endomorphisms `s`, `t`, `u` of `X`, `Y`, `Z`, of which `u` is an involution, and of
`s ⊗ t` on `X ⊗ Y`. -/
theorem signTwist_hexagon_reverse (s : X ⟶ X) (t : Y ⟶ Y) (u : Z ⟶ Z) (hu : u ≫ u = 𝟙 Z) :
    (α_ X Y Z).inv ≫ (signTwist k (s ⊗ₘ t) u ≫ (β_ (X ⊗ Y) Z).hom) ≫ (α_ Z X Y).inv =
      X ◁ (signTwist k t u ≫ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫
        (signTwist k s u ≫ (β_ X Z).hom) ▷ Y := by
  have h1 : signPoly k (X ◁ t ▷ Z ≫ s ▷ (Y ⊗ Z)) (X ◁ Y ◁ u) ≫ (α_ X Y Z).inv =
      (α_ X Y Z).inv ≫ signTwist k (s ⊗ₘ t) u :=
    signPoly_comp _ (by simp [tensorHom_def']) (associator_inv_naturality_right X Y u)
  have h2 : signPoly k (s ▷ (Y ⊗ Z)) (X ◁ Y ◁ u) ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv =
      (X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv) ≫ signPoly k (s ▷ Z ▷ Y) ((X ◁ u) ▷ Y) :=
    signPoly_comp _
      (by rw [← whisker_exchange_assoc, associator_inv_naturality_left, Category.assoc])
      (by rw [← MonoidalCategory.whiskerLeft_comp_assoc,
        BraidedCategory.braiding_naturality_right, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_middle, Category.assoc])
  have h3 : signPoly k (X ◁ t ▷ Z) (X ◁ Y ◁ u) ≫ signPoly k (s ▷ (Y ⊗ Z)) (X ◁ Y ◁ u) =
      signPoly k (X ◁ t ▷ Z ≫ s ▷ (Y ⊗ Z)) (X ◁ Y ◁ u) :=
    signPoly_comp_signPoly' _ _ _
      (by rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hu,
        MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id])
      (by rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        whisker_exchange])
      (whisker_exchange s (Y ◁ u))
  calc (α_ X Y Z).inv ≫ (signTwist k (s ⊗ₘ t) u ≫ (β_ (X ⊗ Y) Z).hom) ≫ (α_ Z X Y).inv
      = signPoly k (X ◁ t ▷ Z ≫ s ▷ (Y ⊗ Z)) (X ◁ Y ◁ u) ≫
          (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv := by
        rw [reassoc_of% h1, Category.assoc]
    _ = signPoly k (X ◁ t ▷ Z) (X ◁ Y ◁ u) ≫ (signPoly k (s ▷ (Y ⊗ Z)) (X ◁ Y ◁ u) ≫
          X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv) ≫ (β_ X Z).hom ▷ Y := by
        rw [BraidedCategory.hexagon_reverse, ← h3]
        simp only [Category.assoc]
    _ = X ◁ (signTwist k t u ≫ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫
          (signTwist k s u ≫ (β_ X Z).hom) ▷ Y := by
        rw [h2]
        simp only [signTwist, signPoly_whiskerRight, whiskerLeft_signPoly, comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Hexagon

end TensorCat
