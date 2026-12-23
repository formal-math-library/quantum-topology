import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Deformation

/-!
# The monoidal category of the extension by the odd objects

When one of three factors comes from `B` the two bracketings of their product agree and the
associator of the extension is that of the ambient category. On three odd objects it is the
ambient one compressed and scaled by `assocScalar`. The pentagon then reduces to the ambient one,
except on four odd objects, where the defining property of the ratio enters. This gives the
extension its monoidal structure, linear over the complex numbers.

## Main results

* `Canon.OddAmbient.Coefficients.assocHom_inv_id`, `Canon.OddAmbient.Coefficients.assocInv_hom_id`
* `Canon.OddAmbient.Coefficients.pentagon`
* `Canon.OddAmbient.Coefficients.triangle`
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

variable (A : OddAmbient B)

theorem oddProj_whiskerLeft {Z : A.carrier} (hZ : A.even.prop Z) (X : A.carrier) :
    Z ◁ A.oddProj X = A.oddProj (Z ⊗ X) := by
  rw [oddProj, oddProj, ← A.whiskerLeft_evenProj hZ]
  exact ((tensorLeft Z).map_sub).trans (by simp)

theorem oddProj_whiskerRight {Z : A.carrier} (hZ : A.even.prop Z) (X : A.carrier) :
    A.oddProj X ▷ Z = A.oddProj (X ⊗ Z) := by
  rw [oddProj, oddProj, ← A.whiskerRight_evenProj hZ]
  exact ((tensorRight Z).map_sub).trans (by simp)

/-- After the projection to the even part the product is the ambient one. -/
@[reassoc]
theorem evenProj_whiskerRight_prodProj (X W : A.carrier) :
    A.evenProj X ▷ W ≫ A.prodProj X W = A.evenProj X ▷ W := by
  have h : A.evenProj X ≫ A.oddProj X = 0 := by simp [oddProj]
  simp [prodProj, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, h]

/-- After the projection to the even part the product is the ambient one. -/
@[reassoc]
theorem evenProj_whiskerLeft_prodProj (X W : A.carrier) :
    X ◁ A.evenProj W ≫ A.prodProj X W = X ◁ A.evenProj W := by
  have h : A.evenProj W ≫ A.oddProj W = 0 := by simp [oddProj]
  simp [prodProj, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, h]

@[reassoc]
theorem prodProj_whiskerRight_naturality {X X' : A.carrier} (f : X ⟶ X') (W : A.carrier) :
    A.prodProj X W ≫ f ▷ W = f ▷ W ≫ A.prodProj X' W := by
  simpa using A.prodProj_naturality f (𝟙 W)

@[reassoc]
theorem prodProj_whiskerLeft_naturality (W : A.carrier) {X X' : A.carrier} (f : X ⟶ X') :
    A.prodProj W X ≫ W ◁ f = W ◁ f ≫ A.prodProj W X' := by
  simpa using A.prodProj_naturality (𝟙 W) f

/-- The two bracketings of a product of three objects agree when one of them comes from `B`. -/
theorem prodProj_assoc {X Y W : A.carrier}
    (h : A.even.prop X ∨ A.even.prop Y ∨ A.even.prop W) :
    A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W ≫ (α_ X Y W).hom =
      (α_ X Y W).hom ≫ X ◁ A.prodProj Y W ≫ A.prodProj X (Y ⊗ W) := by
  rcases h with h | h | h
  · have e : A.prodProj (X ⊗ Y) W ≫ (α_ X Y W).hom = (α_ X Y W).hom ≫ X ◁ A.prodProj Y W := by
      have hsub : X ◁ A.prodProj Y W =
          𝟙 _ - X ◁ ((A.oddProj Y ⊗ₘ A.oddProj W) ≫ A.oddProj (Y ⊗ W)) :=
        ((tensorLeft X).map_sub).trans (by simp)
      rw [hsub, MonoidalCategory.whiskerLeft_comp, A.oddProj_whiskerLeft h,
        ← id_tensorHom, Preadditive.comp_sub, ← associator_naturality_assoc]
      simp only [prodProj, Preadditive.sub_comp, Category.id_comp, Category.comp_id, Category.assoc]
      rw [← A.oddProj_whiskerLeft h Y, id_tensorHom, A.oddProj_naturality]
    simp [A.prodProj_of_even_left h, e]
  · have e : A.prodProj (X ⊗ Y) W ≫ (α_ X Y W).hom = (α_ X Y W).hom ≫ A.prodProj X (Y ⊗ W) := by
      simp only [prodProj, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        Category.comp_id, Category.assoc]
      rw [← A.oddProj_whiskerLeft h W, ← A.oddProj_whiskerRight h X, ← tensorHom_id,
        ← id_tensorHom, A.oddProj_naturality, associator_naturality_assoc]
    simp [A.prodProj_of_even_left h, A.prodProj_of_even_right _ h, e]
  · have e : A.prodProj X Y ▷ W ≫ (α_ X Y W).hom = (α_ X Y W).hom ≫ A.prodProj X (Y ⊗ W) := by
      have hsub : A.prodProj X Y ▷ W =
          𝟙 _ - ((A.oddProj X ⊗ₘ A.oddProj Y) ≫ A.oddProj (X ⊗ Y)) ▷ W :=
        ((tensorRight W).map_sub).trans (by simp)
      rw [hsub, comp_whiskerRight, A.oddProj_whiskerRight h, ← tensorHom_id,
        Preadditive.sub_comp, Category.assoc, A.oddProj_naturality, associator_naturality_assoc]
      simp only [prodProj, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
      rw [← A.oddProj_whiskerRight h Y, tensorHom_id]
    simp [A.prodProj_of_even_right _ h, e]

/-- Morphisms out of a triple product are determined on the ambient product. -/
theorem prodObj_hom_ext₃ {X Y W Z : A.carrier} {f g : A.prodObj (A.prodObj X Y) W ⟶ Z}
    (h : A.prodπ X Y ▷ W ≫ A.prodπ (A.prodObj X Y) W ≫ f =
      A.prodπ X Y ▷ W ≫ A.prodπ (A.prodObj X Y) W ≫ g) : f = g := by
  simpa [← comp_whiskerRight_assoc] using
    congrArg (A.prodι (A.prodObj X Y) W ≫ A.prodι X Y ▷ W ≫ ·) h

/-- Morphisms out of a quadruple product are determined on the ambient product. -/
theorem prodObj_hom_ext₄ {X Y W V Z : A.carrier}
    {f g : A.prodObj (A.prodObj (A.prodObj X Y) W) V ⟶ Z}
    (h : (A.prodπ X Y ▷ W ≫ A.prodπ (A.prodObj X Y) W) ▷ V ≫ A.prodπ _ V ≫ f =
      (A.prodπ X Y ▷ W ≫ A.prodπ (A.prodObj X Y) W) ▷ V ≫ A.prodπ _ V ≫ g) : f = g := by
  simpa [← comp_whiskerRight_assoc, ← comp_whiskerRight] using
    congrArg (A.prodι _ V ≫ (A.prodι (A.prodObj X Y) W ≫ A.prodι X Y ▷ W) ▷ V ≫ ·) h

/-- The associator of the ambient category compressed to the products. -/
def plainAssoc (X Y W : A.carrier) :
    A.prodObj (A.prodObj X Y) W ⟶ A.prodObj X (A.prodObj Y W) :=
  A.prodι (A.prodObj X Y) W ≫ A.prodι X Y ▷ W ≫ (α_ X Y W).hom ≫ X ◁ A.prodπ Y W ≫
    A.prodπ X (A.prodObj Y W)

/-- The projection to a triple product. -/
@[reassoc]
theorem prodπ_prodι₃ (X Y W : A.carrier) :
    A.prodπ X Y ▷ W ≫ A.prodπ (A.prodObj X Y) W ≫ A.prodι (A.prodObj X Y) W ≫ A.prodι X Y ▷ W =
      A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W := by
  rw [A.prodπ_ι_assoc, A.prodProj_whiskerRight_naturality, ← comp_whiskerRight_assoc, A.prodπ_ι]

/-- The projection to a triple product, bracketed on the right. -/
@[reassoc]
theorem prodπ_prodι₃' (X Y W : A.carrier) :
    X ◁ A.prodπ Y W ≫ A.prodπ X (A.prodObj Y W) ≫ A.prodι X (A.prodObj Y W) ≫ X ◁ A.prodι Y W =
      X ◁ A.prodProj Y W ≫ A.prodProj X (Y ⊗ W) := by
  rw [A.prodπ_ι_assoc, A.prodProj_whiskerLeft_naturality, ← whiskerLeft_comp_assoc, A.prodπ_ι]

@[reassoc]
theorem prodProj_π₃ (X Y W : A.carrier) :
    A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W ≫ A.prodπ X Y ▷ W ≫
      A.prodπ (A.prodObj X Y) W = A.prodπ X Y ▷ W ≫ A.prodπ (A.prodObj X Y) W := by
  rw [A.prodProj_whiskerRight_naturality_assoc, A.prodProj_π, ← comp_whiskerRight_assoc,
    A.prodProj_π]

@[reassoc]
theorem prodProj_π₃' (X Y W : A.carrier) :
    X ◁ A.prodProj Y W ≫ A.prodProj X (Y ⊗ W) ≫ X ◁ A.prodπ Y W ≫
      A.prodπ X (A.prodObj Y W) = X ◁ A.prodπ Y W ≫ A.prodπ X (A.prodObj Y W) := by
  rw [A.prodProj_whiskerLeft_naturality_assoc, A.prodProj_π, ← whiskerLeft_comp_assoc,
    A.prodProj_π]

@[reassoc]
theorem prodι₃_prodProj (X Y W : A.carrier) :
    A.prodι (A.prodObj X Y) W ≫ A.prodι X Y ▷ W ≫ A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W =
      A.prodι (A.prodObj X Y) W ≫ A.prodι X Y ▷ W := by
  rw [← comp_whiskerRight_assoc, A.prodι_proj, ← A.prodProj_whiskerRight_naturality,
    A.prodι_proj_assoc]

@[reassoc]
theorem prodι₃_prodProj' (X Y W : A.carrier) :
    A.prodι X (A.prodObj Y W) ≫ X ◁ A.prodι Y W ≫ X ◁ A.prodProj Y W ≫ A.prodProj X (Y ⊗ W) =
      A.prodι X (A.prodObj Y W) ≫ X ◁ A.prodι Y W := by
  rw [← whiskerLeft_comp_assoc, A.prodι_proj, ← A.prodProj_whiskerLeft_naturality,
    A.prodι_proj_assoc]

/-- With a factor from `B` the compressed associator is a restriction of the ambient one. -/
@[reassoc]
theorem plainAssoc_prodι {X Y W : A.carrier}
    (h : A.even.prop X ∨ A.even.prop Y ∨ A.even.prop W) :
    A.plainAssoc X Y W ≫ A.prodι X (A.prodObj Y W) ≫ X ◁ A.prodι Y W =
      A.prodι (A.prodObj X Y) W ≫ A.prodι X Y ▷ W ≫ (α_ X Y W).hom := by
  simp only [plainAssoc, Category.assoc, A.prodπ_prodι₃']
  rw [← A.prodProj_assoc h, A.prodι₃_prodProj_assoc]

/-- With a factor from `B` the compressed associator is a quotient of the ambient one. -/
@[reassoc]
theorem prodπ_plainAssoc {X Y W : A.carrier}
    (h : A.even.prop X ∨ A.even.prop Y ∨ A.even.prop W) :
    A.prodπ X Y ▷ W ≫ A.prodπ (A.prodObj X Y) W ≫ A.plainAssoc X Y W =
      (α_ X Y W).hom ≫ X ◁ A.prodπ Y W ≫ A.prodπ X (A.prodObj Y W) := by
  simp only [plainAssoc, A.prodπ_prodι₃_assoc]
  rw [reassoc_of% A.prodProj_assoc h, A.prodProj_π₃']

/-- With a product on the right from `B`, the even part of a product is that of its left factor. -/
theorem whiskerLeft_evenProj_comp_evenProj (V E : A.carrier) :
    V ◁ A.evenProj E ≫ A.evenProj (V ⊗ E) = V ◁ A.evenProj E ≫ A.evenProj V ▷ E := by
  have h := A.whiskerRight_evenProj (A.even.part_prop E) V
  calc V ◁ A.evenProj E ≫ A.evenProj (V ⊗ E)
      = V ◁ A.even.partπ E ≫ A.evenProj (V ⊗ A.even.part E) ≫ V ◁ A.even.partι E := by
        rw [A.evenProj_naturality, ← whiskerLeft_comp_assoc]; rfl
    _ = _ := by
        rw [← h, ← whisker_exchange, ← whiskerLeft_comp_assoc]; rfl

/-- Around the middle, the compressed associators of a quadruple product leave one projection. -/
theorem plainAssoc_pentagon_middle {W X Y Z : A.carrier}
    (h : A.even.prop W ∨ A.even.prop (A.prodObj X Y) ∨ A.even.prop Z) :
    A.prodHom (A.plainAssoc W X Y) (𝟙 Z) ≫ A.plainAssoc W (A.prodObj X Y) Z ≫
        A.prodHom (𝟙 W) (A.plainAssoc X Y Z) =
      A.prodι _ Z ≫ (A.prodι (A.prodObj W X) Y ≫ A.prodι W X ▷ Y) ▷ Z ≫
        (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫
          W ◁ (A.prodProj X Y ▷ Z ≫ A.prodProj (X ⊗ Y) Z ≫ (α_ X Y Z).hom) ≫
            W ◁ (X ◁ A.prodπ Y Z ≫ A.prodπ X (A.prodObj Y Z)) ≫ A.prodπ W _ := by
  calc _ = A.prodι _ Z ≫ (A.prodι (A.prodObj W X) Y ≫ A.prodι W X ▷ Y) ▷ Z ≫
        (α_ W X Y).hom ▷ Z ≫ (W ◁ A.prodπ X Y) ▷ Z ≫
          (A.prodπ W (A.prodObj X Y) ▷ Z ≫ A.prodπ _ Z ≫ A.plainAssoc W (A.prodObj X Y) Z) ≫
            A.prodHom (𝟙 W) (A.plainAssoc X Y Z) := by
        simp [prodHom, plainAssoc]
    _ = A.prodι _ Z ≫ (A.prodι (A.prodObj W X) Y ≫ A.prodι W X ▷ Y) ▷ Z ≫
        (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫
          W ◁ (A.prodπ X Y ▷ Z ≫ A.prodπ _ Z ≫ A.plainAssoc X Y Z) ≫ A.prodπ W _ := by
        rw [A.prodπ_plainAssoc h]
        simp only [Category.assoc, A.prodπ_prodHom, id_tensorHom,
          MonoidalCategory.whiskerLeft_comp]
        rw [associator_naturality_middle_assoc]
    _ = _ := by
        simp only [plainAssoc, A.prodπ_prodι₃_assoc, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]

/-- When the outer compressed associators are restrictions, three of them give the ambient path. -/
theorem plainAssoc_pentagon_outer {W X Y Z : A.carrier}
    (h₁ : A.even.prop W ∨ A.even.prop X ∨ A.even.prop Y)
    (h₂ : A.even.prop X ∨ A.even.prop Y ∨ A.even.prop Z) :
    A.prodHom (A.plainAssoc W X Y) (𝟙 Z) ≫ A.plainAssoc W (A.prodObj X Y) Z ≫
        A.prodHom (𝟙 W) (A.plainAssoc X Y Z) =
      A.prodι _ Z ≫ (A.prodι (A.prodObj W X) Y ≫ A.prodι W X ▷ Y) ▷ Z ≫
        (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom ≫
          W ◁ (X ◁ A.prodπ Y Z ≫ A.prodπ X (A.prodObj Y Z)) ≫ A.prodπ W _ := by
  calc _ = A.prodι _ Z ≫ (A.plainAssoc W X Y ≫ A.prodι W (A.prodObj X Y)) ▷ Z ≫
        (α_ W (A.prodObj X Y) Z).hom ≫
          W ◁ (A.prodπ (A.prodObj X Y) Z ≫ A.plainAssoc X Y Z) ≫ A.prodπ W _ := by
        conv_lhs => arg 2; arg 1; unfold plainAssoc
        simp only [Category.assoc, A.prodHom_prodι_assoc, A.prodπ_prodHom,
          id_tensorHom, tensorHom_id, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    _ = A.prodι _ Z ≫ (A.plainAssoc W X Y ≫ A.prodι W (A.prodObj X Y) ≫ W ◁ A.prodι X Y) ▷ Z ≫
        (α_ W (X ⊗ Y) Z).hom ≫
          W ◁ (A.prodπ X Y ▷ Z ≫ A.prodπ (A.prodObj X Y) Z ≫ A.plainAssoc X Y Z) ≫
            A.prodπ W _ := by
        simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
        rw [associator_naturality_middle_assoc]
        rw [← whiskerLeft_comp_assoc W (A.prodι X Y ▷ Z), ← comp_whiskerRight, A.prodι_π]
        simp
    _ = _ := by
        rw [A.plainAssoc_prodι h₁, A.prodπ_plainAssoc h₂]
        simp

/-- When the first two compressed associators are restrictions, three of them give the ambient
path. -/
theorem plainAssoc_pentagon_left {W X Y Z : A.carrier}
    (h₁ : A.even.prop W ∨ A.even.prop X ∨ A.even.prop Y)
    (h₂ : A.even.prop W ∨ A.even.prop (A.prodObj X Y) ∨ A.even.prop Z) :
    A.prodHom (A.plainAssoc W X Y) (𝟙 Z) ≫ A.plainAssoc W (A.prodObj X Y) Z ≫
        A.prodHom (𝟙 W) (A.plainAssoc X Y Z) =
      A.prodι _ Z ≫ (A.prodι (A.prodObj W X) Y ≫ A.prodι W X ▷ Y) ▷ Z ≫
        (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom ≫
          W ◁ (X ◁ A.prodπ Y Z ≫ A.prodπ X (A.prodObj Y Z)) ≫ A.prodπ W _ := by
  calc _ = A.prodHom (A.plainAssoc W X Y) (𝟙 Z) ≫
        (A.plainAssoc W (A.prodObj X Y) Z ≫ A.prodι W _ ≫ W ◁ A.prodι (A.prodObj X Y) Z) ≫
          W ◁ (A.prodι X Y ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ A.prodπ Y Z ≫ A.prodπ X _) ≫
            A.prodπ W _ := by
        rw [show A.prodHom (𝟙 W) (A.plainAssoc X Y Z) = A.prodι W _ ≫ W ◁ (A.prodι _ Z ≫
          A.prodι X Y ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ A.prodπ Y Z ≫ A.prodπ X _) ≫ A.prodπ W _ by
            simp [prodHom, plainAssoc]]
        simp
    _ = A.prodι _ Z ≫ (A.plainAssoc W X Y ≫ A.prodι W (A.prodObj X Y) ≫ W ◁ A.prodι X Y) ▷ Z ≫
        (α_ W (X ⊗ Y) Z).hom ≫ W ◁ ((α_ X Y Z).hom ≫ X ◁ A.prodπ Y Z ≫ A.prodπ X _) ≫
          A.prodπ W _ := by
        rw [A.plainAssoc_prodι h₂]
        simp only [Category.assoc, A.prodHom_prodι_assoc, tensorHom_id, comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp]
        rw [associator_naturality_middle_assoc]
    _ = _ := by
        rw [A.plainAssoc_prodι h₁]
        simp

/-- The short path, when one of its steps is a restriction. -/
theorem plainAssoc_pentagon_short {W X Y Z : A.carrier}
    (h : (A.even.prop (A.prodObj W X) ∨ A.even.prop Y ∨ A.even.prop Z) ∨
      A.even.prop W ∨ A.even.prop X ∨ A.even.prop (A.prodObj Y Z)) :
    A.plainAssoc (A.prodObj W X) Y Z ≫ A.plainAssoc W X (A.prodObj Y Z) =
      A.prodι _ Z ≫ (A.prodι (A.prodObj W X) Y ≫ A.prodι W X ▷ Y) ▷ Z ≫
        (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom ≫
          W ◁ (X ◁ A.prodπ Y Z ≫ A.prodπ X (A.prodObj Y Z)) ≫ A.prodπ W _ := by
  rcases h with h | h
  · calc _ = A.plainAssoc (A.prodObj W X) Y Z ≫ A.prodι _ _ ≫ A.prodι W X ▷ A.prodObj Y Z ≫
          (α_ W X (A.prodObj Y Z)).hom ≫ W ◁ A.prodπ X _ ≫ A.prodπ W _ := by
          conv_lhs => arg 2; unfold plainAssoc
      _ = (A.plainAssoc (A.prodObj W X) Y Z ≫ A.prodι _ _ ≫ A.prodObj W X ◁ A.prodι Y Z) ≫
          A.prodObj W X ◁ A.prodπ Y Z ≫ A.prodι W X ▷ A.prodObj Y Z ≫
          (α_ W X (A.prodObj Y Z)).hom ≫ W ◁ A.prodπ X _ ≫ A.prodπ W _ := by
          simp [← whiskerLeft_comp_assoc]
      _ = _ := by
          rw [A.plainAssoc_prodι h]
          simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
          rw [whisker_exchange_assoc, associator_naturality_right_assoc,
            ← associator_naturality_left_assoc]
  · calc _ = A.prodι _ Z ≫ A.prodι (A.prodObj W X) Y ▷ Z ≫ (α_ _ Y Z).hom ≫
          A.prodObj W X ◁ A.prodπ Y Z ≫ A.prodπ _ _ ≫ A.plainAssoc W X (A.prodObj Y Z) := by
          conv_lhs => arg 1; unfold plainAssoc
          simp
      _ = A.prodι _ Z ≫ A.prodι (A.prodObj W X) Y ▷ Z ≫ (α_ _ Y Z).hom ≫
          A.prodObj W X ◁ A.prodπ Y Z ≫ A.prodι W X ▷ A.prodObj Y Z ≫
            (A.prodπ W X ▷ A.prodObj Y Z ≫ A.prodπ _ _ ≫ A.plainAssoc W X (A.prodObj Y Z)) := by
          simp [← comp_whiskerRight_assoc]
      _ = _ := by
          rw [A.prodπ_plainAssoc h]
          simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
          rw [whisker_exchange_assoc, associator_naturality_right_assoc,
            ← associator_naturality_left_assoc]

theorem prodHom_smul_left {X X' Y Y' : A.carrier} (z : ℂ) (f : X ⟶ X') (g : Y ⟶ Y') :
    A.prodHom (z • f) g = z • A.prodHom f g := by
  simp [prodHom, tensorHom_def]

theorem prodHom_smul_right {X X' Y Y' : A.carrier} (z : ℂ) (f : X ⟶ X') (g : Y ⟶ Y') :
    A.prodHom f (z • g) = z • A.prodHom f g := by
  simp [prodHom, tensorHom_def]

namespace Coefficients

variable {A} (K : A.Coefficients)

theorem assocHom_of_even {X Y W : A.carrier}
    (h : A.even.prop X ∨ A.even.prop Y ∨ A.even.prop W) :
    K.assocHom X Y W = A.plainAssoc X Y W := by
  simp [assocHom, plainAssoc, A.oddScale₃_of_even _ h]

theorem assocHom_of_isOdd {X Y W : A.carrier} (hX : A.IsOdd X) (hY : A.IsOdd Y)
    (hW : A.IsOdd W) : K.assocHom X Y W = K.assocScalar • A.plainAssoc X Y W := by
  simp [assocHom, plainAssoc, A.oddScale₃_of_isOdd _ hX hY hW]

/-- The associator is natural. -/
@[reassoc]
theorem assocHom_naturality {X X' Y Y' W W' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : W ⟶ W') :
    A.prodHom (A.prodHom f g) h ≫ K.assocHom X' Y' W' =
      K.assocHom X Y W ≫ A.prodHom f (A.prodHom g h) := by
  calc _ = A.prodι _ W ≫ A.prodι X Y ▷ W ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ A.oddScale₃ K.assocScalar X' Y' W' ≫
        (α_ X' Y' W').hom ≫ X' ◁ A.prodπ Y' W' ≫ A.prodπ X' _ := by
        rw [assocHom, A.prodHom_prodι_assoc]
        simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, A.prodHom_prodι,
          Category.comp_id, Category.id_comp]
    _ = A.prodι _ W ≫ A.prodι X Y ▷ W ≫ A.oddScale₃ K.assocScalar X Y W ≫ (α_ X Y W).hom ≫
        X ◁ A.prodπ Y W ≫ (f ⊗ₘ A.prodHom g h) ≫ A.prodπ X' _ := by
        rw [← A.oddScale₃_naturality_assoc, associator_naturality_assoc]
        simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, A.prodπ_prodHom,
          Category.comp_id, Category.id_comp]
    _ = _ := by simp [assocHom, A.prodπ_prodHom]

/-- The inverse associator is natural. -/
@[reassoc]
theorem assocInv_naturality {X X' Y Y' W W' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : W ⟶ W') :
    A.prodHom f (A.prodHom g h) ≫ K.assocInv X' Y' W' =
      K.assocInv X Y W ≫ A.prodHom (A.prodHom f g) h := by
  calc _ = A.prodι X _ ≫ X ◁ A.prodι Y W ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ (α_ X' Y' W').inv ≫
        A.oddScale₃ K.assocScalar X' Y' W' ≫ A.prodπ X' Y' ▷ W' ≫ A.prodπ _ W' := by
        rw [assocInv, A.prodHom_prodι_assoc]
        simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, A.prodHom_prodι,
          Category.comp_id, Category.id_comp]
    _ = A.prodι X _ ≫ X ◁ A.prodι Y W ≫ (α_ X Y W).inv ≫ A.oddScale₃ K.assocScalar X Y W ≫
        A.prodπ X Y ▷ W ≫ (A.prodHom f g ⊗ₘ h) ≫ A.prodπ _ W' := by
        rw [associator_inv_naturality_assoc, ← A.oddScale₃_naturality_assoc]
        simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, A.prodπ_prodHom,
          Category.comp_id, Category.id_comp]
    _ = _ := by simp [assocInv, A.prodπ_prodHom]

theorem assocHom_inv_id_homogeneous {X Y W : A.carrier} (hX : A.IsHomogeneous X)
    (hY : A.IsHomogeneous Y) (hW : A.IsHomogeneous W) :
    K.assocHom X Y W ≫ K.assocInv X Y W = 𝟙 _ ∧
      K.assocInv X Y W ≫ K.assocHom X Y W = 𝟙 _ := by
  by_cases h : A.even.prop X ∨ A.even.prop Y ∨ A.even.prop W
  · rw [K.assocHom_of_even h, assocInv, A.oddScale₃_of_even _ h, Category.id_comp]
    refine ⟨?_, ?_⟩
    · rw [A.plainAssoc_prodι_assoc h]
      simp [← comp_whiskerRight_assoc]
    · simp only [Category.assoc]
      rw [A.prodπ_plainAssoc h, Iso.inv_hom_id_assoc]
      simp [← whiskerLeft_comp_assoc]
  simp only [not_or] at h
  have hX := hX.resolve_left h.1
  have hY := hY.resolve_left h.2.1
  have hW := hW.resolve_left h.2.2
  have hl : A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W = A.evenProj (X ⊗ Y) ▷ W := by
    rw [A.prodProj_of_isOdd hX hY, A.evenProj_whiskerRight_prodProj]
  have hr : X ◁ A.prodProj Y W ≫ A.prodProj X (Y ⊗ W) = X ◁ A.evenProj (Y ⊗ W) := by
    rw [A.prodProj_of_isOdd hY hW, A.evenProj_whiskerLeft_prodProj]
  have hlπ := A.prodProj_π₃ X Y W
  have hrπ := A.prodProj_π₃' X Y W
  have hlι := A.prodι₃_prodProj X Y W
  have hrι := A.prodι₃_prodProj' X Y W
  rw [reassoc_of% hl] at hlπ
  rw [reassoc_of% hr] at hrπ
  rw [hl] at hlι
  rw [hr] at hrι
  simp only [assocHom, assocInv, A.oddScale₃_of_isOdd _ hX hY hW, Category.assoc,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  refine ⟨?_, ?_⟩
  · rw [A.prodπ_prodι₃'_assoc, reassoc_of% hr]
    calc _ = (K.assocScalar * K.assocScalar) •
          (A.prodι _ W ≫ A.prodι X Y ▷ W ≫ (A.evenProj (X ⊗ Y) ▷ W ≫ (α_ X Y W).hom ≫
            X ◁ A.evenProj (Y ⊗ W) ≫ (α_ X Y W).inv ≫ A.evenProj (X ⊗ Y) ▷ W) ≫
              A.prodπ X Y ▷ W ≫ A.prodπ _ W) := by
          simp only [Category.assoc, hlπ, reassoc_of% hlι]
      _ = 𝟙 _ := by
          rw [K.evenProj_left_right_left hX hY hW, Linear.smul_comp, Linear.comp_smul,
            Linear.comp_smul, smul_smul, hlπ, K.assocScalar_mul_self, one_smul]
          simp [← comp_whiskerRight_assoc]
  · rw [A.prodπ_prodι₃_assoc, reassoc_of% hl]
    calc _ = (K.assocScalar * K.assocScalar) •
          (A.prodι X _ ≫ X ◁ A.prodι Y W ≫ (X ◁ A.evenProj (Y ⊗ W) ≫ (α_ X Y W).inv ≫
            A.evenProj (X ⊗ Y) ▷ W ≫ (α_ X Y W).hom ≫ X ◁ A.evenProj (Y ⊗ W)) ≫
              X ◁ A.prodπ Y W ≫ A.prodπ X _) := by
          simp only [Category.assoc, hrπ, reassoc_of% hrι]
      _ = 𝟙 _ := by
          rw [K.evenProj_right_left_right hX hY hW, Linear.smul_comp, Linear.comp_smul,
            Linear.comp_smul, smul_smul, hrπ, K.assocScalar_mul_self, one_smul]
          simp [← whiskerLeft_comp_assoc]

/-- The associator is inverted by `assocInv`. -/
theorem assocHom_inv_id {X Y W : A.carrier} (hX : A.inExtension X) (hY : A.inExtension Y)
    (hW : A.inExtension W) : K.assocHom X Y W ≫ K.assocInv X Y W = 𝟙 _ := by
  refine A.prodObj_hom_ext₃ (A.tensor_hom_ext_homogeneous₃ hX hY hW
    fun H J M i j l hH hJ hM => ?_)
  have hn : ((i ⊗ₘ j) ⊗ₘ l) ≫ A.prodπ X Y ▷ W ≫ A.prodπ _ W =
      A.prodπ H J ▷ M ≫ A.prodπ _ M ≫ A.prodHom (A.prodHom i j) l := by
    rw [← tensorHom_id (A.prodπ X Y), ← tensorHom_id (A.prodπ H J), A.prodπ_prodHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, A.prodπ_prodHom,
      Category.comp_id, Category.id_comp]
  simp only [reassoc_of% hn]
  rw [K.assocHom_naturality_assoc, K.assocInv_naturality,
    reassoc_of% (K.assocHom_inv_id_homogeneous hH hJ hM).1, Category.comp_id]

/-- The associator inverts `assocInv`. -/
theorem assocInv_hom_id {X Y W : A.carrier} (hX : A.inExtension X) (hY : A.inExtension Y)
    (hW : A.inExtension W) : K.assocInv X Y W ≫ K.assocHom X Y W = 𝟙 _ := by
  suffices h : (α_ X Y W).hom ≫ X ◁ A.prodπ Y W ≫ A.prodπ X _ ≫ K.assocInv X Y W ≫
      K.assocHom X Y W = (α_ X Y W).hom ≫ X ◁ A.prodπ Y W ≫ A.prodπ X _ by
    have h' := congrArg (A.prodι X _ ≫ X ◁ A.prodι Y W ≫ (α_ X Y W).inv ≫ ·) h
    simpa [← whiskerLeft_comp_assoc] using h'
  refine A.tensor_hom_ext_homogeneous₃ hX hY hW fun H J M i j l hH hJ hM => ?_
  have hn : (i ⊗ₘ (j ⊗ₘ l)) ≫ X ◁ A.prodπ Y W ≫ A.prodπ X _ =
      H ◁ A.prodπ J M ≫ A.prodπ H _ ≫ A.prodHom i (A.prodHom j l) := by
    rw [← id_tensorHom X (A.prodπ Y W), ← id_tensorHom H (A.prodπ J M), A.prodπ_prodHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, A.prodπ_prodHom,
      Category.comp_id, Category.id_comp]
  rw [associator_naturality_assoc, associator_naturality_assoc, reassoc_of% hn, hn,
    K.assocInv_naturality_assoc, K.assocHom_naturality,
    reassoc_of% (K.assocHom_inv_id_homogeneous hH hJ hM).2]

/-- The pentagon when all its associators are restrictions of the ambient one. -/
theorem pentagon_of_even {W X Y Z : A.carrier}
    (h₁ : A.even.prop W ∨ A.even.prop X ∨ A.even.prop Y)
    (h₂ : A.even.prop W ∨ A.even.prop (A.prodObj X Y) ∨ A.even.prop Z)
    (h₃ : A.even.prop X ∨ A.even.prop Y ∨ A.even.prop Z)
    (h₄ : A.even.prop (A.prodObj W X) ∨ A.even.prop Y ∨ A.even.prop Z)
    (h₅ : A.even.prop W ∨ A.even.prop X ∨ A.even.prop (A.prodObj Y Z)) :
    A.prodHom (K.assocHom W X Y) (𝟙 Z) ≫ K.assocHom W (A.prodObj X Y) Z ≫
        A.prodHom (𝟙 W) (K.assocHom X Y Z) =
      K.assocHom (A.prodObj W X) Y Z ≫ K.assocHom W X (A.prodObj Y Z) := by
  rw [K.assocHom_of_even h₁, K.assocHom_of_even h₂, K.assocHom_of_even h₃,
    K.assocHom_of_even h₄, K.assocHom_of_even h₅, A.plainAssoc_pentagon_left h₁ h₂,
    A.plainAssoc_pentagon_short (.inl h₄)]

/-- The pentagon on four odd objects: the ratio undoes the extra projection. -/
theorem pentagon_of_isOdd {W X Y Z : A.carrier} (hW : A.IsOdd W) (hX : A.IsOdd X)
    (hY : A.IsOdd Y) (hZ : A.IsOdd Z) :
    A.prodHom (K.assocHom W X Y) (𝟙 Z) ≫ K.assocHom W (A.prodObj X Y) Z ≫
        A.prodHom (𝟙 W) (K.assocHom X Y Z) =
      K.assocHom (A.prodObj W X) Y Z ≫ K.assocHom W X (A.prodObj Y Z) := by
  have hWX := A.even_prodObj_of_isOdd hW hX
  have hXY := A.even_prodObj_of_isOdd hX hY
  have hYZ := A.even_prodObj_of_isOdd hY hZ
  rw [K.assocHom_of_isOdd hW hX hY, K.assocHom_of_isOdd hX hY hZ,
    K.assocHom_of_even (.inr (.inl hXY)), K.assocHom_of_even (.inl hWX),
    K.assocHom_of_even (.inr (.inr hYZ)), A.prodHom_smul_left, A.prodHom_smul_right,
    A.plainAssoc_pentagon_short (.inl (.inl hWX))]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [A.plainAssoc_pentagon_middle (.inr (.inl hXY)), A.prodProj_of_isOdd hX hY,
    A.evenProj_whiskerRight_prodProj_assoc]
  set τ := W ◁ (X ◁ A.prodπ Y Z ≫ A.prodπ X (A.prodObj Y Z)) ≫ A.prodπ W _ with hτ
  -- the even part of the first pair may be inserted at the end
  have hτP : (W ◁ X ◁ A.evenProj (Y ⊗ Z) ≫ A.evenProj (W ⊗ X ⊗ Y ⊗ Z)) ≫ τ = τ := by
    have hT := A.isOdd_prodObj_of_even_right hX hYZ
    have h : A.evenProj (W ⊗ X ⊗ Y ⊗ Z) ≫ τ = τ := by
      rw [hτ, ← Category.assoc, A.evenProj_naturality, Category.assoc,
        ← A.prodProj_of_isOdd hW hT, A.prodProj_π]
    rw [Category.assoc, h, hτ, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      ← A.prodProj_of_isOdd hY hZ, A.prodProj_π]
  have hins : A.evenProj (W ⊗ X) ▷ Y ▷ Z ≫ (α_ (W ⊗ X) Y Z).hom ≫
      (α_ W X (Y ⊗ Z)).hom ≫ τ = (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom ≫ τ := by
    conv_rhs => rw [← hτP]
    conv_lhs => rw [← hτP]
    simp only [Category.assoc]
    simp only [← associator_naturality_right_assoc]
    rw [← A.evenProj_naturality_assoc, reassoc_of% A.whiskerLeft_evenProj_comp_evenProj,
      whisker_exchange_assoc, associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
      A.evenProj_idem]
  -- the first projection may be inserted at the start
  have hι : (A.prodι (A.prodObj W X) Y ≫ A.prodι W X ▷ Y) ≫ A.evenProj (W ⊗ X) ▷ Y =
      A.prodι (A.prodObj W X) Y ≫ A.prodι W X ▷ Y := by
    rw [Category.assoc, ← comp_whiskerRight, ← A.prodProj_of_isOdd hW hX, A.prodι_proj]
  calc _ = (K.assocScalar * K.assocScalar) • (A.prodι _ Z ≫
        (A.prodι (A.prodObj W X) Y ≫ A.prodι W X ▷ Y) ▷ Z ≫
          (A.evenProj (W ⊗ X) ▷ Y ≫ (α_ W X Y).hom ≫ W ◁ A.evenProj (X ⊗ Y) ≫
            (α_ W X Y).inv ≫ A.evenProj (W ⊗ X) ▷ Y) ▷ Z ≫
          (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom ≫ τ) := by
        conv_lhs => rw [← hι]
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, hins]
        rw [← associator_naturality_middle_assoc]
        simp [hτ]
    _ = _ := by
        rw [K.evenProj_left_right_left hW hX hY]
        simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul,
          K.assocScalar_mul_self, one_smul, hins]

theorem pentagon_homogeneous {W X Y Z : A.carrier} (hW : A.IsHomogeneous W)
    (hX : A.IsHomogeneous X) (hY : A.IsHomogeneous Y) (hZ : A.IsHomogeneous Z) :
    A.prodHom (K.assocHom W X Y) (𝟙 Z) ≫ K.assocHom W (A.prodObj X Y) Z ≫
        A.prodHom (𝟙 W) (K.assocHom X Y Z) =
      K.assocHom (A.prodObj W X) Y Z ≫ K.assocHom W X (A.prodObj Y Z) := by
  rcases hW with hW | hW <;> rcases hX with hX | hX
  · exact K.pentagon_of_even (.inl hW) (.inl hW) (.inl hX)
      (.inl (A.even_prodObj_of_even hW hX)) (.inl hW)
  · rcases hY with hY | hY
    · exact K.pentagon_of_even (.inl hW) (.inl hW) (.inr (.inl hY)) (.inr (.inl hY)) (.inl hW)
    rcases hZ with hZ | hZ
    · exact K.pentagon_of_even (.inl hW) (.inl hW) (.inr (.inr hZ)) (.inr (.inr hZ)) (.inl hW)
    have hWX := A.isOdd_prodObj_of_even_left hW hX
    rw [K.assocHom_of_even (.inl hW), K.assocHom_of_even (.inl hW), K.assocHom_of_isOdd hX hY hZ,
      K.assocHom_of_isOdd hWX hY hZ, K.assocHom_of_even (.inl hW), A.prodHom_smul_right,
      Linear.comp_smul, Linear.comp_smul, Linear.smul_comp,
      A.plainAssoc_pentagon_left (.inl hW) (.inl hW), A.plainAssoc_pentagon_short (.inr (.inl hW))]
  · rcases hY with hY | hY
    · exact K.pentagon_of_even (.inr (.inl hX)) (.inr (.inl (A.even_prodObj_of_even hX hY)))
        (.inl hX) (.inr (.inl hY)) (.inr (.inl hX))
    rcases hZ with hZ | hZ
    · exact K.pentagon_of_even (.inr (.inl hX)) (.inr (.inr hZ))
        (.inl hX) (.inr (.inr hZ)) (.inr (.inl hX))
    have hWX := A.isOdd_prodObj_of_even_right hW hX
    have hXY := A.isOdd_prodObj_of_even_left hX hY
    rw [K.assocHom_of_even (.inr (.inl hX)), K.assocHom_of_isOdd hW hXY hZ,
      K.assocHom_of_even (.inl hX), K.assocHom_of_isOdd hWX hY hZ,
      K.assocHom_of_even (.inr (.inl hX)), Linear.smul_comp, Linear.comp_smul, Linear.smul_comp,
      A.plainAssoc_pentagon_outer (.inr (.inl hX)) (.inl hX),
      A.plainAssoc_pentagon_short (.inr (.inr (.inl hX)))]
  · rcases hY with hY | hY <;> rcases hZ with hZ | hZ
    · exact K.pentagon_of_even (.inr (.inr hY)) (.inr (.inr hZ)) (.inr (.inl hY))
        (.inr (.inl hY)) (.inr (.inr (A.even_prodObj_of_even hY hZ)))
    · have hXY := A.isOdd_prodObj_of_even_right hX hY
      have hYZ := A.isOdd_prodObj_of_even_left hY hZ
      rw [K.assocHom_of_even (.inr (.inr hY)), K.assocHom_of_isOdd hW hXY hZ,
        K.assocHom_of_even (.inr (.inl hY)), K.assocHom_of_even (.inr (.inl hY)),
        K.assocHom_of_isOdd hW hX hYZ, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
        A.plainAssoc_pentagon_outer (.inr (.inr hY)) (.inr (.inl hY)),
        A.plainAssoc_pentagon_short (.inl (.inr (.inl hY)))]
    · have hXY := A.even_prodObj_of_isOdd hX hY
      have hYZ := A.isOdd_prodObj_of_even_right hY hZ
      rw [K.assocHom_of_isOdd hW hX hY, K.assocHom_of_even (.inr (.inl hXY)),
        K.assocHom_of_even (.inr (.inr hZ)), K.assocHom_of_even (.inr (.inr hZ)),
        K.assocHom_of_isOdd hW hX hYZ, A.prodHom_smul_left, Linear.smul_comp, Linear.comp_smul,
        A.plainAssoc_pentagon_middle (.inr (.inl hXY)),
        A.plainAssoc_pentagon_short (.inl (.inr (.inr hZ)))]
      congr 1
      rw [A.prodProj_assoc (.inr (.inr hZ)), ← whiskerLeft_comp_assoc W]
      simp only [Category.assoc, A.prodProj_π₃']
      simp
    · exact K.pentagon_of_isOdd hW hX hY hZ

/-- The associator satisfies the pentagon identity on objects of the extension. -/
theorem pentagon {W X Y Z : A.carrier} (hW : A.inExtension W) (hX : A.inExtension X)
    (hY : A.inExtension Y) (hZ : A.inExtension Z) :
    A.prodHom (K.assocHom W X Y) (𝟙 Z) ≫ K.assocHom W (A.prodObj X Y) Z ≫
        A.prodHom (𝟙 W) (K.assocHom X Y Z) =
      K.assocHom (A.prodObj W X) Y Z ≫ K.assocHom W X (A.prodObj Y Z) := by
  refine A.prodObj_hom_ext₄ (A.tensor_hom_ext_homogeneous₄ hW hX hY hZ
    fun H J M N i j l n hH hJ hM hN => ?_)
  have hn₂ : ((i ⊗ₘ j) ⊗ₘ l) ≫ A.prodπ W X ▷ Y ≫ A.prodπ _ Y =
      (A.prodπ H J ▷ M ≫ A.prodπ _ M) ≫ A.prodHom (A.prodHom i j) l := by
    rw [← tensorHom_id (A.prodπ W X), ← tensorHom_id (A.prodπ H J), Category.assoc,
      A.prodπ_prodHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      A.prodπ_prodHom, Category.comp_id, Category.id_comp]
  have hn : (((i ⊗ₘ j) ⊗ₘ l) ⊗ₘ n) ≫ (A.prodπ W X ▷ Y ≫ A.prodπ _ Y) ▷ Z ≫ A.prodπ _ Z =
      (A.prodπ H J ▷ M ≫ A.prodπ _ M) ▷ N ≫ A.prodπ _ N ≫
        A.prodHom (A.prodHom (A.prodHom i j) l) n := by
    rw [← tensorHom_id _ Z, ← tensorHom_id _ N, A.prodπ_prodHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, hn₂, Category.comp_id, Category.id_comp]
  have h₁ : A.prodHom (A.prodHom (A.prodHom i j) l) n ≫ A.prodHom (K.assocHom W X Y) (𝟙 Z) =
      A.prodHom (K.assocHom H J M) (𝟙 N) ≫ A.prodHom (A.prodHom i (A.prodHom j l)) n := by
    rw [A.prodHom_comp, A.prodHom_comp, K.assocHom_naturality, Category.comp_id, Category.id_comp]
  have h₂ : A.prodHom i (A.prodHom (A.prodHom j l) n) ≫ A.prodHom (𝟙 W) (K.assocHom X Y Z) =
      A.prodHom (𝟙 H) (K.assocHom J M N) ≫ A.prodHom i (A.prodHom j (A.prodHom l n)) := by
    rw [A.prodHom_comp, A.prodHom_comp, K.assocHom_naturality, Category.comp_id, Category.id_comp]
  simp only [reassoc_of% hn]
  rw [reassoc_of% h₁, K.assocHom_naturality_assoc, h₂, K.assocHom_naturality_assoc,
    K.assocHom_naturality, reassoc_of% K.pentagon_homogeneous hH hJ hM hN]

/-- The associator satisfies the triangle identity. -/
theorem triangle (X Y : A.carrier) :
    K.assocHom X (𝟙_ A.carrier) Y ≫ A.prodHom (𝟙 X) (K.leftUnitorHom Y) =
      A.prodHom (K.rightUnitorHom X) (𝟙 Y) := by
  have h : A.even.prop X ∨ A.even.prop (𝟙_ A.carrier) ∨ A.even.prop Y :=
    .inr (.inl A.even.prop_unit)
  rw [K.assocHom_of_even h]
  simp only [prodHom, leftUnitorHom, rightUnitorHom, id_tensorHom, tensorHom_id,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [A.plainAssoc_prodι_assoc h, MonoidalCategory.triangle_assoc]

@[reassoc]
theorem leftUnitorHom_naturality {X Y : A.carrier} (f : X ⟶ Y) :
    A.prodHom (𝟙 (𝟙_ A.carrier)) f ≫ K.leftUnitorHom Y = K.leftUnitorHom X ≫ f := by
  simp [leftUnitorHom, A.prodHom_prodι_assoc]

@[reassoc]
theorem rightUnitorHom_naturality {X Y : A.carrier} (f : X ⟶ Y) :
    A.prodHom f (𝟙 (𝟙_ A.carrier)) ≫ K.rightUnitorHom Y = K.rightUnitorHom X ≫ f := by
  simp [rightUnitorHom, A.prodHom_prodι_assoc]

/-- The left unitor is an isomorphism. -/
def leftUnitorIso (X : A.carrier) : A.prodObj (𝟙_ A.carrier) X ≅ X where
  hom := K.leftUnitorHom X
  inv := (λ_ X).inv ≫ A.prodπ (𝟙_ A.carrier) X
  hom_inv_id := by simp [leftUnitorHom]
  inv_hom_id := by simp [leftUnitorHom, A.prodProj_of_even_left A.even.prop_unit]

/-- The right unitor is an isomorphism. -/
def rightUnitorIso (X : A.carrier) : A.prodObj X (𝟙_ A.carrier) ≅ X where
  hom := K.rightUnitorHom X
  inv := (ρ_ X).inv ≫ A.prodπ X (𝟙_ A.carrier)
  hom_inv_id := by simp [rightUnitorHom]
  inv_hom_id := by simp [rightUnitorHom, A.prodProj_of_even_right _ A.even.prop_unit]

instance : MonoidalCategoryStruct K.Extension where
  tensorObj X Y := K.ofObj (A.prodObj X.obj Y.obj) (A.inExtension_prodObj X.property Y.property)
  tensorHom f g := K.homMk (A.prodHom f.hom g.hom)
  whiskerLeft X _ _ f := K.homMk (A.prodHom (𝟙 X.obj) f.hom)
  whiskerRight f Y := K.homMk (A.prodHom f.hom (𝟙 Y.obj))
  tensorUnit := K.ofObj (𝟙_ A.carrier) inExtension_unit
  associator X Y W := ObjectProperty.isoMk _
    { hom := K.assocHom X.obj Y.obj W.obj
      inv := K.assocInv X.obj Y.obj W.obj
      hom_inv_id := K.assocHom_inv_id X.property Y.property W.property
      inv_hom_id := K.assocInv_hom_id X.property Y.property W.property }
  leftUnitor X := ObjectProperty.isoMk _ (K.leftUnitorIso X.obj)
  rightUnitor X := ObjectProperty.isoMk _ (K.rightUnitorIso X.obj)

@[simp]
theorem tensorObj_obj (X Y : K.Extension) : (X ⊗ Y).obj = A.prodObj X.obj Y.obj :=
  rfl

@[simp]
theorem tensorUnit_obj : (𝟙_ K.Extension).obj = 𝟙_ A.carrier :=
  rfl

@[simp]
theorem tensorHom_hom {X X' Y Y' : K.Extension} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).hom = A.prodHom f.hom g.hom :=
  rfl

@[simp]
theorem whiskerLeft_hom (X : K.Extension) {Y Y' : K.Extension} (f : Y ⟶ Y') :
    (X ◁ f).hom = A.prodHom (𝟙 X.obj) f.hom :=
  rfl

@[simp]
theorem whiskerRight_hom {X X' : K.Extension} (f : X ⟶ X') (Y : K.Extension) :
    (f ▷ Y).hom = A.prodHom f.hom (𝟙 Y.obj) :=
  rfl

@[simp]
theorem associator_hom_hom (X Y W : K.Extension) :
    (α_ X Y W).hom.hom = K.assocHom X.obj Y.obj W.obj :=
  rfl

@[simp]
theorem associator_inv_hom (X Y W : K.Extension) :
    (α_ X Y W).inv.hom = K.assocInv X.obj Y.obj W.obj :=
  rfl

@[simp]
theorem leftUnitor_hom_hom (X : K.Extension) : (λ_ X).hom.hom = K.leftUnitorHom X.obj :=
  rfl

@[simp]
theorem leftUnitor_inv_hom (X : K.Extension) :
    (λ_ X).inv.hom = (λ_ X.obj).inv ≫ A.prodπ (𝟙_ A.carrier) X.obj :=
  rfl

@[simp]
theorem rightUnitor_hom_hom (X : K.Extension) : (ρ_ X).hom.hom = K.rightUnitorHom X.obj :=
  rfl

@[simp]
theorem rightUnitor_inv_hom (X : K.Extension) :
    (ρ_ X).inv.hom = (ρ_ X.obj).inv ≫ A.prodπ X.obj (𝟙_ A.carrier) :=
  rfl

@[simp]
theorem comp_hom {X Y Z : K.Extension} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

@[simp]
theorem id_hom (X : K.Extension) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj :=
  rfl

@[simp]
theorem zero_hom (X Y : K.Extension) : (0 : X ⟶ Y).hom = 0 :=
  rfl

@[simp]
theorem add_hom {X Y : K.Extension} (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom :=
  rfl

@[simp]
theorem smul_hom {X Y : K.Extension} (z : ℂ) (f : X ⟶ Y) : (z • f).hom = z • f.hom :=
  rfl

instance : MonoidalCategory K.Extension :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => K.hom_ext (by simp))
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {_ _ _ _ _ _} _ _ _ _ =>
      K.hom_ext (by simp [A.prodHom_comp]))
    (associator_naturality := fun {_ _ _ _ _ _} f g h =>
      K.hom_ext (K.assocHom_naturality f.hom g.hom h.hom))
    (leftUnitor_naturality := fun {_ _} f => K.hom_ext (K.leftUnitorHom_naturality f.hom))
    (rightUnitor_naturality := fun {_ _} f => K.hom_ext (K.rightUnitorHom_naturality f.hom))
    (pentagon := fun W X Y Z =>
      K.hom_ext (K.pentagon W.property X.property Y.property Z.property))
    (triangle := fun X Y => K.hom_ext (K.triangle X.obj Y.obj))

instance : MonoidalPreadditive K.Extension where
  whiskerLeft_zero := K.hom_ext (by simp [prodHom])
  zero_whiskerRight := K.hom_ext (by simp [prodHom])
  whiskerLeft_add _ _ := K.hom_ext (by simp [prodHom])
  add_whiskerRight _ _ := K.hom_ext (by simp [prodHom])

instance : MonoidalLinear ℂ K.Extension where
  whiskerLeft_smul _ {_ _} _ _ := K.hom_ext (by simp [A.prodHom_smul_right])
  smul_whiskerRight _ {_ _} _ _ := K.hom_ext (by simp [A.prodHom_smul_left])

end Coefficients

end OddAmbient

end Canon

end
