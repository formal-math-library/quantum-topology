import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Parts

/-!
# The coefficients of the product of odd objects

For three odd objects, projecting to the even part of the first two factors and then of the last
two is, up to the positive factor `ratio`, a partial isometry, and the braiding of the first two
factors compares the two projections up to a phase. These are the numbers entering the associator
and the braiding of the extension of `B` by the odd objects.

## Main definitions

* `Canon.OddAmbient.Coefficients`
-/

open CategoryTheory MonoidalCategory ComplexConjugate

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

variable (A : OddAmbient B)

/-- The coefficients of an odd ambient: the ratio of the two even projections of a triple product
of odd objects and the phase by which the braiding exchanges them. -/
structure Coefficients where
  /-- The factor between the two projections. -/
  ratio : ℝ
  ratio_pos : 0 < ratio
  /-- The last two factors, the first two, and the last two again. -/
  evenProj_right_left_right : ∀ {X Y Z : A.carrier}, A.IsOdd X → A.IsOdd Y → A.IsOdd Z →
    X ◁ A.evenProj (Y ⊗ Z) ≫ (α_ X Y Z).inv ≫ A.evenProj (X ⊗ Y) ▷ Z ≫ (α_ X Y Z).hom ≫
      X ◁ A.evenProj (Y ⊗ Z) = (ratio : ℂ) • X ◁ A.evenProj (Y ⊗ Z)
  /-- The first two factors, the last two, and the first two again. -/
  evenProj_left_right_left : ∀ {X Y Z : A.carrier}, A.IsOdd X → A.IsOdd Y → A.IsOdd Z →
    A.evenProj (X ⊗ Y) ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ A.evenProj (Y ⊗ Z) ≫ (α_ X Y Z).inv ≫
      A.evenProj (X ⊗ Y) ▷ Z = (ratio : ℂ) • A.evenProj (X ⊗ Y) ▷ Z
  /-- The phase of the braiding of two odd objects. -/
  phase : ℂ
  norm_phase : ‖phase‖ = 1
  /-- The braiding exchanging the first two factors between the even parts of the last two. -/
  evenProj_braiding : ∀ {X Y Z : A.carrier}, A.IsOdd X → A.IsOdd Y → A.IsOdd Z →
    X ◁ A.evenProj (Y ⊗ Z) ≫ (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ A.evenProj (X ⊗ Z) =
      (phase ^ 2 / (Real.sqrt ratio : ℂ)) •
        (X ◁ A.evenProj (Y ⊗ Z) ≫ (α_ X Y Z).inv ≫ A.evenProj (X ⊗ Y) ▷ Z ≫
          (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ A.evenProj (X ⊗ Z))
  /-- The same for the inverse braiding, with the conjugate phase. -/
  evenProj_braiding_inv : ∀ {X Y Z : A.carrier}, A.IsOdd X → A.IsOdd Y → A.IsOdd Z →
    X ◁ A.evenProj (Y ⊗ Z) ≫ (α_ X Y Z).inv ≫ (β_ Y X).inv ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ A.evenProj (X ⊗ Z) =
      (conj phase ^ 2 / (Real.sqrt ratio : ℂ)) •
        (X ◁ A.evenProj (Y ⊗ Z) ≫ (α_ X Y Z).inv ≫ A.evenProj (X ⊗ Y) ▷ Z ≫
          (β_ Y X).inv ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ A.evenProj (X ⊗ Z))

end OddAmbient

end Canon
