import Canon.Other.Proofs.Category.FormalSeries.Category

/-!
# Formal deformations of linear monoidal categories

For a preadditive monoidal category `C` we use the category `C[[t]]` of
`Canon.Category.FormalSeries`, whose morphisms are formal power series in `t` with morphisms of
`C` as coefficients. A formal deformation of `C` keeps the tensor product functor and deforms the
associativity and unit constraints inside `C[[t]]`; two deformations are equivalent when the
identity functor carries a monoidal structure between them which is the identity modulo `t`.
-/

open CategoryTheory MonoidalCategory Finset

namespace Canon

universe v u

open FormalSeriesCat

/-- A formal deformation of a preadditive (in practice `k`-linear) monoidal category `C`:
an associativity constraint and unit constraints in `C[[t]]`, natural in their arguments,
satisfying the pentagon and triangle axioms, whose constant terms are the constraints of `C`.
The objects, morphisms and tensor product are those of `C`, extended to series.


-/
@[ext]
structure FormalDeformation (C : Type u) [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] where
  /-- The deformed associativity constraint. -/
  associator : ∀ X Y Z : C, of ((X ⊗ Y) ⊗ Z) ≅ of (X ⊗ (Y ⊗ Z))
  /-- The deformed left unit constraint. -/
  leftUnitor : ∀ X : C, of (𝟙_ C ⊗ X) ≅ of X
  /-- The deformed right unit constraint. -/
  rightUnitor : ∀ X : C, of (X ⊗ 𝟙_ C) ≅ of X
  /-- The associativity constraint reduces to that of `C` modulo `t`. -/
  associator_coeff_zero : ∀ X Y Z : C, coeff (associator X Y Z).hom 0 = (α_ X Y Z).hom
  /-- The left unit constraint reduces to that of `C` modulo `t`. -/
  leftUnitor_coeff_zero : ∀ X : C, coeff (leftUnitor X).hom 0 = (λ_ X).hom
  /-- The right unit constraint reduces to that of `C` modulo `t`. -/
  rightUnitor_coeff_zero : ∀ X : C, coeff (rightUnitor X).hom 0 = (ρ_ X).hom
  /-- Naturality of the associativity constraint. -/
  associator_naturality : ∀ {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
    const ((f ⊗ₘ g) ⊗ₘ h) ≫ (associator X' Y' Z').hom =
      (associator X Y Z).hom ≫ const (f ⊗ₘ (g ⊗ₘ h))
  /-- Naturality of the left unit constraint. -/
  leftUnitor_naturality : ∀ {X X' : C} (f : X ⟶ X'),
    const (𝟙_ C ◁ f) ≫ (leftUnitor X').hom = (leftUnitor X).hom ≫ const f
  /-- Naturality of the right unit constraint. -/
  rightUnitor_naturality : ∀ {X X' : C} (f : X ⟶ X'),
    const (f ▷ 𝟙_ C) ≫ (rightUnitor X').hom = (rightUnitor X).hom ≫ const f
  /-- The pentagon axiom. -/
  pentagon : ∀ W X Y Z : C,
    whiskerRight (associator W X Y).hom Z ≫ (associator W (X ⊗ Y) Z).hom ≫
        whiskerLeft W (associator X Y Z).hom =
      (associator (W ⊗ X) Y Z).hom ≫ (associator W X (Y ⊗ Z)).hom
  /-- The triangle axiom. -/
  triangle : ∀ X Y : C,
    (associator X (𝟙_ C) Y).hom ≫ whiskerLeft X (leftUnitor Y).hom =
      whiskerRight (rightUnitor X).hom Y

namespace FormalDeformation

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The trivial deformation: all constraints are constant series.

-/
def trivial : FormalDeformation C where
  associator X Y Z := constIso (α_ X Y Z)
  leftUnitor X := constIso (λ_ X)
  rightUnitor X := constIso (ρ_ X)
  associator_coeff_zero X Y Z := rfl
  leftUnitor_coeff_zero X := rfl
  rightUnitor_coeff_zero X := rfl
  associator_naturality f g h := by
    simp only [constIso_hom, const_comp, MonoidalCategory.associator_naturality]
  leftUnitor_naturality f := by
    simp only [constIso_hom, const_comp, MonoidalCategory.leftUnitor_naturality]
  rightUnitor_naturality f := by
    simp only [constIso_hom, const_comp, MonoidalCategory.rightUnitor_naturality]
  pentagon W X Y Z := by
    simp only [constIso_hom, whiskerRight_const, whiskerLeft_const, const_comp,
      MonoidalCategory.pentagon]
  triangle X Y := by
    simp only [constIso_hom, whiskerRight_const, whiskerLeft_const, const_comp,
      MonoidalCategory.triangle]

variable {C}

/-- An equivalence from the deformation `D₁` to the deformation `D₂`: a monoidal structure on
the identity functor of `C[[t]]`, viewed as going from the constraints of `D₁` to those of `D₂`,
whose components are the identity modulo `t`.


-/
structure Equivalence (D₁ D₂ : FormalDeformation C) where
  /-- The comparison on tensor products. -/
  μ : ∀ X Y : C, of (X ⊗ Y) ≅ of (X ⊗ Y)
  /-- The comparison on the unit. -/
  ε : of (𝟙_ C) ≅ of (𝟙_ C)
  /-- The comparison on tensor products is the identity modulo `t`. -/
  μ_coeff_zero : ∀ X Y : C, coeff (μ X Y).hom 0 = 𝟙 (X ⊗ Y)
  /-- The comparison on the unit is the identity modulo `t`. -/
  ε_coeff_zero : coeff ε.hom 0 = 𝟙 (𝟙_ C)
  /-- Naturality of the comparison on tensor products. -/
  μ_naturality : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    const (f ⊗ₘ g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ const (f ⊗ₘ g)
  /-- Compatibility with the associativity constraints. -/
  associativity : ∀ X Y Z : C,
    whiskerRight (μ X Y).hom Z ≫ (μ (X ⊗ Y) Z).hom ≫ (D₁.associator X Y Z).hom =
      (D₂.associator X Y Z).hom ≫ whiskerLeft X (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom
  /-- Compatibility with the left unit constraints. -/
  left_unitality : ∀ X : C, (D₂.leftUnitor X).hom =
    whiskerRight ε.hom X ≫ (μ (𝟙_ C) X).hom ≫ (D₁.leftUnitor X).hom
  /-- Compatibility with the right unit constraints. -/
  right_unitality : ∀ X : C, (D₂.rightUnitor X).hom =
    whiskerLeft X ε.hom ≫ (μ X (𝟙_ C)).hom ≫ (D₁.rightUnitor X).hom

/-- Two formal deformations are equivalent.

-/
def IsEquivalent (D₁ D₂ : FormalDeformation C) : Prop :=
  Nonempty (Equivalence D₁ D₂)

/-- A formal deformation is trivial when it is equivalent to the undeformed category, all of
whose constraints are constant.

-/
def IsTrivial (D : FormalDeformation C) : Prop :=
  IsEquivalent D (trivial C)

end FormalDeformation

end Canon
