/-
Elementary properties of Frobenius objects.
-/
import Canon.Other.Proofs.Category.Frobenius.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Groupoid

/-!
# Properties of Frobenius objects

A Frobenius object is dual to itself, so every morphism of Frobenius objects is invertible; one of
the two Frobenius equations implies the other; the comultiplication is determined by the monoid
structure and the counit.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

instance {k : Type u} [CommRing k] (A : FrobeniusAlgebra k) : IsFrobeniusObj A.X := A.isFrobenius

instance {k : Type u} [CommRing k] {A B : FrobeniusAlgebra k} (f : A ⟶ B) :
    IsFrobeniusHom f.hom := FrobeniusAlgebra.Hom.isFrobeniusHom_hom f

instance {k : Type u} [CommRing k] {A B : FrobeniusAlgebra k} (f : FrobeniusAlgebra.Hom A B) :
    IsFrobeniusHom f.hom := f.isFrobeniusHom_hom

instance {k : Type u} [CommRing k] (A : CommFrobeniusAlgebra k) : IsCommMonObj A.obj.X :=
  A.property

namespace IsFrobeniusObj

attribute [reassoc] comul_right_mul comul_left_mul

variable (X : C) [MonObj X] [ComonObj X] [IsFrobeniusObj X]

/-- The unit followed by comultiplication, and multiplication followed by the counit, satisfy the
two zigzag identities. -/
@[instance_reducible]
def exactPairing : ExactPairing X X where
  coevaluation' := η[X] ≫ Δ[X]
  evaluation' := μ[X] ≫ ε[X]
  coevaluation_evaluation' := by
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      comul_right_mul_assoc, ComonObj.counit_comul, MonObj.mul_one_assoc]
  evaluation_coevaluation' := by
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      comul_left_mul_assoc, ComonObj.comul_counit, MonObj.one_mul_assoc]

end IsFrobeniusObj

section Zigzag

variable {P Q : C} (c : 𝟙_ C ⟶ P ⊗ P) (d : Q ⊗ Q ⟶ 𝟙_ C) (f : P ⟶ Q)

/-- A morphism at the end of a zigzag can be moved into the copairing. -/
lemma zigzag_comp :
    ((λ_ Q).inv ≫ c ▷ Q ≫ (α_ P P Q).hom ≫ P ◁ (f ▷ Q ≫ d) ≫ (ρ_ P).hom) ≫ f =
      (λ_ Q).inv ≫ (c ≫ (f ⊗ₘ f)) ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ d ≫ (ρ_ Q).hom := by
  simp only [Category.assoc, ← rightUnitor_naturality, MonoidalCategory.whiskerLeft_comp,
    whisker_exchange_assoc]
  congr 1
  simp [tensorHom_def]

/-- A morphism at the start of a zigzag can be moved into the pairing. -/
lemma comp_zigzag :
    f ≫ (λ_ Q).inv ≫ c ▷ Q ≫ (α_ P P Q).hom ≫ P ◁ (f ▷ Q ≫ d) ≫ (ρ_ P).hom =
      (λ_ P).inv ≫ c ▷ P ≫ (α_ P P P).hom ≫ P ◁ ((f ⊗ₘ f) ≫ d) ≫ (ρ_ P).hom := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, tensorHom_def']
  simp

end Zigzag

namespace FrobeniusAlgebra

variable {k : Type u} [CommRing k] {A B : FrobeniusAlgebra k} (f : A ⟶ B)

/-- The candidate inverse of a morphism of Frobenius objects, its transpose under self-duality. -/
def transpose : B.X ⟶ A.X :=
  (λ_ B.X).inv ≫ (η[A.X] ≫ Δ[A.X]) ▷ B.X ≫ (α_ A.X A.X B.X).hom ≫
    A.X ◁ (f.hom ▷ B.X ≫ μ[B.X] ≫ ε[B.X]) ≫ (ρ_ A.X).hom

lemma transpose_comp : transpose f ≫ f.hom = 𝟙 B.X := by
  have h1 : (η[A.X] ≫ Δ[A.X]) ≫ (f.hom ⊗ₘ f.hom) = η[B.X] ≫ Δ[B.X] := by
    rw [Category.assoc, ← IsComonHom.hom_comul, IsMonHom.one_hom_assoc]
  let := IsFrobeniusObj.exactPairing B.X
  have z : (η[B.X] ≫ Δ[B.X]) ▷ B.X ≫ (α_ B.X B.X B.X).hom ≫ B.X ◁ (μ[B.X] ≫ ε[B.X]) =
      (λ_ B.X).hom ≫ (ρ_ B.X).inv := ExactPairing.evaluation_coevaluation B.X B.X
  rw [transpose, zigzag_comp, h1, reassoc_of% z]
  simp

lemma comp_transpose : f.hom ≫ transpose f = 𝟙 A.X := by
  have h1 : (f.hom ⊗ₘ f.hom) ≫ μ[B.X] ≫ ε[B.X] = μ[A.X] ≫ ε[A.X] := by
    rw [← IsMonHom.mul_hom_assoc, IsComonHom.hom_counit]
  let := IsFrobeniusObj.exactPairing A.X
  have z : (η[A.X] ≫ Δ[A.X]) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ (μ[A.X] ≫ ε[A.X]) =
      (λ_ A.X).hom ≫ (ρ_ A.X).inv := ExactPairing.evaluation_coevaluation A.X A.X
  rw [transpose, comp_zigzag, h1, reassoc_of% z]
  simp

/-- Every morphism of Frobenius objects is invertible. -/
instance isIso_hom : IsIso f.hom :=
  ⟨transpose f, comp_transpose f, transpose_comp f⟩

instance isMonHom_inv : IsMonHom (inv f.hom) where
  one_hom := (IsIso.comp_inv_eq _).mpr (IsMonHom.one_hom f.hom).symm
  mul_hom := (IsIso.comp_inv_eq _).mpr (by simp [IsMonHom.mul_hom])

instance isFrobeniusHom_inv : IsFrobeniusHom (inv f.hom) where

instance isIso : IsIso f :=
  ⟨{ hom := inv f.hom }, FrobeniusAlgebra.hom_ext (IsIso.hom_inv_id f.hom),
    FrobeniusAlgebra.hom_ext (IsIso.inv_hom_id f.hom)⟩

instance isGroupoid : IsGroupoid (FrobeniusAlgebra k) where

instance isGroupoid_comm : IsGroupoid (CommFrobeniusAlgebra k) where
  all_isIso f :=
    have : IsIso ((IsCommutative (k := k)).ι.map f) := inferInstance
    isIso_of_fully_faithful (IsCommutative (k := k)).ι f

end FrobeniusAlgebra

end Canon
