/-
Conjugation along the value of the Serre functor at the unit is the fourth dual.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.Conjugation
import Canon.Lemmas.TensorCat.RadfordFourth.Invertible
import Canon.Lemmas.TensorCat.RadfordFourth.Theta

/-!
# Conjugation along the value at the unit is the fourth dual

* `CategoryTheory.δ_comp_doubleDual`: the cotensorator of the square of a monoidal structure on
  the double dual functor whose cotensorator is the canonical comparison is the comparison of
  fourth duals.
* `TensorCat.Presentation.exists_conjugation_iso_fourthDual`: for a presentation of the unit with
  Serre traces in a finite tensor category, a monoidal natural isomorphism from the conjugation
  along the pairing `(ᘁD, D)`, `D` the value at the unit, to the fourth dual.
-/

universe w v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [(doubleDualFunctor C).Monoidal]

/-- If the cotensorator of the double dual is the canonical comparison, the cotensorator of its
square is the comparison of fourth duals. -/
theorem δ_comp_doubleDual
    (hδ : ∀ X Y : C, δ (doubleDualFunctor C) X Y = doubleDualTensorHom X Y) (X Y : C) :
    δ (doubleDualFunctor C ⋙ doubleDualFunctor C) X Y = TensorCat.fourthDualTensorHom X Y := by
  rw [Functor.OplaxMonoidal.comp_δ, hδ, hδ]
  rfl

end CategoryTheory

namespace TensorCat.Presentation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [EnoughProjectives C] [Simple (𝟙_ C)] [(doubleDualFunctor C).Monoidal]

/-- Conjugation along the value at the unit of the Serre functor is monoidally isomorphic to the
fourth dual. -/
theorem exists_conjugation_iso_fourthDual (A : Presentation k C)
    (hS : ∀ P : C, Projective P → ∃ (Z : C) (t : (P ⟶ Z) →ₗ[k] k), IsSerreTrace t)
    (hfin : ∀ X Y : C, FiniteDimensional k (X ⟶ Y))
    (hδ : ∀ X Y : C, δ (doubleDualFunctor C) X Y = doubleDualTensorHom X Y) :
    ∃ (_ : IsIso (η_ (ᘁA.obj : C) A.obj)) (_ : IsIso (ε_ (ᘁA.obj : C) A.obj))
      (f : conjugation (ᘁA.obj : C) A.obj ≅ doubleDualFunctor C ⋙ doubleDualFunctor C),
      NatTrans.IsMonoidal f.hom := by
  have hη := A.isIso_coevaluation hS hfin
  have hε := A.isIso_evaluation hS hfin
  refine ⟨hη, hε, ?_⟩
  obtain ⟨e, he⟩ := A.exists_natIso hS
  let F := doubleDualFunctor C ⋙ doubleDualFunctor C
  let a : ∀ W : C, W ⊗ A.obj ≅ A.obj ⊗ F.obj W := fun W => e.app W
  have hn : ∀ {W W' : C} (g : W ⟶ W'),
      g ▷ A.obj ≫ (a W').hom = (a W).hom ≫ A.obj ◁ F.map g := fun g => e.hom.naturality g
  have hproj : ∀ X Y : C, Projective X → Projective Y →
      (α_ X Y A.obj).inv ≫ (a (X ⊗ Y)).hom =
        X ◁ (a Y).hom ≫ (α_ X A.obj (F.obj Y)).inv ≫ (a X).hom ▷ F.obj Y ≫
          (α_ A.obj (F.obj X) (F.obj Y)).hom ≫ A.obj ◁ μ F X Y := fun X Y hX hY => by
    have h : (a (X ⊗ Y)).hom ≫ A.obj ◁ δ F X Y =
        (α_ X Y A.obj).hom ≫ X ◁ (a Y).hom ≫ (α_ X A.obj (F.obj Y)).inv ≫
          (a X).hom ▷ F.obj Y ≫ (α_ A.obj (F.obj X) (F.obj Y)).hom := by
      rw [δ_comp_doubleDual hδ]
      exact he X Y hX hY
    calc (α_ X Y A.obj).inv ≫ (a (X ⊗ Y)).hom
        = (α_ X Y A.obj).inv ≫ ((a (X ⊗ Y)).hom ≫ A.obj ◁ δ F X Y) ≫ A.obj ◁ μ F X Y := by
          rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ,
            MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = _ := by rw [h]; simp
  refine exists_conjugation_iso_of_twisted (ᘁA.obj : C) A.obj F a hn ?_
  exact twisted_mul_of_projective A.obj F a hn hproj

end TensorCat.Presentation
