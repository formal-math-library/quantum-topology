/-
A pivotal functor preserves dimensions.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PivotalFunctorDual
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Pivotal functors preserve dimensions

The image of the left trace of an endomorphism under a pivotal functor is the left trace of the
image, between the unit comparisons of the functor; so scalar dimensions are preserved.

## Main results

* `TensorCat.IsPivotalFunctor.leftTrace_map`.
* `TensorCat.IsPivotalFunctor.scalarDim_obj`.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  CategoryTheory.PivotalCategoryB

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D]
  {F : C ⥤ D} [F.Monoidal]

/-- A pivotal functor carries left traces to left traces. -/
theorem IsPivotalFunctor.leftTrace_map (hF : IsPivotalFunctor F) {X : C} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace (F.map f) =
      ε F ≫ F.map (PivotalCategoryB.leftTrace f) ≫ η F := by
  let p := Functor.Monoidal.mapExactPairing F X (Xᘁ : C)
  let p' := Functor.Monoidal.mapExactPairing F (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
  obtain ⟨hη, hε⟩ := rightDualIso_spec p (inferInstance : ExactPairing (F.obj X) ((F.obj X)ᘁ : D))
  obtain ⟨hη', hε'⟩ := rightDualIso_spec p'
    (inferInstance : ExactPairing (F.obj (Xᘁ : C)) ((F.obj (Xᘁ : C))ᘁ : D))
  let e := mapRightDualIso F X
  let e' := mapRightDualIso F (Xᘁ : C)
  have hd : (mapDoubleDualIso F X).inv = e.homᘁ ≫ e'.inv := rfl
  have hpiv : (pivotalIso (F.obj X)).inv =
      (mapDoubleDualIso F X).inv ≫ F.map (pivotalIso X).inv :=
    congrArg Iso.inv (Iso.ext (α := pivotalIso (F.obj X))
      (β := F.mapIso (pivotalIso X) ≪≫ mapDoubleDualIso F X) (isPivotalFunctor_iff.1 hF X).symm)
  have hη'' : η_ (F.obj (Xᘁ : C)) ((F.obj (Xᘁ : C))ᘁ : D) ≫ F.obj (Xᘁ : C) ◁ e'.inv =
      ε F ≫ F.map (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ≫ δ F (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
    rw [← hη', Category.assoc, ← whiskerLeft_comp]
    simp [e', mapRightDualIso]
    rfl
  have hexch : η_ ((F.obj X)ᘁ : D) (((F.obj X)ᘁ : D)ᘁ : D) ≫ ((F.obj X)ᘁ : D) ◁ e.homᘁ =
      η_ (F.obj (Xᘁ : C)) ((F.obj (Xᘁ : C))ᘁ : D) ≫ e.hom ▷ ((F.obj (Xᘁ : C))ᘁ : D) :=
    coevaluation_comp_rightAdjointMate e.hom
  change η_ ((F.obj X)ᘁ : D) (((F.obj X)ᘁ : D)ᘁ : D) ≫
      ((F.obj X)ᘁ : D) ◁ ((pivotalIso (F.obj X)).inv ≫ F.map f) ≫
        ε_ (F.obj X) ((F.obj X)ᘁ : D) = _
  rw [hpiv, hd]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% hexch]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
  rw [show e.hom ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ : D) =
      μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ η F from hε]
  rw [reassoc_of% hη'']
  simp only [Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.δ_μ_assoc]
  simp only [PivotalCategoryB.leftTrace, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

/-- A linear pivotal functor preserves scalar dimensions. -/
theorem IsPivotalFunctor.scalarDim_obj [F.Additive] [F.Linear k] (hF : IsPivotalFunctor F)
    (hC : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hD : 𝟙 (𝟙_ D) ≠ 0) (X : C) :
    PivotalCategoryB.scalarDim k (F.obj X) = PivotalCategoryB.scalarDim k X := by
  rw [PivotalCategoryB.scalarDim, PivotalCategoryB.dim, ← F.map_id, hF.leftTrace_map,
    ← TensorCat.endScalar_smul_id_eq hC (PivotalCategoryB.leftTrace (𝟙 X)), F.map_smul,
    F.map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η,
    TensorCat.endScalar_smul_id k hD]
  rfl

end TensorCat
