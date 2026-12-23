/-
A braided category as a crossed category over the trivial group, and its functors.
-/
import Canon.Lemmas.TensorCat.GCrossed.OfBraided
import Canon.Lemmas.TensorCat.GradedFamily
import Canon.Lemmas.TensorCat.GradedFamilyExamples
import Canon.TensorCat.Gauging.CrossedFunctor
import Canon.TensorCat.Gauging.TrivialComponent

/-!
# A braided category over the trivial group

* `TensorCat.BraidedGCrossed.overPUnit`: a braided category, all in degree `1`.
* `TensorCat.BraidedGCrossed.overPUnitEmb`: its identification with that component, which
  carries the braiding to the braiding (`overPUnitEmb_map_braiding`).
* `TensorCat.BraidedGCrossed.overPUnitHom`: a braided tensor functor as a functor of crossed
  categories.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace TensorCat.BraidedGCrossed

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]

/-- A braided category, all in degree `1`, over the trivial group. -/
abbrev overPUnit : BraidedGCrossed k PUnit.{1} C :=
  ofBraided k
    { component := GradedFamily.trivialFamily PUnit.{1} C
      tensor_mem := GradedFamily.trivialFamily_tensor_mem
      eq_zero_of_ne := GradedFamily.trivialFamily_eq_zero_of_ne
      unit_mem := GradedFamily.trivialFamily_unit_mem
      exists_decomposition := GradedFamily.trivialFamily_exists_decomposition
      biproduct_mem := GradedFamily.trivialFamily_biproduct_mem
      isClosedUnderIsomorphisms :=
        GradedFamily.isClosedUnderIsomorphisms _ GradedFamily.trivialFamily_biproduct_mem
      isClosedUnderKernels :=
        GradedFamily.isClosedUnderKernels _ GradedFamily.trivialFamily_biproduct_mem
          GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
      isClosedUnderCokernels :=
        GradedFamily.isClosedUnderCokernels _ GradedFamily.trivialFamily_biproduct_mem
          GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
      monoidalPreadditive := inferInstance }
    (fun _ _ _ h => h)

/-- The identification of the category with the component of degree `1`. -/
def overPUnitEmb : C ⥤ ((overPUnit k C).grading.component 1).FullSubcategory :=
  ((overPUnit k C).grading.component 1).lift (𝟭 C) fun _ => Or.inl rfl

instance overPUnitEmbMonoidal : (overPUnitEmb k C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ((overPUnit k C).grading.component 1).isoMk (Iso.refl _)
      μIso := fun _ _ => ((overPUnit k C).grading.component 1).isoMk (Iso.refl _)
      μIso_hom_natural_left := fun f X => ObjectProperty.hom_ext _
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X f => ObjectProperty.hom_ext _
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => ObjectProperty.hom_ext _ (by
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
        simp)
      left_unitality := fun X => ObjectProperty.hom_ext _ (by
        change (λ_ X).hom = 𝟙 _ ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        simp)
      right_unitality := fun X => ObjectProperty.hom_ext _ (by
        change (ρ_ X).hom = X ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp) }

/-- The identification is an equivalence. -/
theorem overPUnitEmb_isEquivalence : (overPUnitEmb k C).IsEquivalence :=
  { faithful := ⟨fun h => congrArg (fun f => f.hom) h⟩
    full := ⟨fun f => ⟨f.hom, rfl⟩⟩
    essSurj := ⟨fun Y => ⟨Y.obj, ⟨Iso.refl _⟩⟩⟩ }

/-- The identification is a tensor functor. -/
theorem overPUnitEmb_isTensorFunctor : IsTensorFunctor k (overPUnitEmb k C) := by
  have := overPUnitEmb_isEquivalence k C
  exact ⟨{ map_add := rfl }, { map_smul := fun _ _ => rfl }, inferInstance, inferInstance,
    inferInstance⟩

/-- It carries the braiding of the category to the braiding of the component. -/
theorem overPUnitEmb_map_braiding (X Y : C) :
    letI := (overPUnit k C).trivialComponentBraided
    μ (overPUnitEmb k C) X Y ≫ (overPUnitEmb k C).map (β_ X Y).hom =
      (β_ ((overPUnitEmb k C).obj X) ((overPUnitEmb k C).obj Y)).hom ≫
        μ (overPUnitEmb k C) Y X := by
  refine ObjectProperty.hom_ext _ ?_
  have hu : (overPUnit k C).action.unitIso.hom.app Y = 𝟙 Y := by
    refine ((overPUnit k C).action.F 1).map_injective ?_
    rw [GroupAction.map_unitIso_hom_app, NatTrans.comp_app, GroupAction.congrIso_hom_app]
    simp
    rfl
  change 𝟙 _ ≫ (β_ X Y).hom =
    ((β_ X Y).hom ≫ (overPUnit k C).action.unitIso.hom.app Y ▷ X) ≫ 𝟙 _
  rw [hu]
  have e : ∀ {W : C} (f : X ⊗ Y ⟶ W), 𝟙 _ ≫ f = f := fun f => Category.id_comp f
  refine (e _).trans ?_
  refine (((Category.comp_id _).trans ?_)).symm
  exact (congrArg ((β_ X Y).hom ≫ ·) (id_whiskerRight Y X)).trans (Category.comp_id _)

variable {k C} (F : C ⥤ C) [F.Braided]

/-- A braided tensor functor as a functor of crossed categories over the trivial group. -/
def overPUnitHom (hF : IsTensorFunctor k F) : Hom (overPUnit k C) (overPUnit k C) where
  functor := F
  isTensorFunctor := hF
  map_component _ _ _ := Or.inl rfl
  η _ := NatIso.ofComponents (fun X => Iso.refl (F.obj X))
    (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
  η_monoidal _ :=
    { unit := by
        simp only [comp_ε]
        change (ε F ≫ F.map (𝟙 (𝟙_ C))) ≫ 𝟙 (F.obj (𝟙_ C)) = 𝟙 (𝟙_ C) ≫ ε F
        simp
      tensor := fun X Y => by
        simp only [comp_μ]
        change (μ F X Y ≫ F.map (𝟙 (X ⊗ Y))) ≫ 𝟙 (F.obj (X ⊗ Y)) =
          (𝟙 (F.obj X) ⊗ₘ 𝟙 (F.obj Y)) ≫ 𝟙 (F.obj X ⊗ F.obj Y) ≫ μ F X Y
        simp }
  η_γ _ _ X := by
    change 𝟙 (F.obj X) ≫ 𝟙 (F.obj X) ≫ 𝟙 (F.obj X) = F.map (𝟙 X) ≫ 𝟙 (F.obj X)
    simp
  map_braiding _ X _ Y := by
    change F.map (β_ X Y).hom ≫ δ F Y X ≫ 𝟙 (F.obj Y) ▷ F.obj X =
      δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom
    rw [id_whiskerRight, Category.comp_id, Functor.map_braiding]
    simp

end TensorCat.BraidedGCrossed

end
