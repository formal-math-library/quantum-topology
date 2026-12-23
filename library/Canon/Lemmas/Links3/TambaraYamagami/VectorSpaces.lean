import Canon.Lemmas.TambaraYamagami.GroupOfSimples
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.GradedFamilyExamples
import Canon.Lemmas.TensorCat.VecFusion

/-!
# The trivial gradings of the category of vector spaces

* `Published3.TambaraYamagami.exists_isGroupOfSimples_unit`: the category of finite-dimensional
  rational vector spaces is graded by every group with all objects in degree `1`, and its simple
  objects form the trivial group.
-/

namespace Published3.TambaraYamagami

open CategoryTheory MonoidalCategory TensorCat

/-- The category of finite-dimensional rational vector spaces has, for every group `G`, a grading
with all objects in degree `1`; the unit object is then its only simple object of degree `1`. -/
theorem exists_isGroupOfSimples_unit (G : Type) [Group G] :
    ∃ γ : Grading G (FGModuleCat.{0} ℚ), ∃ x : PUnit.{1} → (γ.component 1).FullSubcategory,
      IsGroupOfSimples x ∧ ∀ a, (x a).obj = 𝟙_ (FGModuleCat.{0} ℚ) := by
  have : IsFusion ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isFusion
  have h1 : Simple (𝟙_ (FGModuleCat.{0} ℚ)) := IsFusion.simple_unit ℚ _
  refine ⟨Grading.ofTensorAdditive (GradedFamily.trivialFamily G _)
    GradedFamily.trivialFamily_tensor_mem GradedFamily.trivialFamily_eq_zero_of_ne
    GradedFamily.trivialFamily_exists_decomposition GradedFamily.trivialFamily_biproduct_mem,
    _, Grading.isGroupOfSimples_of_labelling ℚ _ h1 (fun _ => 𝟙_ (FGModuleCat.{0} ℚ))
      (fun _ => ⟨Or.inl rfl, h1⟩) (fun X _ _ => ⟨PUnit.unit, fgModuleCat_simple_iso X, fun _ _ => rfl⟩)
      fun _ _ => ⟨(λ_ _).symm⟩, fun _ => rfl⟩

end Published3.TambaraYamagami
