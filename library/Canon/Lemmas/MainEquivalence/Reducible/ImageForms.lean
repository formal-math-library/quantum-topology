import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Images of forms under monoidal functors

A form on an object is a map to the unit.  Monoidal functors take forms to forms.

## Main definitions and results

* `MainEquivalence.imageForm`: the image of a form.
* `MainEquivalence.imageForm_comp`: images under composites.
* `MainEquivalence.imageForm_tensor`: images of products of forms.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {A B C D : Type*} [Category* A] [Category* B] [MonoidalCategory B] [Category* C]
  [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- **The image of a form** `β` on `F X` under `J`, as a form on `r X`, for `r ≅ F ⋙ J`. -/
def imageForm {r : A ⥤ C} {F : A ⥤ B} {J : B ⥤ C} [J.OplaxMonoidal] (e : r ≅ F ⋙ J) {X : A}
    (β : F.obj X ⟶ 𝟙_ B) : r.obj X ⟶ 𝟙_ C :=
  e.hom.app X ≫ J.map β ≫ η J

variable {r : A ⥤ C} {F : A ⥤ B} {J : B ⥤ C} [J.OplaxMonoidal] (e : r ≅ F ⋙ J)

/-- Images of forms are natural. -/
theorem map_comp_imageForm {X Y : A} (φ : X ⟶ Y) (β : F.obj Y ⟶ 𝟙_ B) :
    r.map φ ≫ imageForm e β = imageForm e (F.map φ ≫ β) := by
  rw [imageForm, imageForm, e.hom.naturality_assoc, J.map_comp, Category.assoc]
  rfl

/-- Images of forms under a composite of functors. -/
theorem imageForm_comp {s : A ⥤ D} {K : C ⥤ D} [K.OplaxMonoidal] (e' : s ≅ r ⋙ K) {X : A}
    (β : F.obj X ⟶ 𝟙_ B) : imageForm e' (imageForm e β) =
      imageForm (e' ≪≫ Functor.isoWhiskerRight e K ≪≫ Functor.associator F J K) β := by
  simp [imageForm]

/-- **Images of products of forms** are products of the images. -/
theorem imageForm_tensor {A : Type*} [Category* A] [MonoidalCategory A] {r : A ⥤ C} [r.Monoidal]
    {F : A ⥤ B} [F.Monoidal] {J : B ⥤ C} [J.Monoidal] (e : r ≅ F ⋙ J) [NatTrans.IsMonoidal e.hom]
    {X Y : A} (β : F.obj X ⟶ 𝟙_ B) (γ : F.obj Y ⟶ 𝟙_ B) :
    imageForm e (δ F X Y ≫ (β ⊗ₘ γ) ≫ (λ_ _).hom) =
      δ r X Y ≫ (imageForm e β ⊗ₘ imageForm e γ) ≫ (λ_ _).hom := by
  have h := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  have h' : μ J (𝟙_ B) (𝟙_ B) ≫ J.map (λ_ (𝟙_ B)).hom ≫ η J = (η J ⊗ₘ η J) ≫ (λ_ _).hom := by
    rw [Functor.Monoidal.map_leftUnitor, Category.assoc, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, tensorHom_def, Category.assoc, leftUnitor_naturality]
  rw [← cancel_epi (μ r X Y), Functor.Monoidal.μ_δ_assoc, imageForm, imageForm, imageForm,
    reassoc_of% h, Functor.LaxMonoidal.comp_μ]
  simp only [Category.assoc, J.map_comp]
  rw [← J.map_comp_assoc, Functor.Monoidal.μ_δ, J.map_id, Category.id_comp, ← μ_natural_assoc, h',
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc]

end MainEquivalence

end
