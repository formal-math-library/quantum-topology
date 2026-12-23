/-
The value of a monoidal functor on a concatenation of words.
-/
import Canon.Skein.Spider.TensorWord
import Canon.Lemmas.WebCategory.StrandRealization

/-!
# Values on concatenated words

A monoidal functor on planar webs takes the juxtaposition of two words to the tensor product of
the two values, compatibly with the identifications along words.
-/

open CategoryTheory MonoidalCategory

namespace Skein.PlanarWebCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v w

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K}
  {C : Type v} [Category.{w} C] [MonoidalCategory C] (F : PlanarWebCategory S rel ⥤ C)
  [F.Monoidal] {f : S.Colour → C} (e : ∀ c, F.obj (ofColour rel c) ≅ f c)

/-- The identification along a concatenation is that of the two words side by side. -/
theorem wordIso_append (t : List S.Colour) : ∀ s : List S.Colour,
    μ F (⟨s⟩ : PlanarWebCategory S rel) ⟨t⟩ ≫ (wordIso F e (s ++ t)).hom =
      ((wordIso F e s).hom ⊗ₘ (wordIso F e t).hom) ≫ (tensorWordAppend f s t).hom
  | [] => by
    have hF : μ F (⟨[]⟩ : PlanarWebCategory S rel) ⟨t⟩ =
        Functor.OplaxMonoidal.η F ▷ F.obj ⟨t⟩ ≫ (λ_ (F.obj ⟨t⟩)).hom := by
      rw [Functor.LaxMonoidal.left_unitality F ⟨t⟩, Functor.Monoidal.whiskerRight_η_ε_assoc]
      exact ((congrArg (μ F (𝟙_ _) ⟨t⟩ ≫ ·) (F.map_id _)).trans (Category.comp_id _)).symm
    rw [hF, tensorHom_def, Category.assoc, Category.assoc]
    change _ ≫ _ ≫ (wordIso F e t).hom = _ ▷ _ ≫ _ ◁ _ ≫ _
    erw [leftUnitor_naturality]
    rfl
  | c :: s => by
    have key : μ F (ofColour rel c) ⟨s⟩ ▷ F.obj ⟨t⟩ ≫ μ F (ofColour rel c ⊗ ⟨s⟩) ⟨t⟩ =
          (α_ _ _ _).hom ≫ F.obj (ofColour rel c) ◁ μ F ⟨s⟩ ⟨t⟩ ≫
            μ F (ofColour rel c) ⟨s ++ t⟩ := by
      refine Eq.trans ?_ (Functor.LaxMonoidal.associativity F (ofColour rel c) ⟨s⟩ ⟨t⟩)
      refine congrArg (_ ≫ ·) (((congrArg (μ F _ _ ≫ ·) ?_).trans (Category.comp_id _)).symm)
      exact F.map_id _
    have ih := wordIso_append t s
    change μ F (ofColour rel c ⊗ ⟨s⟩) ⟨t⟩ ≫ δ F (ofColour rel c) ⟨s ++ t⟩ ≫
        ((e c).hom ⊗ₘ (wordIso F e (s ++ t)).hom) =
      ((δ F (ofColour rel c) ⟨s⟩ ≫ ((e c).hom ⊗ₘ (wordIso F e s).hom)) ⊗ₘ
        (wordIso F e t).hom) ≫ (α_ _ _ _).hom ≫ f c ◁ (tensorWordAppend f s t).hom
    refine (cancel_epi (μ F (ofColour rel c) ⟨s⟩ ▷ F.obj ⟨t⟩)).1 ?_
    erw [reassoc_of% key, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    simp only [tensorHom_def', comp_whiskerRight, Category.assoc]
    rw [← whiskerLeft_comp_assoc, ih]
    simp [tensorHom_def', whiskerLeft_comp]
    erw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ]
    simp
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange]

end Skein.PlanarWebCategory
