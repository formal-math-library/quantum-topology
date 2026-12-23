import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.Sections
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.ModularExtension.Relative.MonoidalIso

/-!
# The restrictions of a functor of two variables

A monoidal functor `Φ` with `Φ (T (X, Y)) = K X ⊗ L Y`, as a monoidal functor of the pair `(X, Y)`,
restricts to `K` and to `L`:

* `TensorCat.monoidallyIso_fstFunctor_comp`: `Φ (T (X, 𝟙))` is `K X`.
* `TensorCat.monoidallyIso_sndFunctor_comp`: `Φ (T (𝟙, Y))` is `L Y`.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor (MonoidallyIso)

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {P : Type u₃} [Category.{v₃} P] [MonoidalCategory P]
  {Z : Type u₄} [Category.{v₄} Z] [MonoidalCategory Z] [BraidedCategory Z]
  {T : C × D ⥤ P} [T.Monoidal] {Φ : P ⥤ Z} [Φ.Monoidal] {K : C ⥤ Z} [K.Monoidal] {L : D ⥤ Z}
  [L.Monoidal]

/-- The restriction to the first factor. -/
theorem monoidallyIso_fstFunctor_comp (h : MonoidallyIso (T ⋙ Φ) (K.prod L ⋙ tensor Z)) :
    MonoidallyIso (fstFunctor T ⋙ Φ) K := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨⟨t, ht⟩, -⟩ := ComparisonTheorems.MonoidalBimodule.exists_section_isos i hi
  refine MonoidallyIso.trans ?_ ⟨t, ht⟩
  refine MonoidallyIso.trans (G := Prod.sectL C (𝟙_ D) ⋙ T ⋙ Φ) ?_ (.refl _)
  have h₁ : MonoidallyIso (fstFunctor T) (Prod.sectL C (𝟙_ D) ⋙ T) := by
    refine ⟨Iso.refl _, ⟨?_, fun X Y => ?_⟩⟩
    · refine (Category.comp_id _).trans ((ε_fstFunctor T).trans ?_)
      exact ((congrArg (ε T ≫ ·) (T.map_id _)).trans (Category.comp_id _)).symm
    · refine (Category.comp_id _).trans ((μ_fstFunctor T X Y).trans ?_)
      exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)
  exact (h₁.comp_right Φ).trans (MonoidallyIso.assoc _ _ _)

/-- The restriction to the second factor. -/
theorem monoidallyIso_sndFunctor_comp (h : MonoidallyIso (T ⋙ Φ) (K.prod L ⋙ tensor Z)) :
    MonoidallyIso (sndFunctor T ⋙ Φ) L := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨-, ⟨t, ht⟩⟩ := ComparisonTheorems.MonoidalBimodule.exists_section_isos i hi
  refine MonoidallyIso.trans ?_ ⟨t, ht⟩
  have h₁ : MonoidallyIso (sndFunctor T) (Prod.sectR (𝟙_ C) D ⋙ T) := by
    refine ⟨Iso.refl _, ⟨?_, fun X Y => ?_⟩⟩
    · refine (Category.comp_id _).trans ((ε_sndFunctor T).trans ?_)
      exact ((congrArg (ε T ≫ ·) (T.map_id _)).trans (Category.comp_id _)).symm
    · refine (Category.comp_id _).trans ((μ_sndFunctor T X Y).trans ?_)
      exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)
  exact (h₁.comp_right Φ).trans (MonoidallyIso.assoc _ _ _)

end TensorCat
