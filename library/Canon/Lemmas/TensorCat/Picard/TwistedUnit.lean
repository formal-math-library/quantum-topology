/-
The unit laws of a tensorator coherent up to a 3-cochain.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedFunctor
import Canon.Lemmas.TensorCat.Picard.TwistedTranslations

/-!
# Unit laws of twisted tensorators

A functor with a tensorator coherent up to `ω` and a unit compatible with the tensorator at the
unit object respects the unitors up to the scalars by which twisting the associator by `ω`
changes them.

* `TensorCat.BraidedGCrossed.Tensorator.left_unitality_twisted`,
  `TensorCat.BraidedGCrossed.Tensorator.right_unitality_twisted`: the unit laws.
-/

noncomputable section

universe w w' v v' u u'

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace BraidedGCrossed.Tensorator

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {ω : G → G → G → kˣ} {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
  (t : Tensorator ω S S') (u : 𝟙_ D ≅ t.functor.obj (𝟙_ C))
  (hu : (u.hom ⊗ₘ u.hom) ≫ (t.tensorIso (𝟙_ C) (𝟙_ C)).hom =
    (λ_ (𝟙_ D)).hom ≫ u.hom ≫ t.functor.map (λ_ (𝟙_ C)).inv)

include hu in
/-- The left unit law, up to the scalar of the twist. -/
theorem left_unitality_twisted {g : G} {X : C} (hX : S.grading.component g X) :
    u.hom ▷ t.functor.obj X ≫ (t.tensorIso (𝟙_ C) X).hom ≫ t.functor.map (λ_ X).hom =
      (ω 1 1 g : k) • (λ_ (t.functor.obj X)).hom := by
  rw [← whiskerLeft_iff, ← cancel_mono (u.hom ▷ t.functor.obj X ≫ (t.tensorIso (𝟙_ C) X).hom)]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    t.tensorIso_naturality_right]
  have H : t.functor.obj (𝟙_ C) ◁ (t.tensorIso (𝟙_ C) X).hom ≫
      (t.tensorIso (𝟙_ C) (𝟙_ C ⊗ X)).hom = (α_ _ _ _).inv ≫
        (t.tensorIso (𝟙_ C) (𝟙_ C)).hom ▷ t.functor.obj X ≫
          (t.tensorIso (𝟙_ C ⊗ 𝟙_ C) X).hom ≫
            t.functor.map ((ω 1 1 g : k) • (α_ (𝟙_ C) (𝟙_ C) X).hom) := by
    rw [t.tensorIso_assoc S.grading.unit_mem S.grading.unit_mem hX, Iso.inv_hom_id_assoc]
  rw [reassoc_of% H, Functor.map_smul, associator_inv_naturality_middle_assoc,
    associator_inv_naturality_left_assoc]
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, ← tensorHom_def_assoc,
    hu]
  simp only [comp_whiskerRight, Category.assoc]
  rw [t.tensorIso_naturality_left_assoc, ← Functor.map_comp, ← Functor.map_comp]
  have : (λ_ (𝟙_ C)).inv ▷ X ≫ (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ 𝟙_ C ◁ (λ_ X).hom = 𝟙 _ := by
    monoidal
  rw [this, CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc]
  congr 2
  monoidal

include hu in
/-- The right unit law, up to the scalar of the twist. -/
theorem right_unitality_twisted {g : G} {X : C} (hX : S.grading.component g X) :
    (ω g 1 1 : k) • (t.functor.obj X ◁ u.hom ≫ (t.tensorIso X (𝟙_ C)).hom ≫
      t.functor.map (ρ_ X).hom) = (ρ_ (t.functor.obj X)).hom := by
  rw [← whiskerRight_iff, ← cancel_mono (t.functor.obj X ◁ u.hom ≫ (t.tensorIso X (𝟙_ C)).hom)]
  simp only [comp_whiskerRight, Category.assoc, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, t.tensorIso_naturality_left]
  have : (ρ_ X).hom ▷ 𝟙_ C = (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (λ_ (𝟙_ C)).hom := by monoidal
  have H := coherence_smul (t := t) hX S.grading.unit_mem S.grading.unit_mem
  have H' : ∀ {Z : D} (h : t.functor.obj (X ⊗ 𝟙_ C ⊗ 𝟙_ C) ⟶ Z),
      (ω g 1 1 : k) • ((t.tensorIso X (𝟙_ C)).hom ▷ t.functor.obj (𝟙_ C)) ≫
          (t.tensorIso (X ⊗ 𝟙_ C) (𝟙_ C)).hom ≫
            t.functor.map (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ h = _ := fun h => by
    have e := congrArg (· ≫ h) H
    simp only [Linear.smul_comp, Category.assoc] at e ⊢
    exact e
  simp only [this, Functor.map_comp]
  rw [← Linear.comp_smul, ← Linear.comp_smul, H', associator_naturality_right_assoc,
      associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, ← tensorHom_def_assoc, hu]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [t.tensorIso_naturality_right_assoc, ← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id,
    Category.comp_id, ← Category.assoc]
  congr 1
  monoidal

end BraidedGCrossed.Tensorator

end TensorCat

end
