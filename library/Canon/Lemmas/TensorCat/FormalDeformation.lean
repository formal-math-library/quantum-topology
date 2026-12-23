import Canon.Lemmas.TensorCat.FormalExt
import Canon.TensorCat.Deformation

/-!
# Formal deformations as tensor categories

A formal deformation of a tensor category is the same as a tensor category of power series, with the
tensor product of the first one, whose constraints have those of the first one as constant terms.

* `TensorCat.FormalDeformation.exists_iff_monoidalCategory`
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat.FormalDeformation

open FormalExt

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {a : ∀ X Y Z : C, of ((X ⊗ Y) ⊗ Z) ≅ of (X ⊗ (Y ⊗ Z))} {l : ∀ X : C, of (𝟙_ C ⊗ X) ≅ of X}
  {r : ∀ X : C, of (X ⊗ 𝟙_ C) ≅ of X}

variable (a l r) in
/-- The tensor product of `C`, extended to power series coefficient by coefficient, with given
associator and unitors. -/
@[implicit_reducible]
def seriesStruct : MonoidalCategoryStruct (FormalExt C) where
  tensorObj X Y := of (X.as ⊗ Y.as)
  whiskerLeft X Y₁ Y₂ f := FormalExt.whiskerLeft X.as (Y := Y₁.as) (Z := Y₂.as) f
  whiskerRight {X₁ X₂} f Y := FormalExt.whiskerRight (X := X₁.as) (Y := X₂.as) f Y.as
  tensorUnit := of (𝟙_ C)
  associator X Y Z := a X.as Y.as Z.as
  leftUnitor X := l X.as
  rightUnitor X := r X.as

/-- **Formal deformations are tensor categories of power series.** An associator `a` and unitors `l`
and `r` on the power series of morphisms of `C` come from a formal deformation of `C` exactly when
the tensor product of `C`, extended to power series, is a monoidal category with these constraints,
and the constant terms of `a`, `l` and `r` are the constraints of `C`. -/
theorem exists_iff_monoidalCategory [MonoidalPreadditive C] :
    (∃ D : FormalDeformation C, D.assoc = a ∧ D.leftUnitor = l ∧ D.rightUnitor = r) ↔
      (∃ M : MonoidalCategory (FormalExt C), M.toMonoidalCategoryStruct = seriesStruct a l r) ∧
        (∀ X Y Z, (a X Y Z).hom 0 = (α_ X Y Z).hom) ∧ (∀ X, (l X).hom 0 = (λ_ X).hom) ∧
          ∀ X, (r X).hom 0 = (ρ_ X).hom := by
  constructor
  · rintro ⟨D, rfl, rfl, rfl⟩
    refine ⟨⟨
      { toMonoidalCategoryStruct := seriesStruct D.assoc D.leftUnitor D.rightUnitor
        tensorHom_def _ _ := rfl
        id_tensorHom_id X Y := by
          change whiskerRight (𝟙 (of X.as)) Y.as ≫ whiskerLeft X.as (𝟙 (of Y.as)) = 𝟙 _
          rw [FormalExt.whiskerRight_id, FormalExt.whiskerLeft_id, Category.id_comp]
        tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ :=
          tensor_comp (X₁ := X₁.as) (Y₁ := Y₁.as) (Z₁ := Z₁.as) (X₂ := X₂.as) (Y₂ := Y₂.as)
            (Z₂ := Z₂.as) f₁ f₂ g₁ g₂
        whiskerLeft_id X Y := FormalExt.whiskerLeft_id X.as Y.as
        id_whiskerRight X Y := FormalExt.whiskerRight_id X.as Y.as
        associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ :=
          assoc_naturality_series (fun X Y Z => (D.assoc X Y Z).hom) D.assoc_naturality
            (X₁ := X₁.as) (X₂ := X₂.as) (X₃ := X₃.as) (Y₁ := Y₁.as) (Y₂ := Y₂.as) (Y₃ := Y₃.as)
            f₁ f₂ f₃
        leftUnitor_naturality {X Y} f :=
          series_naturality _ _ (whiskerLeft (𝟙_ C) (Y := X.as) (Z := Y.as) f) f
            fun i => D.leftUnitor_naturality (f i)
        rightUnitor_naturality {X Y} f :=
          series_naturality _ _ (whiskerRight (X := X.as) (Y := Y.as) f (𝟙_ C)) f
            fun i => D.rightUnitor_naturality (f i)
        pentagon W X Y Z := D.pentagon W.as X.as Y.as Z.as
        triangle X Y := D.triangle X.as Y.as }, rfl⟩,
      D.assoc_zero, D.leftUnitor_zero, D.rightUnitor_zero⟩
  · rintro ⟨⟨⟨-, -, -, -, -, hassoc, hleft, hright, hpent, htri⟩, rfl⟩, ha, hl, hr⟩
    refine ⟨⟨a, ha, fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => ?_, l, hl, fun {X Y} f => ?_, r, hr,
      fun {X Y} f => ?_, hpent, htri⟩, rfl, rfl, rfl⟩
    · have h := hassoc (const f₁) (const f₂) (const f₃)
      have hc {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
          whiskerRight (const f) X₂ ≫ whiskerLeft Y₁ (const g) = const (f ⊗ₘ g) := by
        rw [whiskerRight_const, whiskerLeft_const, ← const_comp, ← tensorHom_def]
      change (whiskerRight (whiskerRight (const f₁) X₂ ≫ whiskerLeft Y₁ (const f₂)) X₃ ≫
        whiskerLeft (Y₁ ⊗ Y₂) (const f₃)) ≫ _ = _ ≫ (whiskerRight (const f₁) (X₂ ⊗ X₃) ≫
          whiskerLeft Y₁ (whiskerRight (const f₂) X₃ ≫ whiskerLeft Y₂ (const f₃))) at h
      rwa [hc, hc, hc, hc] at h
    · exact (congrArg (· ≫ (l Y).hom) (whiskerLeft_const (𝟙_ C) f)).symm.trans (hleft (const f))
    · exact (congrArg (· ≫ (r Y).hom) (whiskerRight_const f (𝟙_ C))).symm.trans (hright (const f))

end TensorCat.FormalDeformation
