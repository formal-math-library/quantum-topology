import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The transformation of a map to the image of the diagonal

Let `R₁` and `R₂` be the inverse images along the two projections of a square and let `T` be that
along the diagonal.  A map `g` to the direct image of the unit along the diagonal gives a
transformation from the tensor product of `R₂` with its source to `R₁`.

## Main results

* `CategoryTheory.exists_kernelTransformation`
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory

variable {𝒳 ℰ 𝒟 : Type*} [Category* 𝒳] [Category* ℰ] [Category* 𝒟]
  [MonoidalCategory ℰ] [MonoidalCategory 𝒟] [BraidedCategory 𝒟]

/-- **The transformation of a map to the image of the diagonal.** -/
theorem exists_kernelTransformation {S : 𝒳 ⥤ ℰ} {R₁ R₂ : ℰ ⥤ 𝒟} (e : S ⋙ R₁ ≅ S ⋙ R₂)
    {T : 𝒟 ⥤ ℰ} [T.LaxMonoidal] (i₁ : R₁ ⋙ T ≅ 𝟭 ℰ) (i₂ : R₂ ⋙ T ≅ 𝟭 ℰ)
    (hi : ∀ U, T.map (e.hom.app U) ≫ i₂.hom.app (S.obj U) = i₁.hom.app (S.obj U)) {D : 𝒟}
    {d : 𝟙_ ℰ ⟶ T.obj D} (hd : ∀ K, T.IsUniversalArrowTo (d ▷ T.obj K ≫ μ T D K)) {κ : D ⟶ 𝟙_ 𝒟}
    (hκ : d ≫ T.map κ = ε T) {N : 𝒟} (g : N ⟶ D) : ∃ χ : R₂ ⋙ tensorRight N ⟶ R₁,
      ∀ U, χ.app (S.obj U) =
        e.inv.app U ▷ N ≫ R₁.obj (S.obj U) ◁ (g ≫ κ) ≫ (ρ_ (R₁.obj (S.obj U))).hom := by
  choose ψ hψ using fun F : ℰ => (hd (R₂.obj F) (R₁.obj F)).2
    ((λ_ (T.obj (R₂.obj F))).hom ≫ i₂.hom.app F ≫ i₁.inv.app F)
  have hψ' (F : ℰ) : d ▷ T.obj (R₂.obj F) ≫ μ T D (R₂.obj F) ≫ T.map (ψ F) =
      (λ_ (T.obj (R₂.obj F))).hom ≫ i₂.hom.app F ≫ i₁.inv.app F :=
    (Category.assoc _ _ _).symm.trans (hψ F)
  have hn {F F' : ℰ} (f : F ⟶ F') : D ◁ R₂.map f ≫ ψ F' = ψ F ≫ R₁.map f := by
    refine (hd (R₂.obj F) (R₁.obj F')).1 ?_
    have h1 := i₂.hom.naturality f
    have h2 := i₁.inv.naturality f
    dsimp at h1 h2
    simp only [Category.assoc, T.map_comp, reassoc_of% (hψ' F), ← h2]
    rw [← μ_natural_right_assoc, ← whisker_exchange_assoc, hψ' F', leftUnitor_naturality_assoc,
      reassoc_of% h1]
  refine ⟨{ app := fun F => (β_ (R₂.obj F) N).hom ≫ g ▷ R₂.obj F ≫ ψ F
            naturality := fun F F' f => ?_ }, fun U => ?_⟩
  · dsimp
    rw [BraidedCategory.braiding_naturality_left_assoc, whisker_exchange_assoc, hn]
    simp
  · have hU : ψ (S.obj U) = κ ▷ R₂.obj (S.obj U) ≫ (λ_ _).hom ≫ e.inv.app U := by
      refine (hd (R₂.obj (S.obj U)) (R₁.obj (S.obj U))).1 ?_
      have h1 : i₂.hom.app (S.obj U) ≫ i₁.inv.app (S.obj U) = T.map (e.inv.app U) := by
        rw [← cancel_epi (T.map (e.hom.app U)), reassoc_of% (hi U), ← T.map_comp]
        simp
      simp only [Category.assoc, T.map_comp, hψ', h1]
      rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, hκ, left_unitality]
      simp
    dsimp
    rw [hU, ← comp_whiskerRight_assoc, ← BraidedCategory.braiding_naturality_right_assoc,
      braiding_leftUnitor_assoc, ← rightUnitor_naturality, whisker_exchange_assoc]

end CategoryTheory

end
