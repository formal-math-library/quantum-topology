import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Descent of functors

Let each object have a fully faithful right adjoint value of a functor `R`.  Then a functor that
inverts the maps that `R` inverts factors through `R`.

## Main result

* `CategoryTheory.Functor.exists_iso_comp_of_bijective`
-/

namespace CategoryTheory.Functor

variable {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] {R : 𝒞 ⥤ ℰ}

/-- **Functors descend** along a functor with fully faithful right adjoints at all objects if they
invert the maps that it inverts. -/
theorem exists_iso_comp_of_bijective
    (hR : ∀ K, ∃ A, Nonempty (R.obj A ≅ K) ∧ ∀ B, Function.Bijective (R.map : (B ⟶ A) → _))
    {F : 𝒞 ⥤ 𝒟} (hF : ∀ {A B : 𝒞} (f : A ⟶ B), IsIso (R.map f) → IsIso (F.map f)) :
    ∃ S : ℰ ⥤ 𝒟, Nonempty (F ≅ R ⋙ S) := by
  choose A i h using hR
  let i (K : ℰ) := (i K).some
  let e (B : 𝒞) (K : ℰ) : (R.obj B ⟶ K) ≃ (B ⟶ A K) :=
    (i K).symm.homToEquiv.trans (Equiv.ofBijective _ (h K B)).symm
  have he (B : 𝒞) (K : ℰ) (f : R.obj B ⟶ K) : R.map (e B K f) = f ≫ (i K).inv :=
    (Equiv.ofBijective _ (h K B)).apply_symm_apply _
  have he' (B' B : 𝒞) (K : ℰ) (f : B' ⟶ B) (g : R.obj B ⟶ K) :
      e B' K (R.map f ≫ g) = f ≫ e B K g :=
    (h K B').1 (by rw [he, R.map_comp, he, Category.assoc])
  let adj := Adjunction.adjunctionOfEquivRight e he'
  have h₁ (B : 𝒞) : R.map (adj.unit.app B) = (i (R.obj B)).inv :=
    (congrArg R.map (Adjunction.adjunctionOfEquivRight_unit_app e he' B)).trans
      ((he B _ _).trans (Category.id_comp _))
  have (B : 𝒞) : IsIso ((whiskerRight adj.unit F).app B) := hF _ (h₁ B ▸ inferInstance)
  have := NatIso.isIso_of_isIso_app (whiskerRight adj.unit F)
  exact ⟨_, ⟨F.leftUnitor.symm ≪≫ asIso (whiskerRight adj.unit F) ≪≫ associator _ _ _⟩⟩

end CategoryTheory.Functor
