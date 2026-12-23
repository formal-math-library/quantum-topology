import Canon.Lemmas.StableHomotopy.PathSpectrum
import Canon.Lemmas.StableHomotopy.HomotopyGroupFunctor

/-!
# Deformation retracts of spectra are weak equivalences

If `f : X → Y` and `g : Y → X` are maps of spectra with `f ≫ g = 𝟙 X` and `g ≫ f` homotopic to
the identity of `Y`, then `f` and `g` are weak equivalences; so is every other section of `g`.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

variable {X Y : SequentialSpectrum.{u}}

/-- A map of spectra with a retraction whose other composite is homotopic to the identity is a
weak equivalence, and so is the retraction. -/
theorem weakEquivalences_of_retraction_of_homotopy {f : X ⟶ Y} {g : Y ⟶ X} (h₁ : f ≫ g = 𝟙 X)
    (h₂ : Homotopy (g ≫ f) (𝟙 Y)) : weakEquivalences f ∧ weakEquivalences g := by
  have e₁ : toHomotopyCategory.map f ≫ toHomotopyCategory.map g = 𝟙 _ := by
    rw [← Functor.map_comp, h₁, CategoryTheory.Functor.map_id]
  have e₂ : toHomotopyCategory.map g ≫ toHomotopyCategory.map f = 𝟙 _ := by
    rw [← Functor.map_comp, h₂.eq_in_ho, CategoryTheory.Functor.map_id]
  exact ⟨(weakEquivalences_iff_isIso f).2 ⟨_, e₁, e₂⟩, (weakEquivalences_iff_isIso g).2 ⟨_, e₂, e₁⟩⟩

/-- A section of a weak equivalence of spectra is a weak equivalence. -/
theorem weakEquivalences_of_section {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (hg : weakEquivalences g) : weakEquivalences f := by
  have : IsIso (toHomotopyCategory.map g) := (weakEquivalences_iff_isIso g).1 hg
  have e : toHomotopyCategory.map f ≫ toHomotopyCategory.map g = 𝟙 _ := by
    rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]
  have hf : toHomotopyCategory.map f = inv (toHomotopyCategory.map g) :=
    IsIso.eq_inv_of_inv_hom_id e
  exact (weakEquivalences_iff_isIso f).2 (hf ▸ inferInstance)

end SequentialSpectrum
