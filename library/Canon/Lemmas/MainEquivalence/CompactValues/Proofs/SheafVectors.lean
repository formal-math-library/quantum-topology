import Canon.Lemmas.MainEquivalence.Deformations.Proofs.IdentifiedPullbacks
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageArrows
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Restriction of vectors of sheaves

A vector of a sheaf is a map from the structure sheaf.  The vectors of the inverse images of a sheaf
on `Z` along `g : Y ⟶ Z` restrict along maps `f : Y' ⟶ Y`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.restrictSheafVector`: the restriction.
* `SatakeTheory.MainEquivalence.restrictSheafVector_comp`: restriction along a composite.
* `SatakeTheory.MainEquivalence.restrictSheafVector_injective`: along an equivalence it loses nothing.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral MonoidalCategory
  Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y'' Y' Y Z : Prestack k} {f' : Y'' ⟶ Y'} {f : Y' ⟶ Y}
  {f'' : Y'' ⟶ Y} {g : Y ⟶ Z} {h : Y' ⟶ Z} {h' : Y'' ⟶ Z} {N : sheafColours Z}

/-- The restriction of a vector of a sheaf. -/
def restrictSheafVector (w : f ≫ g = h) (x : 𝟙_ _ ⟶ (colourPullback g).obj N) :
    𝟙_ (sheafColours Y') ⟶ (colourPullback h).obj N :=
  ε (colourPullback f) ≫ (colourPullback f).map x ≫ eqToHom (colourPullback_obj_of_comp w N).symm

/-- Restriction along a composite. -/
theorem restrictSheafVector_comp (hf : f' ≫ f = f'') (w : f ≫ g = h) (w' : f' ≫ h = h')
    (w'' : f'' ≫ g = h') (x : 𝟙_ _ ⟶ (colourPullback g).obj N) :
    restrictSheafVector w' (restrictSheafVector w x) = restrictSheafVector w'' x := by
  obtain ⟨j, _, hj⟩ := areIdentified_colourPullback hf
  obtain ⟨_, h₁⟩ := hj ((colourPullback g).obj N)
  have h₂ := NatTrans.IsMonoidal.unit (τ := j.hom)
  rw [Functor.LaxMonoidal.comp_ε] at h₂
  have h₃ := j.hom.naturality x
  rw [h₁] at h₃
  simp only [restrictSheafVector]
  rw [← h₂, Category.assoc, ← reassoc_of% h₃]
  simp [eqToHom_map]

/-- Restriction along an equivalence loses nothing. -/
theorem restrictSheafVector_injective (hf : IsPointwiseEquivalence f) (w : f ≫ g = h) :
    Function.Injective fun x : 𝟙_ _ ⟶ (colourPullback g).obj N => restrictSheafVector w x := by
  have := Tori.isEquivalence_colourPullback hf
  intro x x' hx
  simp only [restrictSheafVector] at hx
  rwa [cancel_epi, cancel_mono, (colourPullback f).map_injective.eq_iff] at hx

/-- Restriction along the identity. -/
theorem restrictSheafVector_id (w : 𝟙 Y ≫ g = g) (x : 𝟙_ _ ⟶ (colourPullback g).obj N) :
    restrictSheafVector w x = x :=
  restrictSheafVector_injective (isPointwiseEquivalence_of_isIso (𝟙 Y)) w
    (restrictSheafVector_comp (Category.id_comp _) w w w x)

end SatakeTheory.MainEquivalence
