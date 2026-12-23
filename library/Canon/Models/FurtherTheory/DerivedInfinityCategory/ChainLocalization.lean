import Canon.Models.FurtherTheory.DerivedInfinityCategory.Rectification
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement

/-!
# The derived infinity-category as a localisation of all chain complexes

For a Grothendieck abelian category the fibrant replacement followed by the map from the fibrant
complexes exhibits the derived infinity-category as the localisation of the nerve of all chain
complexes at the quasi-isomorphisms.

## Main results

* `InfinityCat.exists_isLocalizationAt_derivedInfinityCategory`
-/

universe w v u

open CategoryTheory Simplicial SSet

noncomputable section

namespace InfinityCat

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- The derived infinity-category is a localisation of the nerve of all chain complexes at the
quasi-isomorphisms. -/
theorem exists_isLocalizationAt_derivedInfinityCategory :
    ∃ q : nerve (ChainComplex A ℤ) ⟶ derivedInfinityCategory A,
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.down ℤ))) q := by
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  have hr : ∀ ⦃X Y : ChainComplex A ℤ⦄ (f : X ⟶ Y), QuasiIso f →
      QuasiIso (R.map f).hom := fun X Y f _ ↦ by
    have := (hη X).2
    have := (hη Y).2
    have h : f ≫ η.app Y = η.app X ≫ (R.map f).hom := η.naturality f
    have : QuasiIso (η.app X ≫ (R.map f).hom) := h ▸ inferInstance
    exact quasiIso_of_comp_left (η.app X) _
  let β : 𝟭 (IsFibrantComplex A).FullSubcategory ⟶ (IsFibrantComplex A).ι ⋙ R :=
    { app := fun X ↦ ObjectProperty.homMk (η.app X.obj)
      naturality := fun X Y f ↦ by ext : 1; exact η.naturality f.hom }
  exact ⟨nerveMap R ≫ derivedOfFibrant A,
    isLocalizationAt_nerveMap_comp_of_deformation (isLocalizationAt_derivedOfFibrant A) R
      (IsFibrantComplex A).ι hr (fun _ _ _ h ↦ h) η (fun M ↦ (hη M).2) β
      (fun X ↦ (hη X.obj).2)⟩

end InfinityCat
