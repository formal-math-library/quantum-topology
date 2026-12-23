import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.SingleClasses

/-!
# Equivalent families of single modules

Families of single modules that are equivalent over the algebras and positions are equivalent.  On a
nerve a family is known in the homotopy category, also along a functor.

## Main results

* `SatakeTheory.areNaturallyEquivalent_singleModules`
* `SatakeTheory.comp_nerveToHo_map`
-/

noncomputable section

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory InfinityCat DerivedGeometry
  LanglandsTheory
open SSet.Truncated (mapHomotopyCategory)

namespace SatakeTheory

/-- The functor to the homotopy category of the nerve is natural, before a map out of the nerve. -/
theorem comp_nerveToHo_map {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] (F : A ⥤ B)
    {Z : SSet.{u + 1}} (g : nerve B ⟶ Z) :
    F ⋙ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map g) =
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (nerveMap F ≫ g)) := by
  rw [mapHomotopyCategory_comp, ← Functor.assoc, ← Functor.assoc, nerveToHo_comp_nerveMap]

/-- Modules over one position that are equivalent over the base are equivalent. -/
theorem areNaturallyEquivalent_singleModules {k : Type u} [CommRing k] [Algebra ℚ k]
    {T : SSet.{u + 1}} {F G : T ⟶ (singleModules k : SSet.{u + 1})}
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k) (F ≫ (singleModules k).ι)
      (G ≫ (singleModules k).ι)) : AreNaturallyEquivalent F G := by
  have := quasicategory_moduleFamily k
  have : InnerFibration (moduleFamilyToNFin k) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) (moduleFamilyToNFin k)
  obtain ⟨t, h₀, h₁, hq, hi⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalent_fibre t h₀ h₁ ?_ hi
  have e := congrArg (· ≫ snd _ _) hq
  simp only [Category.assoc, moduleFamilyProj, lift_snd] at e
  rw [e, fibre_ι_comp, SSet.comp_const, SSet.comp_const]

end SatakeTheory

end
