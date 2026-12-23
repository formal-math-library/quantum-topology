import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualitySheaf
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Maps out of an extension by zero

Let `M_Z` be the extension by zero of a sheaf of modules `M` from a locally closed subset `Z`. If
`Q` is the part of a complex `B` supported in `Z`, the maps `M_Z ⟶ B` of the derived category are
the maps `M ⟶ Q`, naturally in both. This is the adjunction `i_! ⊣ i^!` followed by `i^* ⊣ i_*`, for
the inclusion `i` of `Z`, without a sheaf of rings on `Z`.
-/

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace DerivedCategory SheafOfModules
  ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakePackage.SatakeTheory

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

section

variable (U : Opens X) [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing U R))]

/-- The sections supported in an open of a complex vanishing on it are zero. -/
theorem isZero_derivedSupported {A : DerivedCategory (SheafOfModules.{u} R)}
    (hA : supportOutside U R A) :
    IsZero ((sectionsSupportedInFunctor U).mapDerivedCategory.obj A) := by
  let B := (sectionsSupportedInFunctor U).mapDerivedCategory.obj A
  suffices IsIso (0 : B ⟶ B) from
    (IsZero.iff_id_eq_zero B).2 ((cancel_epi (0 : B ⟶ B)).1 (by simp))
  rw [DerivedCategory.isIso_iff]
  intro n
  have hn : IsZero ((homologyFunctor _ n).obj
      ((sectionsSupportedInFunctor U).mapDerivedCategory.obj A)) :=
    (isZero_sectionsSupportedIn_of_isZero_restrictModules le_rfl
      (((homologyFunctor _ n).map_isZero hA).of_iso
        (((restrictModules U R).mapDerivedHomologyIso n).app A).symm)).of_iso
      (((sectionsSupportedInFunctor U).mapDerivedHomologyIso n).app A)
  exact ⟨0, hn.eq_of_src _ _, hn.eq_of_src _ _⟩

/-- A module supported in an open has no maps to the complexes vanishing on it. -/
theorem leftOrthogonal_supportOutside {N : SheafOfModules.{u} R}
    [IsIso (sectionsSupportedInι N U)] (n : ℤ) :
    (supportOutside U R).leftOrthogonal ((singleFunctor _ n).obj N) := by
  intro C f hC
  have := isIso_derivedSupportedι_single U N n
  obtain ⟨g, rfl⟩ := (bijective_comp_derivedSupportedι U C).2 f
  rw [(isZero_derivedSupported U hC).eq_of_tgt g 0]
  exact zero_comp

end

end SatakePackage.SatakeTheory
