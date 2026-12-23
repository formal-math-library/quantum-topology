/-
Derived adjunctions from functorial resolutions.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Canon.Lemmas.CategoryTheory.Functor.RightDeformation
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Derived adjunctions from functorial resolutions

An exact functor `L` between abelian categories with a right adjoint `R` induces a functor on
derived categories.  If complexes have functorial resolutions on which `R` respects
quasi-isomorphisms and which `R` does not tell from their own resolutions, the functor induced by
`R` of the resolution is the right adjoint on derived categories.

## Main definitions

* `FurtherTheory.PushforwardAdjunction.mapDerivedOfResolution`: the adjunction on derived categories.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits

noncomputable section

namespace FurtherTheory.PushforwardAdjunction

variable {D : Type u₁} [Category.{v₁} D] [Abelian D] {E : Type u₂} [Category.{v₂} E] [Abelian E]
  [HasDerivedCategory.{w₁} D] [HasDerivedCategory.{w₂} E] {L : D ⥤ E} {R : E ⥤ D} [L.Additive]
  [R.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] (adj : L ⊣ R)
  {ρ : CochainComplex E ℤ ⥤ CochainComplex E ℤ} (a : 𝟭 (CochainComplex E ℤ) ⟶ ρ)
  (ha : ∀ K, QuasiIso (a.app K))
  [CochainComplex.MapsQuasiIsos (ρ ⋙ R.mapHomologicalComplex (.up ℤ))]
  (hR : ∀ K, QuasiIso ((R.mapHomologicalComplex (.up ℤ)).map (a.app (ρ.obj K))))

variable (R) in
/-- The map from the right adjoint to the functor induced by it on resolutions. -/
def resolutionMap : R.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
    DerivedCategory.Q ⋙ CochainComplex.descend (ρ ⋙ R.mapHomologicalComplex (.up ℤ)) :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso E (.up ℤ))
      (ρ ⋙ R.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (CochainComplex.descend (ρ ⋙ R.mapHomologicalComplex (.up ℤ))) :=
    ⟨CochainComplex.descendFactors _⟩
  Functor.resolutionUnit (HomologicalComplex.quasiIso E (.up ℤ)) a _

include hR in
theorem isIso_resolutionMap_app (K : CochainComplex E ℤ) :
    IsIso ((resolutionMap R a).app (ρ.obj K)) :=
  letI : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso E (.up ℤ))
      (ρ ⋙ R.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (CochainComplex.descend (ρ ⋙ R.mapHomologicalComplex (.up ℤ))) :=
    ⟨CochainComplex.descendFactors _⟩
  Functor.isIso_resolutionUnit_app (L := DerivedCategory.Q)
    (F := R.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (HomologicalComplex.quasiIso E (.up ℤ)) a _ (fun K ↦
      have := hR K
      inferInstanceAs (IsIso (DerivedCategory.Q.map
        ((R.mapHomologicalComplex (.up ℤ)).map (a.app (ρ.obj K)))))) K

/-- **The derived adjunction** of an exact functor and the functor induced by its right adjoint on
resolutions. -/
def mapDerivedOfResolution :
    L.mapDerivedCategory ⊣ CochainComplex.descend (ρ ⋙ R.mapHomologicalComplex (.up ℤ)) :=
  let W := HomologicalComplex.quasiIso D (.up ℤ)
  let W' := HomologicalComplex.quasiIso E (.up ℤ)
  let α := L.mapDerivedCategoryFactors
  have : L.mapDerivedCategory.IsLeftDerivedFunctor α.hom W :=
    Functor.isLeftDerivedFunctor_of_inverts W _ α
  have : (CochainComplex.descend (ρ ⋙ R.mapHomologicalComplex (.up ℤ))).IsRightDerivedFunctor
      (resolutionMap R a) W' :=
    Functor.isRightDerivedFunctor_of_resolution a _ ha (isIso_resolutionMap_app a hR)
  have : (L.mapDerivedCategory ⋙ CochainComplex.descend
      (ρ ⋙ R.mapHomologicalComplex (.up ℤ))).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom _) W :=
    Functor.isLeftDerivedFunctor_of_inverts W _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α _)
  have := Functor.isRightDerivedFunctor_whiskerRight_of_resolution (W := W') a
    (resolutionMap R a) L.mapDerivedCategory ha (isIso_resolutionMap_app a hR)
  adj.mapComplexes.derived W W' α.hom (resolutionMap R a)

end FurtherTheory.PushforwardAdjunction

end
