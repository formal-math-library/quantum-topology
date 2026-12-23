import Canon.Bridge.Proofs.DerivedGeometry.IndProper.CrystalExt
import Canon.Bridge.Proofs.InfinityCat.DerivedStable.LocalizationShift
import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.DerivedGeometry.IndProper.UnderlyingDeRham
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.SatakeTheory.IndProper.Proofs.CrystalLocalisation

/-!
# Sheaves on the de Rham prestack of a smooth scheme as D-modules

The monoidal homotopy category of sheaves on a prestack that is equivalent to the de Rham prestack
of a smooth separated scheme of finite type is the derived category of D-modules, with its shifts.

## Main results

* `SatakeTheory.CoarseFunctor.exists_derivedColours`
-/

universe w u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.Operators
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsStatement (schemeDeRham)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasShiftColours commShiftPullback

/-- **Sheaves on the de Rham prestack of a smooth scheme** are the derived category of D-modules,
with its shifts. -/
theorem exists_derivedColours (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [HasDerivedCategory.{w} (DModule X)] {T : Prestack k}
    {f : T ⟶ schemeDeRham X} (hf : IsPointwiseEquivalence f) :
    ∃ E : DerivedCategory (DModule X) ⥤ ColoursQCoh hm T, E.IsEquivalence ∧
      ∀ (K : DerivedCategory (DModule X)) (n : ℤ), Nonempty (E.obj (K⟦n⟧) ≅ (E.obj K)⟦n⟧) := by
  obtain ⟨F, η, hη⟩ := exists_schemeStacks (k := k) (smoothSeparatedFiniteType k).ι
  obtain ⟨Φ, Λ, hΛ, hloc⟩ := exists_crystalComparison_localization η hη
  obtain ⟨Y, rfl⟩ : ∃ Y : (smoothSeparatedFiniteType k).FullSubcategory, Y.obj = X :=
    ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  obtain ⟨L, hL⟩ := hloc Y
  obtain ⟨ψ, hψ⟩ := exists_isPointwiseEquivalence_functorDeRham_deRham (η.app Y)
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hη Y))
  have : AlgebraicGeometry.IsNoetherian Y.obj.left := ClassicalLanglands.isNoetherian_left_of_smooth
  have hS := isStableCategory_underlyingSSet_qcohMonoidal hm (deRham (F.obj Y))
  let L' : nerve (CochainComplex (DModule Y.obj) ℤ) ⟶
    underlyingSSet (qcohMonoidal hm (deRham (F.obj Y))) := L
  have hloc : IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso (DModule Y.obj) (ComplexShape.up ℤ))) L' :=
    isLocalizationAt_quasiIso_dModule hL.1
  obtain ⟨E, ⟨e⟩, -⟩ := exists_derived_equivalence_of_isLocalizationAt hloc
  have h (K : DerivedCategory (DModule Y.obj)) (n : ℤ) :
      Nonempty (E.functor.obj (K⟦n⟧) ≅ (E.functor.obj K)⟦n⟧) := by
    let K₀ := DerivedCategory.Q.objPreimage K
    let i : DerivedCategory.Q.obj K₀ ≅ K := DerivedCategory.Q.objObjPreimageIso K
    let j : DerivedCategory.Q.obj (K₀⟦n⟧) ≅ (DerivedCategory.Q.obj K₀)⟦n⟧ :=
      (DerivedCategory.Q.commShiftIso n).app K₀
    obtain ⟨a⟩ := (isShift_iff (suspensionHoQCoh hm _) hS n _ _).1
      (isShift_app_of_derived_iso.{w, u} hS hloc j)
    exact ⟨E.functor.mapIso ((shiftFunctor _ n).mapIso i.symm ≪≫ j.symm) ≪≫ e.app _ ≪≫ a.symm ≪≫
      (shiftFunctor _ n).mapIso ((e.app K₀).symm ≪≫ E.functor.mapIso i)⟩
  let H := hoToColours hm (deRham (F.obj Y))
  have : H.IsEquivalence := isEquivalence_underlyingToColours _
  let : H.CommShift ℤ := (chosenColours hm _).commShift
  let P := pullbackColourMap hm (f ≫ ψ)
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily (k := k)
  have : P.IsEquivalence := isEquivalence_colourMap (C := qcohMonoidal hm (deRham (F.obj Y)))
    (D := qcohMonoidal hm T) (isSymMonFunctor_pullback hm (f ≫ ψ))
    (isEquivalence_underlying_pullback_of_fibrewise _ (hf.comp hψ))
  exact ⟨E.functor ⋙ H ⋙ P, inferInstance, fun K n => ⟨P.mapIso (H.mapIso (h K n).some ≪≫
    (H.commShiftIso n).app _) ≪≫ (P.commShiftIso n).app _⟩⟩

end SatakeTheory.CoarseFunctor
