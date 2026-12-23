import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.FurtherTheory.InfinityCat.UnitGenerator
import Canon.Lemmas.FurtherTheorems.PerfectStacks.ModuleSheaves
import Canon.Models.FurtherTheory.DerivedInfinityCategory.LocalizationShift
import Canon.Models.FurtherTheory.SimplicialModules.AffinePushforward

/-!
# Perfect complexes on affine schemes are the compact complexes of modules

Let sheaves on a stack be modules over an ordinary algebra `R`, by evaluation at a point over `R`.
Then a sheaf is dualisable exactly when its complex of `R`-modules is compact in the derived
category.

## Main results

* `FurtherTheorems.PerfectStacks.HasModule.isDualisable_iff`
-/

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple
  DerivedGeometry.FurtherTheory SimplicialDifferential Triangulated.CompactThick
  FurtherTheory FurtherTheory.QCAffine FurtherTheory.SimplicialModules
  FurtherTheory.DerivedInfinityCategory
open scoped Cardinal

noncomputable section

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {R : CommAlgCat.{u} k}
  [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- An object of the fibre over an ordinary algebra is compact exactly when its complex of modules
is compact in the derived category. -/
theorem isCardinalCompact_iff_of_moduleHo
    {v : (fibre (simplicialModuleFamilyProj k) (fibreVertex ((constAlgebras k).obj R)) :
      SSet.{u + 1}) _⦋0⦌} {K : CochainComplex (ModuleCat.{u} R) ℤ}
    (e : hoObj v ≅ (moduleHo R).obj K) : SSet.IsCardinalCompact.{u} ℵ₀ v ↔
      factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R)) (DerivedCategory.Q.obj K) := by
  let A := (constAlgebras k).obj R
  have := quasicategory_fibreVertex A
  let D : SSet.QCat.{u + 1} :=
    ⟨(fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}), inferInstance⟩
  have hj := isLocalizationAt_nerveMap_fibreResolution_comp A (isLocalizationAt_tuplesUnit A)
  have hst := isStableCategory_totalQuasiIsos_localisation (D := D) hj
  have hco := isCocomplete_totalQuasiIsos_localisation (D := D) hj
  obtain ⟨hfin, hsmall, hdet⟩ := factorsFiniteSums_unit_and_detects (D := D) hj
  let _ := hoPreadditive hst
  refine ((isCompactlyGenerated_of_shifts hst hco hfin hdet).2 v).trans ?_
  obtain ⟨E, ⟨i⟩, hE⟩ := exists_derived_equivalence_of_isLocalizationAt
    (isLocalizationAt_moduleUnit R)
  have : E.symm.inverse.Additive := hE
  have : E.inverse.Additive := E.inverse_additive
  have : Limits.HasCoproducts.{u} (hoFunctor.obj D.obj) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} hco
  have j : E.functor.obj (DerivedCategory.Q.obj K) ≅ hoObj v :=
    i.app K ≪≫ eqToIso (congrArg (fun H => H.obj K) (nerveToHo_comp_moduleUnit R)) ≪≫ e.symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R))).prop_of_iso
      (E.inverse.mapIso j.symm ≪≫ (E.unitIso.app _).symm)
      (Triangulated.factorsFiniteSums_obj E.symm.toAdjunction h)
  · exact (factorsFiniteSums.{u} _).prop_of_iso j
      (Triangulated.factorsFiniteSums_obj E.toAdjunction h)

/-- **A sheaf is dualisable exactly when its complex of modules is compact.** -/
theorem HasModule.isDualisable_iff {Y : Prestack k}
    {y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌}
    {hy : (simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm ((constAlgebras k).obj R)}
    (hY : IsEquivalence (qcEvaluation Y y)) {M K} (h : HasModule y hy M K) :
    IsDualisable (qcProj Y) M ↔
      factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R)) (DerivedCategory.Q.obj K) := by
  obtain ⟨e⟩ := h
  exact ((compactlyGenerated_qc hY).2 M).symm.trans
    (((isEquivalence_evalFibre hY hy).isCardinalCompact_iff _ M).symm.trans
      (isCardinalCompact_iff_of_moduleHo e))

end FurtherTheorems.PerfectStacks

end
