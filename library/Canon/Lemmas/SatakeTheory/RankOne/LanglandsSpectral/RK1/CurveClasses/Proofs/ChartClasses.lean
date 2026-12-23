import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.Proofs.ChartForms
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpectrum
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.Proofs.ChartPullback
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PointClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.GmCrystals
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.CoordinateEtale

/-!
# Classes of degree one on the de Rham prestack of a chart

For a smooth algebra with one coordinate the sheaves on the de Rham prestack of its spectrum
localise the complexes over the operators, the unit being the functions and the pullback of the
shifted unit of the point the functions shifted.  So classes of degree one over the point have
forms, and pullback along maps of algebras pulls forms back.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Mustaţă, D-modules and singularities, Example 3.65, Definition 6.4 and Example 6.16.

## Main results

* `LanglandsSpectral.CurveClasses.exists_chartLocalisation`: the localisation and isomorphisms;
* `exists_isClassForm_pointClassPullback`: pullback of forms.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet MonoidalCategory
open InfinityCat InfinityFoundations AlgebraicGeometry
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.SmoothCrystals
open LanglandsStatement (schemeDeRham)
open SatakeTheory.RankOne.LanglandsSpectral.RK1

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

open SatakeTheory.RankOne _root_.LanglandsSpectral.CurveClasses

attribute [local instance] SmoothCrystals.functionsModule DivisionRing.toRatAlgebra
    quasicategory_hoSheaves
  preadditive_hoSheaves hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves
  pretriangulated_hoSheaves

variable (k R : Type u) [Field k] [CommRing R] [Algebra k R]

/-- The spectrum of the algebra of a chart. -/
abbrev chartSpec : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))

variable {k R} [CharZero k] [Algebra.Smooth k R] (c : CoordinateSystem k R (Fin 1))

include c in
/-- **The localisation of a chart**, with the unit and the shifted unit as functions. -/
theorem exists_chartLocalisation :
    ∃ (cA : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
        Prestack.QCoh (schemeDeRham (chartSpec k R)))
      (_ : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
        (ModuleCat.{u} (differentialOperators k R)) (ComplexShape.up ℤ))) cA)
      (_ : AreNaturallyEquivalent (cA ≫ restrictSchemeDeRham (𝟙 (chartSpec k R)))
        (PointModels.crystalSections (PointModels.isResolved_standard k R) ≫
          restrictFiniteType k R))
      (H : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
        hoFunctor.obj (Prestack.QCoh (schemeDeRham (chartSpec k R)) : SSet.{u + 1}))
      (_ : nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cA) = H),
      Nonempty (unitSheaf (schemeDeRham (chartSpec k R)) ≅ H.obj (functionsAt k R 0)) ∧
      Nonempty ((hoPullback (Prestack.toPoint (schemeDeRham (chartSpec k R)))).obj
          ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧) ≅ H.obj (functionsAt k R (-1))) := by
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
  have := isSeparated_algSpec (CommAlgCat.of k R)
  obtain ⟨σ, _, _, _, _⟩ := c.exists_formallyEtale
  obtain ⟨cA, hcA, hA⟩ := exists_crystals_localisation_schemeDeRham σ (𝟙 (chartSpec k R))
    (isEquivalence_toAnimated k)
  obtain ⟨i₀⟩ := nonempty_iso_structureSheaf_crystals (𝟙 (chartSpec k R)) hA
  refine ⟨cA, hcA, hA, _, rfl, ⟨i₀⟩, ?_⟩
  let U := schemeDeRham (chartSpec k R)
  have hU := Prestack.isStableCategory_qcoh U
  obtain ⟨t⟩ := nonempty_iso_hoPullback_shift (Prestack.toPoint U) 1
  let O₀ : hoFunctor.obj (Prestack.QCoh U : SSet.{u + 1}) :=
    SSet.hoObj (cA.app (op ⦋0⦌) (ComposableArrows.mk₀ (functionsComplex k R)))
  let O₁ : hoFunctor.obj (Prestack.QCoh U : SSet.{u + 1}) := O₀⟦(1 : ℤ)⟧
  obtain ⟨y, hy⟩ := Truncated.HomotopyCategory.mk_surjective O₁
  have hs : IsShift (Prestack.QCoh U : SSet.{u + 1}) 1
      (cA.app (op ⦋0⦌) (ComposableArrows.mk₀ (functionsComplex k R))) y :=
    (isShift_iff (suspensionShiftIso hU) hU 1 _ y).2 ⟨eqToIso hy.symm⟩
  obtain ⟨e⟩ := nonempty_iso_app_shift_of_isShift.{u} hU hcA hs
  exact ⟨t ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso i₀ ≪≫ eqToIso hy.symm ≪≫ e ≪≫
    (nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cA)).mapIso
      (((CochainComplex.singleFunctors (ModuleCat.{u} (differentialOperators k R))).shiftIso
        1 (-1) 0 (by omega)).app (functionsObj k R))⟩

variable {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] [Algebra R S]
  [IsScalarTower k R S] (c' : CoordinateSystem k S (Fin 1))
  {cA : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶
    Prestack.QCoh (schemeDeRham (chartSpec k R))}
  (hcA : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
    (ModuleCat.{u} (differentialOperators k R)) (ComplexShape.up ℤ))) cA)
  (hA : AreNaturallyEquivalent (cA ≫ restrictSchemeDeRham (𝟙 (chartSpec k R)))
    (PointModels.crystalSections (PointModels.isResolved_standard k R) ≫ restrictFiniteType k R))
  {cB : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ) ⟶
    Prestack.QCoh (schemeDeRham (chartSpec k S))}
  (hcB : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
    (ModuleCat.{u} (differentialOperators k S)) (ComplexShape.up ℤ))) cB)
  (hB : AreNaturallyEquivalent (cB ≫ restrictSchemeDeRham (𝟙 (chartSpec k S)))
    (PointModels.crystalSections (PointModels.isResolved_standard k S) ≫ restrictFiniteType k S))
  {HA : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
    hoFunctor.obj (Prestack.QCoh (schemeDeRham (chartSpec k R)) : SSet.{u + 1})}
  (hHA : nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cA) = HA)
  {HB : CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ ⥤
    hoFunctor.obj (Prestack.QCoh (schemeDeRham (chartSpec k S)) : SSet.{u + 1})}
  (hHB : nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map cB) = HB)

variable (k R S) in
/-- The map of spectra of a map of algebras. -/
abbrev chartMap : chartSpec k S ⟶ chartSpec k R :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (structureMap k R S)).op

include hcA hA hcB hB hHA hHB in
/-- **Pullback of classes pulls forms back.** -/
theorem exists_isClassForm_pointClassPullback
    (a₀ : unitSheaf (schemeDeRham (chartSpec k R)) ≅ HA.obj (functionsAt k R 0))
    (a₁ : (hoPullback (Prestack.toPoint (schemeDeRham (chartSpec k R)))).obj
      ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧) ≅ HA.obj (functionsAt k R (-1))) :
    ∃ (b₀ : unitSheaf (schemeDeRham (chartSpec k S)) ≅ HB.obj (functionsAt k S 0))
      (b₁ : (hoPullback (Prestack.toPoint (schemeDeRham (chartSpec k S)))).obj
        ((unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧) ≅ HB.obj (functionsAt k S (-1))),
      ∀ e ω, IsClassForm c HA a₀ a₁ e ω →
        IsClassForm c' HB b₀ b₁
          (pointClassPullback (ReductionPoint.schemeDeRhamPrestackMap (chartMap k R S)) e)
          (coordinateSlope c c' * algebraMap R S ω) := by
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k S)
  have := isSeparated_algSpec (CommAlgCat.of k S)
  obtain ⟨τ, hτ⟩ := exists_pullbackComparison (𝟙 (chartSpec k R)) (𝟙 (chartSpec k S))
    (chartMap k R S) ((Category.id_comp _).trans (Category.comp_id _).symm) hcA hA hcB hB hHA hHB
  let f := ReductionPoint.schemeDeRhamPrestackMap (chartMap k R S)
  exact exists_isClassForm_pullback c c'
    (fun φ hφ => have := hφ; isIso_map_of_quasiIso hcA hHA φ)
    (fun φ hφ => have := hφ; isIso_map_of_quasiIso hcB hHB φ) τ hτ a₀ a₁
    (eqToIso (hoPullback_obj_unitSheaf f).symm)
    (eqToIso (hoPullback_obj_base (Prestack.toPoint_ext (f ≫ Prestack.toPoint _)
      (Prestack.toPoint _)) _))

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

end
