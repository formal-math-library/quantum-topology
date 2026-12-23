import Canon.Lemmas.Algebra.SimplicialModules.ConstantRing
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.InitialPoint
import Canon.Lemmas.FurtherTheory.DerivedGeometry.QCAffine.Evaluation
import Canon.Lemmas.FurtherTheory.InfinityCat.ShiftsGenerate
import Canon.Lemmas.FurtherTheory.SimplicialQCohInitial
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.UnitVertexMap
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Models.FurtherTheory.DerivedInfinityCategory.ChainLocalization
import Canon.Models.FurtherTheory.QCAffine.SimplicialAlgebras
import Canon.Models.FurtherTheory.SimplicialModules.Generated

/-!
# Sheaves on affine derived schemes over an arbitrary commutative ring

The sheaves on the spectrum of a simplicial algebra are the modules over it, by evaluation at the
identity point.  So they are compactly generated, by the structure sheaf, and the compact ones are
the dualisable ones; on the spectrum of an ordinary algebra they are its derived infinity-category.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 3.1.

## Main results

* `FurtherTheory.QCAffine.isEquivalence_qcEvaluation_spec`
* `FurtherTheory.QCAffine.compactlyGenerated_qc`
* `FurtherTheory.QCAffine.isCompactGenerator_qc`
* `FurtherTheory.QCAffine.exists_isEquivalence_derivedInfinityCategory`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.FurtherTheory SimplicialDifferential
  DerivedGeometry.SimplicialModuleTuple FurtherTheory.SimplicialModules
open scoped Cardinal

noncomputable section

namespace FurtherTheory.QCAffine

variable {k : Type u} [CommRing k]

/-- The unit is a compact generator of the modules over a simplicial algebra. -/
theorem isCompactGenerator_algebraModules (A : SimplicialObject (CommAlgCat.{u} k))
    {x : (underlying (algebraModulesProj A) : SSet.{u + 1}) _⦋0⦌}
    (hx : IsUnitVertex (algebraModulesProj A) x.1) : IsCompactGenerator.{u} x := by
  obtain ⟨hqc, e, hl, hz⟩ := exists_isLocalizationAt_member A
  let D : SSet.QCat.{u + 1} := ⟨(underlying (algebraModulesProj A) : SSet.{u + 1}), hqc⟩
  have hj := isLocalizationAt_nerveMap_fibreResolution_comp A hl
  have hst := isStableCategory_totalQuasiIsos_localisation (D := D) hj
  obtain ⟨hfin, hsmall, hdet⟩ := factorsFiniteSums_unit_and_detects (D := D) hj
  obtain ⟨i⟩ := nonempty_iso_fibreResolution_unit A hl
  obtain ⟨j⟩ := hz.nonempty_iso (isSymmetricMonoidal_algebraModulesProj A) hx
  let _ := hoPreadditive hst
  exact isCompactGenerator_of_shifts hst (isCocomplete_totalQuasiIsos_localisation (D := D) hj)
    ((Triangulated.CompactThick.factorsFiniteSums.{u} _).prop_of_iso (i ≪≫ j) hfin)
    fun X hX => hdet X fun n y hy => hX n y (hy.of_iso hst (i ≪≫ j) (Iso.refl _))

section Evaluation

variable {Y : Prestack k} {y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌}
  (h : IsEquivalence (qcEvaluation Y y))

include h

/-- If evaluation at a simplicial point is an equivalence on tuples of sheaves, then it is one from
the sheaves to the modules over the algebra of the point. -/
theorem isEquivalence_underlyingMap_qcEvaluation :
    IsEquivalence (InfinityCat.underlyingMap (qcEvaluation Y y)
      (isSymMonFunctor_qcEvaluation (isCoCartesianFamily_simplicialModuleFamilyProj k) _ _).1) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hC := (isSymmetricMonoidal_qcProj hq Y).isCoCartesianFibration
  have hD := (hq.2 ((simplicialPointsOf.algebra Y).app _ y)).isCoCartesianFibration
  have := hC.1
  have := hD.1
  exact (h.isEquivalenceOver hC hD
    (isSymMonFunctor_qcEvaluation hq _ _).1).isEquivalence_underlyingMap

/-- Then the sheaves are compactly generated, and the compact ones are the dualisable ones. -/
theorem compactlyGenerated_qc :
    InfinityCat.IsCompactlyGenerated.{u} (QC Y : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcProj Y) x := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  refine (compactlyGenerated_iff_of_isEquivalence (C := qcMonoidal hq Y)
    (D := ⟨_, familyFibreProj (simplicialModuleFamilyProj k) _, hq.2 _⟩) h
    (isSymMonFunctor_qcEvaluation hq Y y).1).2 ?_
  obtain ⟨B, hB⟩ := nerveEquiv.symm.surjective ((simplicialPointsOf.algebra Y).app _ y)
  exact hB ▸ compactlyGenerated_algebraModules B

/-- Then the structure sheaf is a compact generator. -/
theorem isCompactGenerator_qc {x : (QC Y : SSet.{u + 1}) _⦋0⦌} (hx : IsUnitVertex (qcProj Y) x.1) :
    IsCompactGenerator.{u} x := by
  have hE := isSymMonFunctor_qcEvaluation (isCoCartesianFamily_simplicialModuleFamilyProj k) Y y
  obtain ⟨hQ, hM, G, h₁, h₂⟩ := isEquivalence_underlyingMap_qcEvaluation h
  obtain ⟨η⟩ := h₁.nonempty_iso_hoFunctor
  have key : ∀ (v) (hv : v = (simplicialPointsOf.algebra Y).app _ y)
      (z : (underlying (familyFibreProj (simplicialModuleFamilyProj k) v) : SSet.{u + 1}) _⦋0⦌),
      IsUnitVertex (familyFibreProj (simplicialModuleFamilyProj k) v) z.1 →
        IsCompactGenerator.{u} z := by
    rintro v - z hz
    obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective v
    exact isCompactGenerator_algebraModules B hz
  exact isCompactGenerator_of_isEquivalence ⟨hM, hQ, _, h₂.symm, h₁.symm⟩
    (η.app (hoObj x)).symm (key _ rfl ((InfinityCat.underlyingMap _ hE.1).app _ x) (hx.map hE))

/-- If the algebra of the point is an ordinary algebra `R`, then the sheaves are its derived
infinity-category. -/
theorem exists_isEquivalence_derivedInfinityCategory {R : CommAlgCat.{u} k}
    (hR : (simplicialPointsOf.algebra Y).app _ y =
      nerveEquiv.symm ((Functor.const SimplexCategoryᵒᵖ).obj R)) :
    ∃ e : (QC Y : SSet.{u + 1}) ⟶ derivedInfinityCategory (ModuleCat.{u} R), IsEquivalence e := by
  have key : ∀ v, v = nerveEquiv.symm ((Functor.const SimplexCategoryᵒᵖ).obj R) →
      ∃ e : (underlying (familyFibreProj (simplicialModuleFamilyProj k) v) : SSet.{u + 1}) ⟶
        derivedInfinityCategory (ModuleCat.{u} R), IsEquivalence e := by
    rintro _ rfl
    obtain ⟨_, e, hl, -⟩ :=
      exists_isLocalizationAt_member ((Functor.const SimplexCategoryᵒᵖ).obj R)
    obtain ⟨q, hq⟩ := exists_isLocalizationAt_derivedInfinityCategory (A := ModuleCat.{u} R)
    have : Quasicategory (derivedInfinityCategory (ModuleCat.{u} R)) := inferInstance
    obtain ⟨T, hT, -⟩ := exists_isEquivalence_of_isLocalizationAt
      (isLocalizationAt_nerveMap_constantComplexes_comp (R := CommRingCat.of R)
        (isLocalizationAt_nerveMap_fibreResolution_comp _ hl)) hq
    exact ⟨T, hT⟩
  obtain ⟨T, hT⟩ := key _ hR
  exact ⟨_, (isEquivalence_underlyingMap_qcEvaluation h).comp hT⟩

end Evaluation

section Point

variable (k)

/-- **The sheaves on the spectrum of a commutative ring, taken as ground ring, are its derived
infinity-category.** -/
theorem exists_isEquivalence_qc_point :
    ∃ e : (QC (point k) : SSet.{u + 1}) ⟶ derivedInfinityCategory (ModuleCat.{u} k),
      IsEquivalence e := by
  obtain ⟨y, hy, hi⟩ := SimplicialQCohInitial.exists_initial_point k
  exact exists_isEquivalence_derivedInfinityCategory (R := CommAlgCat.of k k)
    (SimplicialQCohInitial.isEquivalence_qcEvaluation (point k) y hi) hy

end Point

section Spec

/-- The spectrum of a simplicial algebra. -/
abbrev specOf (B : SimplicialObject (CommAlgCat.{u} k)) : Prestack k :=
  Spec ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm B))

/-- The identity point of the spectrum of a simplicial algebra, presented by that algebra. -/
def presentedPoint (B : SimplicialObject (CommAlgCat.{u} k)) :
    (simplicialPointsOf (specOf B) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(Spec.identityPoint _, nerveEquiv.symm B), Spec.proj_identityPoint _⟩

/-- **Sheaves on the spectrum of a simplicial algebra are its modules**, with the tensor products,
by evaluation at the identity point. -/
theorem isEquivalence_qcEvaluation_spec (B : SimplicialObject (CommAlgCat.{u} k)) :
    IsEquivalence (qcEvaluation (specOf B) (presentedPoint B)) :=
  isEquivalence_qcEvaluation_of_isStronglyInitial_point
    (isLocalizationAt_ofSimplicialAlgebraFunctor k) _ _
    (AffineOpenPoints.isStronglyInitial_identityPoint _)

end Spec

end FurtherTheory.QCAffine

end
