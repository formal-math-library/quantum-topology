import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeComplex
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.ScalarHomotopy
import Canon.Lemmas.FurtherTheory.DerivedGeometry.SimplicialModules.MemberLocalisation
import Canon.Lemmas.FurtherTheory.DerivedGeometry.SimplicialModules.TensorColimits
import Canon.Lemmas.FurtherTheory.InfinityCat.InfiniteCopower
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Models.FurtherTheory.SimplicialModules.UnitGenerates

/-!
# The modules over a simplicial algebra are compactly generated

The free module of rank one over a simplicial commutative algebra is the unit of the modules over
it.  It is compact and its shifts detect zero objects, and tensor products preserve colimits.  So
the modules are compactly generated, and their compact objects are the dualisable ones.

## Main results

* `FurtherTheory.SimplicialModules.compactlyGenerated_algebraModules`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat SimplicialDifferential DerivedGeometry
  DerivedGeometry.SimplicialModuleTuple InfinityCat.Operators
open scoped Cardinal

namespace FurtherTheory.SimplicialModules

/-- **The modules over a simplicial algebra are compactly generated, and their compact objects are
the dualisable ones.** -/
theorem compactlyGenerated_algebraModules {k : Type u} [CommRing k]
    (A : SimplicialObject (CommAlgCat.{u} k)) :
    InfinityCat.IsCompactlyGenerated.{u} (underlying (algebraModulesProj A) : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (algebraModulesProj A) x := by
  obtain ⟨hqc, e, hl, hz⟩ := exists_isLocalizationAt_member A
  let D : SSet.QCat.{u + 1} := ⟨(underlying (algebraModulesProj A) : SSet.{u + 1}), hqc⟩
  have hj := isLocalizationAt_nerveMap_fibreResolution_comp A hl
  have hst := isStableCategory_totalQuasiIsos_localisation (D := D) hj
  have hco := isCocomplete_totalQuasiIsos_localisation (D := D) hj
  obtain ⟨hfin, hsmall, hdet⟩ := factorsFiniteSums_unit_and_detects (D := D) hj
  obtain ⟨i⟩ := nonempty_iso_fibreResolution_unit A hl
  have hA := isSymmetricMonoidal_algebraModulesProj A
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, algebraModulesProj A, hA⟩
  let _ := hoPreadditive hst
  exact compactlyGenerated_of_unit (C := C) hst hco
    (fun T hT => preservesColimitsInEachVariable_algebraModules A hA hco hT)
    (IsUnitVertex.isUnitObject hA hz)
    ((Triangulated.CompactThick.factorsFiniteSums.{u} _).prop_of_iso i hfin)
    fun X hX => hdet X fun n y hy => hX n y (hy.of_iso hst i (Iso.refl _))

/-- **Over a nonzero algebra some module is not perfect**: a countable coproduct of copies of the
unit is compact for the first uncountable cardinal, but not dualisable. -/
theorem exists_not_isDualisable_algebraModules {k : Type u} [CommRing k] (R : CommAlgCat.{u} k)
    [Nontrivial R] :
    ∃ x : (underlying (algebraModulesProj ((Functor.const SimplexCategoryᵒᵖ).obj R)) :
        SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} (Cardinal.aleph 1) x ∧
        ¬ IsDualisable (algebraModulesProj ((Functor.const SimplexCategoryᵒᵖ).obj R)) x := by
  let A : SimplicialObject (CommAlgCat.{u} k) := (Functor.const SimplexCategoryᵒᵖ).obj R
  obtain ⟨hqc, e, hl, hz⟩ := exists_isLocalizationAt_member A
  let D : SSet.QCat.{u + 1} := ⟨(underlying (algebraModulesProj A) : SSet.{u + 1}), hqc⟩
  have hj := isLocalizationAt_nerveMap_fibreResolution_comp A hl
  have hst := isStableCategory_totalQuasiIsos_localisation (D := D) hj
  have hco := isCocomplete_totalQuasiIsos_localisation (D := D) hj
  obtain ⟨hfin, hsmall, hdet⟩ := factorsFiniteSums_unit_and_detects (D := D) hj
  obtain ⟨i⟩ := nonempty_iso_fibreResolution_unit A hl
  obtain ⟨x, hx, hx'⟩ := exists_copower_not_isCardinalCompact hst hco hfin hdet fun h => by
    have h' := h.of_iso i.symm
    have h₁ : Limits.IsZero (hoObj ((fibreUnit A).app (op ⦋0⦌) (freeVertex PUnit.{u + 1} A))) := by
      let E := Cat.equivOfIso (hoFunctor.mapIso e)
      exact Limits.IsZero.of_full_of_faithful_of_isZero E.functor _ h'
    have := algebraMap_eq_zero_of_fibreHoMap_fibreScalar_eq (R := R) (c := 1) (h₁.eq_of_src _ _)
    rw [map_one] at this
    exact one_ne_zero this
  exact ⟨x, hx, fun hd => hx' (((compactlyGenerated_algebraModules A).2 x).2 hd)⟩

end FurtherTheory.SimplicialModules
