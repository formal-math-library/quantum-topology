import Canon.Lemmas.FurtherTheory.InfinityCat.CompactThickClosure
import Canon.Lemmas.FurtherTheory.InfinityCat.DetectingShifts
import Canon.Models.FurtherTheory.SimplicialModules.Generated

/-!
# Perfect modules over a simplicial algebra

The dualisable modules over a simplicial commutative algebra are those in the smallest class of
modules that contains the algebra and is closed under shifts, finite colimits and retracts.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, Section 3.1.

## Main results

* `FurtherTheory.SimplicialModules.isDualisable_algebraModules_iff_forall_mem`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat InfinityFoundations
  SimplicialDifferential DerivedGeometry DerivedGeometry.SimplicialModuleTuple InfinityCat.Operators
open scoped Cardinal

namespace FurtherTheory.SimplicialModules

variable {k : Type u} [CommRing k] (A : SimplicialObject (CommAlgCat.{u} k))

/-- **The dualisable modules are the perfect ones**: those in every class of modules that contains
the algebra and is closed under shifts, finite colimits and retracts. -/
theorem isDualisable_algebraModules_iff_forall_mem
    {x : (underlying (algebraModulesProj A) : SSet.{u + 1}) _⦋0⦌} :
    IsDualisable (algebraModulesProj A) x ↔
      ∀ Q : Set ((underlying (algebraModulesProj A) : SSet.{u + 1}) _⦋0⦌),
        (∀ {z}, IsUnitVertex (algebraModulesProj A) z.1 → z ∈ Q) →
        (∀ {n : ℤ} {x y}, IsShift (underlying (algebraModulesProj A) : SSet.{u + 1}) n x y →
          x ∈ Q → y ∈ Q) →
        (∀ {N : SSet.{u + 1}} [N.Finite]
          {h : N ⊗ Δ[1] ⟶ (underlying (algebraModulesProj A) : SSet.{u + 1})} {x},
          IsColimitCocone h x → (∀ k, (ι₀ ≫ h).app _ k ∈ Q) → x ∈ Q) →
        (∀ {x y : (underlying (algebraModulesProj A) : SSet.{u + 1}) _⦋0⦌},
          Retract (hoObj y) (hoObj x) → x ∈ Q → y ∈ Q) → x ∈ Q := by
  obtain ⟨hcg, hc⟩ := compactlyGenerated_algebraModules A
  obtain ⟨hqc, e, hl, hz⟩ := exists_isLocalizationAt_member A
  let D : SSet.QCat.{u + 1} := ⟨(underlying (algebraModulesProj A) : SSet.{u + 1}), hqc⟩
  have hj := isLocalizationAt_nerveMap_fibreResolution_comp A hl
  have hst := isStableCategory_totalQuasiIsos_localisation (D := D) hj
  have hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) D.obj :=
    hasColimitsOfShape_of_isCocomplete.{u} hcg.2.1 fun n =>
      have : _root_.Finite ((Λ[2, 0] : SSet.{u + 1}).obj n) := Subtype.finite
      Countable.toSmall _
  have hA := isSymmetricMonoidal_algebraModulesProj A
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, algebraModulesProj A, hA⟩
  refine ⟨fun hx Q hunit hshift hfin hret => ?_, fun h => ?_⟩
  · obtain ⟨hfu, -, hdet⟩ := factorsFiniteSums_unit_and_detects (D := D) hj
    obtain ⟨i⟩ := nonempty_iso_fibreResolution_unit A hl
    obtain ⟨S, hSsmall, hS, hSdet⟩ := exists_detectsInvertible_shifts.{u} hst hdet
    have hcu := (hc _).2 (Operators.isDualisable_of_isUnitObject (C := C) (hz.isUnitObject hA))
    refine mem_of_isCardinalCompact_of_finiteColimits.{u} hcg.2.1 hcg.2.2.1 S (fun s hs => ?_)
      hSdet (fun s hs => ?_) (fun N _ _ _ => hfin) hret ((hc x).2 hx)
    · obtain ⟨n, hn⟩ := hS s hs
      exact (hn.isCardinalCompact_iff hst hp).1 (isCardinalCompact_of_retract (Retract.ofIso i) hcu)
    · obtain ⟨n, hn⟩ := hS s hs
      exact hshift hn (hret (Retract.ofIso i) (hunit hz))
  · refine h {x | IsDualisable (algebraModulesProj A) x}
      (fun hz => Operators.isDualisable_of_isUnitObject (C := C) (hz.isUnitObject hA))
      (fun hn hx => (hc _).1 ((hn.isCardinalCompact_iff hst hp).1 ((hc _).2 hx)))
      (fun hh hk => (hc _).1 (hh.isCardinalCompact Cardinal.isRegular_aleph0.{u}
        (hasCardinalLT_nonDegenerate_of_finite Cardinal.isRegular_aleph0) fun k => (hc _).2 (hk k)))
      fun r hx => (hc _).1 (isCardinalCompact_of_retract r ((hc _).2 hx))

end FurtherTheory.SimplicialModules
