/-
A matching of two generators with different signs.
-/
import Canon.FloerApplications.ContactIndependence.SignedSystem
import Canon.Lemmas.FloerApplications.ContactIndependence.SignedRelation
import Canon.Models.StatementNotions.SignedStepMap.SphereCircle

/-!
# Two generators with different signs

The diagram of genus one of `S² × S¹` has two generators, and for one system of orientations the two
bigons between them cancel.  The matching of each generator with itself, with different signs at the
two, is then a map of the hat group, and no multiple of the identity.

## Main results

* `FarFloer.ContactIndependence.exists_matching_ne`: the map with two signs.
-/

open scoped Manifold ContDiff Polynomial
open FurtherTheory.OrientationSystems FurtherTheory.OrientationSystems.SphereCircle FloerAnalysis
open HeegaardFloer StatementNotions.SphereCircle StatementNotions.StepParity
open FloerTheory.SphereCircleVertex (based)

noncomputable section

namespace FarFloer.ContactIndependence

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- **The matching with two signs**: for a system of orientations for which the bigons cancel, the
matching of each generator with itself, with different signs at the two generators, induces a map of
the hat group, which is no multiple of the identity. -/
theorem exists_matching_ne : ∃ (s : based.SpinClass) (o : (diagram base).Orientations)
    (ε : (diagram base).Generator → ℤˣ)
    (m : (diagram base).integralHomology o (complexPath base) .hat
        ((diagram base).spinGenerators s) →ₗ[ℤ[X]]
      (diagram base).integralHomology o (complexPath base) .hat ((diagram base).spinGenerators s)),
    IsInducedBySignedRelation (X := based) (D := diagram base) (D' := diagram base) Eq ε o o .hat
      (complexPath base) (complexPath base) ((diagram base).spinGenerators s)
      ((diagram base).spinGenerators s) m ∧ ∀ k : ℤ, m ≠ k • LinearMap.id := by
  classical
  obtain ⟨s, hs⟩ := exists_spinGenerators_eq_univ base
  obtain ⟨o, ho⟩ := exists_diskCoefficient_eq_zero
  let ε : (diagram base).Generator → ℤˣ := fun x => if x = source base then 1 else -1
  suffices ∀ G : Set (diagram base).Generator, G = Set.univ →
      ∃ m : (diagram base).integralHomology o (complexPath base) .hat G →ₗ[ℤ[X]]
          (diagram base).integralHomology o (complexPath base) .hat G,
        IsInducedBySignedRelation (X := based) (D := diagram base) (D' := diagram base) Eq ε o o
          .hat (complexPath base) (complexPath base) G G m ∧ ∀ k : ℤ, m ≠ k • LinearMap.id from
    ⟨s, o, ε, this _ hs⟩
  rintro _ rfl
  have : Finite (diagram base).Generator := AnalyticBridge.finite_generator _
  have : Fintype (Set.univ : Set (diagram base).Generator) := Fintype.ofFinite _
  obtain ⟨m, hm, hne⟩ := exists_inducesOnHomology_ne (L := Flavour.hat.levels)
    (r := fun x y : (Set.univ : Set (diagram base).Generator) => x.1.1 = y.1.1)
    (ε := fun x => ε x.1)
    (fun x y => ⟨fun h => (Subtype.ext (Subtype.ext h)).symm, fun h => h ▸ rfl⟩) ho
    (x := ⟨source base, Set.mem_univ _⟩) (y := ⟨target base, Set.mem_univ _⟩)
    (by simp [ε, (source_ne_target base).symm]) ⟨0, rfl⟩
  exact ⟨m, hm, hne⟩

end FarFloer.ContactIndependence

end
