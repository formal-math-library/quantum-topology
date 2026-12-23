/-
The combinatorial and the metric form of CAT(0) for cube complexes.
-/
import Canon.Lemmas.RefinedNotions.CubeMetric.Hyperplanes
import Canon.Lemmas.RefinedNotions.CubeMetric.Links

/-!
# CAT(0) cube complexes

A cube complex is CAT(0) in the combinatorial sense, that is simply connected with flag complexes as
vertex links, exactly when it is non-empty and a CAT(0) space with its length metric.  The complex
may have infinite dimension.

## Main result

* `RefinedNotions.CubeMetric.isCATZero_iff`
-/

open CubeComplex

universe u

namespace RefinedNotions.CubeMetric

/-- **The theorem of Gromov and Leary**: a cube complex is CAT(0) in the combinatorial sense exactly
when it is non-empty and CAT(0) with its length metric. -/
theorem isCATZero_iff {X : Type u} [TopologicalSpace X] (K : CubeComplex X) :
    K.IsCATZero ↔ Nonempty X ∧ EMetric.IsCATZero (LengthSpace K) := by
  refine ⟨fun h => ⟨have := h.1; inferInstance, isCATZero_lengthSpace h⟩, fun ⟨hne, h⟩ => ?_⟩
  let m : MetricSpace (LengthSpace K) :=
    @EMetricSpace.toMetricSpace _ { eq_of_edist_eq_zero := fun {x y} => h.1 x y } fun x y => by
      obtain ⟨γ, L, hγ⟩ := h.2.1 x y
      exact hγ.edist_eq ▸ ENNReal.ofReal_ne_top
  have hne : Nonempty (LengthSpace K) := hne
  have := h.contractibleSpace
  have := contractibleSpace_of_lengthSpace (K := K)
  obtain ⟨hgeo, hM⟩ :=
    (SharedLemmasB.MidpointInequality.isCATZero_iff_hasGeodesics (X := LengthSpace K)).1 h
  exact ⟨inferInstance, isNonpositivelyCurved (M := LengthSpace K) (p := id) (fun x y => rfl) hM
    Function.injective_id hgeo Function.surjective_id⟩

end RefinedNotions.CubeMetric
