/-
The complexes of monopole Floer homology, for all data.
-/
import Canon.Lemmas.MonopoleFloer.ChernClass
import Canon.Lemmas.MonopoleFloer.Push.CheckComplex
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.CheckComplex

/-!
# The complexes of monopole Floer homology

For all data, the “to” complex is a complex, and the map `U` commutes with the differential.

## Main results

* `MonopoleFloer.isComplex_checkMatrix`: **the complex**.
* `MonopoleFloer.commute_checkMapMatrix`: **the map `U`**.
-/

open scoped Manifold ContDiff
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

variable (h : IsFloerDatum o s he u q) (d : OrientationData he u q)

include h

/-- **The “to” complex** is a complex: the rows of its matrix are finite, and the differential has
square zero. -/
theorem isComplex_checkMatrix :
    (∀ x, {y | checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
        (unstableClasses he u q) (integralRigid d) (integralRigidReducible d) x y ≠ 0}.Finite) ∧
      (∀ a b, {c | integralRigidReducible d a c * integralRigid d c b ≠ 0}.Finite) ∧
        ∀ x, matrixEndomorphism (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
            (unstableClasses he u q) (integralRigid d) (integralRigidReducible d))
          (matrixEndomorphism (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
            (unstableClasses he u q) (integralRigid d) (integralRigidReducible d)) x) = 0 := by
  borelize Y
  obtain ⟨ho, ⟨hu, hs⟩, hus, hq, ha⟩ := id h
  obtain hf | ⟨θ, k, hk, hθ⟩ := hasFlatConnection_or_exists_hasChernValue he ho hu hs hus
  · let D : SliceDatum := ⟨Y, e, he, u, hus, d.field_ne_zero, q, hq, univ, fun _ _ _ _ => trivial⟩
    obtain ⟨deg, hdeg, -⟩ := SliceDatum.exists_isDegree_lifts (D := D) hf ha
    obtain ⟨p⟩ := (inferInstance : Nonempty Y)
    obtain ⟨σ, hσ⟩ := exists_isGenericSection hus d.field_ne_zero hq ha p
    have hG := SliceDatum.isGradedComplex_of_hasFlatConnection (D := D) hf ha d ⟨σ, hσ⟩ hdeg
    obtain ⟨hn, -⟩ := SliceDatum.isGradedCount (D := D) hdeg d ⟨σ, hσ⟩
    have h1 := SliceDatum.finite_checkClass (D := D) hdeg
    have h2 := SliceDatum.finite_setOf_integralRigidReducible_ne_zero (D := D) hdeg d
    refine ⟨fun x => (h1 (deg x.1 - 1)).subset fun y hy => ?_, fun a b => (h2 a).subset
      fun c hc => left_ne_zero_of_mul hc, hG.differential_apply_differential⟩
    exact (hn.degree_of_checkMatrix_ne_zero hy).le
  · exact isComplex_checkMatrix_of_hasChernValue hk hθ h d

/-- **The map `U`** commutes with the differential. -/
theorem commute_checkMapMatrix {p : Y} (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) :
    (∀ x, {y | checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q)
        (unstableClasses he u q) (integralRigid d) (integralRigidReducible d) (integralCut d σ)
        (integralCutReducible d σ) x y ≠ 0}.Finite) ∧
      (∀ a b, {c | integralRigidReducible d a c * integralCut d σ c b +
        integralCutReducible d σ a c * integralRigid d c b ≠ 0}.Finite) ∧
      Commute
        (matrixEndomorphism (checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q)
          (unstableClasses he u q) (integralRigid d) (integralRigidReducible d) (integralCut d σ)
          (integralCutReducible d σ)))
        (matrixEndomorphism (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
          (unstableClasses he u q) (integralRigid d) (integralRigidReducible d))) := by
  borelize Y
  obtain ⟨ho, ⟨hu, hs⟩, hus, hq, ha⟩ := id h
  obtain hf | ⟨θ, k, hk, hθ⟩ := hasFlatConnection_or_exists_hasChernValue he ho hu hs hus
  · let D : SliceDatum := ⟨Y, e, he, u, hus, d.field_ne_zero, q, hq, univ, fun _ _ _ _ => trivial⟩
    obtain ⟨deg, hdeg, -⟩ := SliceDatum.exists_isDegree_lifts (D := D) hf ha
    have hG := SliceDatum.isGradedComplex_of_hasFlatConnection (D := D) hf ha d σ hdeg
    obtain ⟨hn, hm⟩ := SliceDatum.isGradedCount (D := D) hdeg d σ
    have h1 := SliceDatum.finite_checkClass (D := D) hdeg
    have h2 := SliceDatum.finite_setOf_integralRigidReducible_ne_zero (D := D) hdeg d
    have h3 := SliceDatum.finite_setOf_integralCutReducible_ne_zero (D := D) hdeg d σ
    refine ⟨fun x => (h1 (deg x.1 - 2)).subset fun y hy => ?_,
      fun a b => ((h2 a).union (h3 a)).subset fun c hc => ?_, hG.commute⟩
    · exact (hn.degree_of_checkMapMatrix_ne_zero hm hy).le
    · by_contra h0
      have h1 : integralRigidReducible d a c = 0 := not_not.1 (not_or.1 h0).1
      have h2 : integralCutReducible d σ a c = 0 := not_not.1 (not_or.1 h0).2
      exact hc (by rw [h1, h2, zero_mul, zero_mul, add_zero])
  · exact commute_checkMapMatrix_of_hasChernValue hk hθ h d σ

end MonopoleFloer
