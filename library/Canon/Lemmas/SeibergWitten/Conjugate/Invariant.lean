/-
Charge conjugation of the counts of smooth Euler structures.
-/
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.SeibergWitten.Conjugate.Count
import Canon.SeibergWitten.Invariant

/-!
# Charge conjugation of the counts of Euler structures

On a three-manifold without boundary the opposite of the structure of `u` is the one of `-u`, so
its counts for `-η` are the counts of the structure for `η`, and its invariants are the same.

## Main results

* `SeibergWitten.isCount_conj_iff`: the counts.
* `SeibergWitten.isInvariant_conj_iff`: the invariants, first Betti number at least two.
-/

universe u

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace.MetrizableSpace M]

/-- A count of a structure is one of the opposite structure for the opposite perturbation. -/
theorem IsCount.conjugate {o : Manifold.Orientation I M} {ε : SmoothEulerStructure I M}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {n : ℤ} (h : IsCount o ε η n) :
    IsCount o ε.conj (-η) n := by
  obtain ⟨g, e, he, v, hv, horth, hor, hvs, rfl, hsuit, hcount⟩ := h
  exact ⟨g, e, he, -v, hv.neg, horth, hor, hvs.neg_section,
    (SmoothEulerStructure.conj_mk_eq_mk_neg hv).symm,
    fun k => (isSuitable_neg_field_iff k η).2 (hsuit k),
    (isMonopoleCount_neg_field_iff η n).2 hcount⟩

/-- **The counts of the opposite structure.** -/
theorem isCount_conj_iff (o : Manifold.Orientation I M) (ε : SmoothEulerStructure I M)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) :
    IsCount o ε.conj (-η) n ↔ IsCount o ε η n := by
  refine ⟨fun h => ?_, IsCount.conjugate⟩
  simpa only [SmoothEulerStructure.conj_conj_of_boundaryless, neg_neg] using h.conjugate

/-- **The invariants of the opposite structure.** -/
theorem isInvariant_conj_iff (o : Manifold.Orientation I M) (ε : SmoothEulerStructure I M) (n : ℤ) :
    IsInvariant o ε.conj n ↔ IsInvariant o ε n := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨η, h⟩ => ⟨-η, ?_⟩,
    fun ⟨η, h⟩ => ⟨-η, h.conjugate⟩⟩
  refine (isCount_conj_iff o ε (-η) n).1 ?_
  rwa [neg_neg]

end SeibergWitten
