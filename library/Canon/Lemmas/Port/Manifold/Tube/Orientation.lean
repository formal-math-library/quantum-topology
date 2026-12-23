import Canon.Lemmas.Port.Manifold.Unknot.Tube
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery

/-!
# The orientation of a tube in any model

A tube is oriented when it preserves orientations in coordinates, whatever the model of the
three-manifold, so a local diffeomorphism preserving orientations carries oriented tubes to
oriented tubes.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {K : Set M}
  {τ : Circle × ℂ → M}

/-- A map of space which sends the coordinate frame to a positive one preserves orientations. -/
theorem preservesOrientationAt_of_isPositiveFrame_single {f : EuclideanSpace ℝ (Fin 3) → M}
    {v : EuclideanSpace ℝ (Fin 3)} {h : finrank ℝ E = 3}
    (hv : IsPositiveFrame (o.orient (f v)) fun i =>
      differential (𝓡 3) I f v (EuclideanSpace.single (Fin.cast h i) 1)) :
    PreservesOrientationAt (standardOrientation 3) o f v := by
  unfold PreservesOrientationAt
  set A := (differential (𝓡 3) I f v).toLinearMap with hA
  change PreservesOrientation A (euclideanOrientation 3) _
  generalize o.orient (f v) = p at hv
  induction p using Module.Ray.ind with | h g hg =>
  rw [isPositiveFrame_rayOfNeZero] at hv
  rw [euclideanOrientation, Basis.orientation, preservesOrientation_rayOfNeZero_iff _ hg
    (h.trans finrank_euclideanSpace_fin.symm)
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)),
    Basis.det_self, one_mul]
  refine lt_of_lt_of_eq hv (congrArg g (funext fun i => ?_))
  simp [frameMap, hA]

/-- A tube in coordinates preserves orientations. -/
theorem IsOrientedTube.preservesOrientationAt_coord (hτ : IsOrientedTube o K τ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) o (τ ∘ solidTorusCoord) v :=
  let ⟨_, hv⟩ := hτ.orientation v
  preservesOrientationAt_of_isPositiveFrame_single hv

end Port
