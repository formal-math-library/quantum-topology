/-
Orientation-preserving maps of space are local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold.Orientation.Euclidean

/-!
# Local inverses of orientation-preserving maps of space

## Main results

* `Skein.CoreTube.isLocalDiffeomorphAt_of_preserves`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.CoreTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ι : EuclideanSpace ℝ (Fin 3) → M}

/-- A smooth orientation-preserving map of `ℝ³` into a manifold is a local diffeomorphism at
every point. -/
theorem isLocalDiffeomorphAt_of_preserves (hι : ContMDiff (𝓡 3) I ∞ ι)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) (x : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) I ∞ ι x := by
  obtain ⟨A, hA, -⟩ := ho x
  have hbij : Function.Bijective (mfderiv (𝓡 3) I ι x) := by
    have : ⇑(mfderiv (𝓡 3) I ι x) = ⇑A := funext fun v => (hA v).symm
    rw [this]
    exact A.bijective
  have A' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := A
  have : FiniteDimensional ℝ E := A'.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hι.contMDiffAt) hbij

end Skein.CoreTube
