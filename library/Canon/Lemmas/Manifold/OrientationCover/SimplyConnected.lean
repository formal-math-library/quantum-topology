/-
A simply connected manifold is orientable.
-/
import Canon.Lemmas.Manifold.OrientationCover.Covering
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.LinearAlgebra.Orientation

/-!
# Simply connected manifolds are orientable

The projection of the orientation double cover lifts the identity of a simply connected manifold,
and the lift is an orientation.

## Main results

* `Manifold.nonempty_orientation_of_simplyConnectedSpace`
-/

open Module
open scoped Manifold

namespace Manifold

open TwistedIBundle.Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- A simply connected manifold, possibly with boundary, has an orientation. -/
theorem nonempty_orientation_of_simplyConnectedSpace [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] : Nonempty (Orientation I S) := by
  obtain ⟨x⟩ : Nonempty S := inferInstance
  obtain ⟨s, ⟨-, hs⟩, -⟩ := isCoveringMap_proj.existsUnique_continuousMap_lifts
    (ContinuousMap.id S) x
    (mk x (Module.finBasis ℝ E).orientation : TwistedIBundle.Cover I S) rfl
  obtain ⟨o, -⟩ := exists_orientation_of_section s.continuous (congrFun hs)
  exact ⟨o⟩

end Manifold
