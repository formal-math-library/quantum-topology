/-
The inverse of a partial homeomorphism which is a local diffeomorphism.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Inverses of local diffeomorphisms

A partial homeomorphism of manifolds which is a local diffeomorphism has a smooth inverse.

## Main results

* `Manifold.contMDiffOn_symm_of_isLocalDiffeomorphAt`
-/

open scoped Manifold ContDiff
open Filter

namespace Manifold

/-- The inverse of a partial homeomorphism is smooth if it is a local diffeomorphism. -/
theorem contMDiffOn_symm_of_isLocalDiffeomorphAt {E E' H H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {j : OpenPartialHomeomorph N M} (h : ∀ x ∈ j.source, IsLocalDiffeomorphAt I' I ∞ j x) :
    ContMDiffOn I I' ∞ j.symm j.target := fun y hy => by
  have h1 := h _ (j.map_target hy)
  have h2 := h1.localInverse_contMDiffAt
  have h3 := h1.localInverse_eventuallyEq_right
  have h4 := h1.localInverse_left_inv h1.localInverse_mem_target
  rw [j.right_inv hy] at h2 h3 h4
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h3, h2.continuousAt (j.open_source.mem_nhds
    (Eq.subst (motive := (· ∈ j.source)) h4.symm (j.map_target hy)))] with z hz hz'
  rw [← j.left_inv hz']
  exact congrArg j.symm hz.symm

end Manifold
