import Canon.Lemmas.Port.Manifold.TopologicalOrientability
import Canon.Lemmas.Port.Notions.Manifold.OrientedHomeomorph
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The half-space in Euclidean space

Linear automorphisms of `ℝⁿ` restricted to the half-space preserve orientation according to their
effect on the standard orientation; the reflection in the boundary hyperplane reverses it.
-/

noncomputable section

namespace Port

open Set Filter Topology
open scoped Manifold

variable {n : ℕ} [NeZero n]

/-- The reflection of `ℝⁿ` that changes the sign of the coordinate `0`. -/
def coordReflection (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Submodule.reflection
    (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)))ᗮ).toContinuousLinearEquiv

theorem coordReflection_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordReflection n v i = if i = 0 then -v i else v i := by
  rcases eq_or_ne i 0 with rfl | h <;>
    simp [coordReflection, Submodule.reflection_orthogonal,
      Submodule.reflection_singleton_apply, EuclideanSpace.inner_single_left, *]
  ring

theorem det_coordReflection :
    (coordReflection n : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det < 0 := by
  change LinearMap.det (Submodule.reflection _).toLinearMap < 0
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (by simp)]
  norm_num

end Port
