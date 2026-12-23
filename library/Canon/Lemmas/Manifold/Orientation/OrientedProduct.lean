/-
The orientation of an oriented product is the pull-back of the product orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Manifold.Orientation.IsProduct
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The orientation of an oriented product

A manifold with a diffeomorphism onto a product of oriented manifolds is their oriented product for
exactly one orientation, the pull-back of the product orientation.

## Main result

* `Manifold.Orientation.isProduct_iff_eq_comap`
-/

open scoped Manifold ContDiff

namespace Manifold.Orientation

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F G F' G' : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold K ∞ N]

/-- A diffeomorphism `ψ` of `M` onto `S × N` exhibits `M` as the oriented product exactly for the
pull-back along `ψ` of the product orientation. -/
theorem isProduct_iff_eq_comap {o : Orientation I M} {oS : Orientation J S} {oN : Orientation K N}
    (ψ : M ≃ₘ^∞⟮I, J.prod K⟯ S × N) :
    o.IsProduct oS oN ψ ↔ o = (oS.prod oN).comap ψ (ψ.contMDiff.of_le (by simp)) fun x =>
      (ψ.mfderivToContinuousLinearEquiv (by simp) x).bijective :=
  (and_iff_right ⟨ψ, rfl⟩).trans (preserves_iff_eq_comap _ _)

end Manifold.Orientation
