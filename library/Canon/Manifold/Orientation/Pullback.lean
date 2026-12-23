/-
The pull-back of an orientation along a map whose differential is invertible at every point.
-/
import Canon.Manifold.Orientation
import Canon.LinearAlgebra.Orientation.Congr
import Canon.Lemmas.Manifold.Orientation.Transport

/-!
# Pull-back of orientations

Let `f : M → M'` be a map of class `C¹` between manifolds (boundary and corners allowed, the
models may differ) whose differential is a linear isomorphism at every point: a local
diffeomorphism, a covering map, the inclusion of an open subset or of a domain with boundary.
An orientation of `M'` pulls back to an orientation of `M`: the differential of `f` at `x`
identifies the tangent space of `M` at `x` with the tangent space of `M'` at `f x`, and the
orientation of the latter is transported back.

## Main definitions

* `Manifold.Orientation.comap o' f hf hf'`: the pull-back of the orientation `o'` along `f`.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The pull-back of the orientation `o'` of `M'` along a map `f : M → M'` of class `C¹` whose
differential is bijective at every point: the orientation of `M` whose value at `x` is the
orientation of the tangent space of `M` at `x` that the differential of `f` at `x` carries to
the value of `o'` at `f x`.  It is the only orientation of `M` for which `f` preserves
orientation.

See more: standard textbooks -/
def Orientation.comap (o' : Orientation I' M') (f : M → M') (hf : ContMDiff I I' 1 f)
    (hf' : ∀ x, Function.Bijective (mfderiv I I' f x)) : Orientation I M where
  toFun x := (_root_.Orientation.congr
    (LinearEquiv.ofBijective (mfderiv I I' f x).toLinearMap (hf' x))).symm (o'.toFun (f x))
  locally_const x₀ :=
    Orientation.eventually_map_tangentCoordChange_congr_symm o' (hf x₀) _ fun _ _ => rfl

end Manifold
