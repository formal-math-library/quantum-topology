/-
First lemmas: widening a flat strip of a family of bands.
-/
import Canon.Skein.Module
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Widening a flat strip of a family of bands: first lemmas

## Main results

* `Skein.contMDiffAt_invFunOn`: a local diffeomorphism which is injective on an open set `V` has
  the smooth inverse `Function.invFunOn f V` on the image of `V`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section LocalInverse

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- A map which is injective on an open set `V` and a local diffeomorphism at a point `x` of `V`
has a smooth inverse near `f x`: the inverse `Function.invFunOn f V` of `f` on `V` is smooth at
`f x`. -/
theorem contMDiffAt_invFunOn [Nonempty N] {n : WithTop ℕ∞} {f : N → M} {V : Set N}
    (hV : IsOpen V) (hinj : InjOn f V) {x : N} (hx : x ∈ V)
    (hf : IsLocalDiffeomorphAt J I n f x) : ContMDiffAt I J n (Function.invFunOn f V) (f x) := by
  have hc : ContinuousAt hf.localInverse (f x) := hf.localInverse_contMDiffAt.continuousAt
  have hx' : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.preimage_mem_nhds (by rw [hx']; exact hV.mem_nhds hx)] with y hy1 hy2
  have h2 : f (hf.localInverse y) = y := hf.localInverse_right_inv hy1
  calc Function.invFunOn f V y = Function.invFunOn f V (f (hf.localInverse y)) := by rw [h2]
    _ = hf.localInverse y := hinj.leftInvOn_invFunOn hy2

end LocalInverse

end Skein
