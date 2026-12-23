import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smoothness of maps into and out of the disc

The inclusion of the smooth disc in the plane is smooth, and a map into the disc is smooth when
its composite with the inclusion is.

## Main results

* `Canon.SmoothDisc.contMDiff_val`
* `Canon.SmoothDisc.contMDiff_of_val`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SmoothDisc

/-- The inclusion of the disc in the plane is smooth. -/
lemma contMDiff_val : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ val := fun z => by
  have hw := chartFun_mem (mem_chartDomain_chartIndex z)
  refine contMDiffAt_iff.2 ⟨continuous_val.continuousAt, ?_⟩
  rw [coe_extChartAt (mem_chartDomain_chartIndex z)]
  refine (contDiffAt_chartInv (n := ∞) hw).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_chartImage _).mem_nhds hw),
      self_mem_nhdsWithin] with u hu₁ hu
    rw [range_modelWithCornersEuclideanHalfSpace] at hu
    exact chart_symm_val hu₁ hu
  · exact chart_symm_val hw (chartFun_nonneg (mem_chartDomain_chartIndex z))

/-- A map into the disc is smooth when it is smooth as a map into the plane. -/
lemma contMDiff_of_val {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {n : ℕ∞ω}
    {f : N → SmoothDisc} (h : ContMDiff J (𝓡 2) n (val ∘ f)) : ContMDiff J (𝓡∂ 2) n f := fun x => by
  have hc := continuousAt_of_plane (h x).continuousAt
  refine contMDiffAt_iff_target.2 ⟨hc, ?_⟩
  exact ((contDiffAt_chartFun (mem_chartDomain_chartIndex (f x))).contMDiffAt.comp x
    (h x)).congr_of_eventuallyEq (eventually_extChartAt_comp hc)

end Canon.SmoothDisc
