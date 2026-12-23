/-
A map between manifolds with corners whose differential at a point is injective is injective
near that point.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Immersions are locally injective, boundary points included

A `C¹` map between manifolds with corners whose differential at a point `c` is injective is
injective on a neighbourhood of `c`. The source has finite dimension; the point `c` may be a
boundary point or a corner of the source, where the inverse function theorem is not at hand, and
the proof goes through the mean value inequality on the convex model domain.

## Main results

* `Manifold.exists_mem_nhdsWithin_injOn_of_injective_fderivWithin`: the statement for a map of
  normed spaces which is `C¹` within a convex set.
* `Manifold.exists_mem_nhds_injOn_of_injective_mfderiv`: the statement for manifolds.
-/

open Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace Manifold

/-- A map which is `C¹` within a convex set `s` with unique differentials, and whose differential
within `s` at a point `a` of `s` is injective, is injective on a neighbourhood of `a` within
`s`. The source has finite dimension. -/
theorem exists_mem_nhdsWithin_injOn_of_injective_fderivWithin {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {f : E → E'} {s : Set E} {a : E} (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) (ha : a ∈ s) (hf : ContDiffWithinAt ℝ 1 f s a)
    (hinj : Function.Injective (fderivWithin ℝ f s a)) : ∃ t ∈ 𝓝[s] a, InjOn f t := by
  obtain ⟨u, hu_open, hau, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem ha] at hfu
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu_open a hau
  set s' : Set E := s ∩ Metric.ball a ε with hs'
  have hs'conv : Convex ℝ s' := hs.inter (convex_ball a ε)
  have hs'u : UniqueDiffOn ℝ s' := hu.inter Metric.isOpen_ball
  have has' : a ∈ s' := ⟨ha, Metric.mem_ball_self hε⟩
  have hfs' : ContDiffOn ℝ 1 f s' := hfu.mono (inter_subset_inter_right s hεu)
  set L : E →L[ℝ] E' := fderivWithin ℝ f s a with hL
  have hL' : fderivWithin ℝ f s' a = L := fderivWithin_inter (Metric.ball_mem_nhds a hε)
  obtain ⟨K, hK, hanti⟩ := (L : E →ₗ[ℝ] E').injective_iff_antilipschitz.1 hinj
  have hder : ∀ᶠ y in 𝓝[s'] a,
      HasFDerivWithinAt (fun y => f y - L y) (fderivWithin ℝ f s' y - L) s' y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ((hfs'.differentiableOn one_ne_zero y hy).hasFDerivWithinAt).sub L.hasFDerivWithinAt
  have hcont : ContinuousWithinAt (fun y => fderivWithin ℝ f s' y - L) s' a :=
    ((hfs'.continuousOn_fderivWithin hs'u le_rfl) a has').sub continuousWithinAt_const
  have hK2 : (0 : ℝ≥0) < (2 * K)⁻¹ := inv_pos.2 (mul_pos two_pos hK)
  obtain ⟨t, ht, hlip⟩ :=
    hs'conv.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnnorm_lt hder hcont
      (2 * K)⁻¹ (by simpa [hL'] using hK2)
  refine ⟨t, ?_, fun y hy z hz hyz => ?_⟩
  · rwa [hs', nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds a hε))] at ht
  · have h1 : dist y z ≤ K * dist (L y) (L z) := by
      have := hanti.le_mul_dist y z
      simpa using this
    have h2 : dist (f y - L y) (f z - L z) ≤ ((2 * K)⁻¹ : ℝ≥0) * dist y z :=
      hlip.dist_le_mul y hy z hz
    have h3 : dist (f y - L y) (f z - L z) = dist (L y) (L z) := by
      rw [hyz, dist_sub_left]
    rw [h3] at h2
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have h4 : (K : ℝ) * (((2 * K)⁻¹ : ℝ≥0) * dist y z) = dist y z / 2 := by
      push_cast
      field_simp
    have h5 : dist y z ≤ dist y z / 2 :=
      h1.trans ((mul_le_mul_of_nonneg_left h2 hKpos.le).trans h4.le)
    have h6 : dist y z = 0 := le_antisymm (by linarith) dist_nonneg
    exact dist_eq_zero.1 h6

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E H} {I : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C]
  [ChartedSpace H C] {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]

/-- **Immersions are locally injective.** A map between manifolds with corners which is `C¹` at
a point `c` and whose differential at `c` is injective is injective on a neighbourhood of `c`.
The source has finite dimension, and `c` may be a boundary point or a corner of it. -/
theorem exists_mem_nhds_injOn_of_injective_mfderiv {x : C → F} {c : C}
    (hx : ContMDiffAt J I 1 x c) (hinj : Function.Injective (mfderiv J I x c)) :
    ∃ U ∈ 𝓝 c, InjOn x U := by
  have hmd : MDifferentiableAt J I x c := hx.mdifferentiableAt one_ne_zero
  rw [hmd.mfderiv] at hinj
  have h2 : ContDiffWithinAt ℝ 1 (writtenInExtChartAt J I c x) (range J) (extChartAt J c c) :=
    (contMDiffAt_iff.1 hx).2
  obtain ⟨t, ht, htinj⟩ := exists_mem_nhdsWithin_injOn_of_injective_fderivWithin J.convex_range
    J.uniqueDiffOn (mem_range_self _) h2 hinj
  have hφ : Tendsto (extChartAt J c) (𝓝 c) (𝓝[range J] (extChartAt J c c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (continuousAt_extChartAt c)
      (Eventually.of_forall fun c' => by
        rw [extChartAt_coe]
        exact mem_range_self _)
  refine ⟨(extChartAt J c).source ∩ extChartAt J c ⁻¹' t ∩ x ⁻¹' (extChartAt I (x c)).source,
    inter_mem (inter_mem (extChartAt_source_mem_nhds c) (hφ ht))
      (hx.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (x c))), ?_⟩
  rintro c₁ ⟨⟨hc₁, hc₁t⟩, -⟩ c₂ ⟨⟨hc₂, hc₂t⟩, -⟩ h12
  have key : ∀ c' ∈ (extChartAt J c).source,
      writtenInExtChartAt J I c x (extChartAt J c c') = extChartAt I (x c) (x c') := by
    intro c' hc'
    simp only [writtenInExtChartAt, Function.comp_apply]
    rw [(extChartAt J c).left_inv hc']
  refine (extChartAt J c).injOn hc₁ hc₂ (htinj hc₁t hc₂t ?_)
  rw [key c₁ hc₁, key c₂ hc₂, h12]

end Manifold
