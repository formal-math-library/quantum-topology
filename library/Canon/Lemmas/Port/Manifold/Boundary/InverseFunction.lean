import Canon.Lemmas.Port.Manifold.InvarianceOfDomain
import Canon.Lemmas.Port.Manifold.Boundary.Sum
import Canon.Lemmas.Port.Manifold.InverseWithin
import Canon.Lemmas.Port.Manifold.Open.Submanifold
import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Injective immersions of manifolds with boundary in equal dimension

A smooth injective map of an open subset of a manifold with boundary into another of the same
dimension, with bijective differentials and taking boundary points to boundary points, is a
diffeomorphism onto an open set. A map of class `C¹` with injective differential at a point is
injective near it, at boundary points and corners too.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Port

/-- A continuously differentiable map with injective differential at a point is injective near the
point, also if the point is on the boundary or at a corner. -/
theorem exists_injOn_nhds_of_injective_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {f : M → N} {x : M}
    (hf : ContMDiffAt I J 1 f x) (hinj : Injective (mfderiv I J f x)) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  set e := extChartAt I x with he
  set e' := extChartAt J (f x) with he'
  set h := e' ∘ f ∘ e.symm with hh_def
  have hh : ContDiffWithinAt ℝ 1 h (range I) (e x) := (contMDiffAt_iff.1 hf).2
  have hd : mfderiv I J f x = fderivWithin ℝ h (range I) (e x) := by
    rw [(hf.mdifferentiableAt one_ne_zero).mfderiv]; rfl
  obtain ⟨u, hu, hu'⟩ := hh.contDiffOn le_rfl (by simp)
  have hxI : e x ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  rw [insert_eq_of_mem hxI] at hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhdsWithin_iff.1 hu
  set s := Metric.ball (e x) ε ∩ range I
  have hs : Convex ℝ s := (convex_ball _ _).inter I.convex_range
  have hsu : UniqueDiffOn ℝ s := by
    rw [show s = range I ∩ Metric.ball (e x) ε from inter_comm _ _]
    exact I.uniqueDiffOn.inter Metric.isOpen_ball
  have hxs : e x ∈ s := ⟨Metric.mem_ball_self hε, hxI⟩
  have hhs : ContDiffOn ℝ 1 h s := hu'.2.mono hεu
  have hAi : Injective (fderivWithin ℝ h s (e x)) := by
    rw [show s = range I ∩ Metric.ball (e x) ε from inter_comm _ _,
      fderivWithin_inter (Metric.ball_mem_nhds _ hε), ← hd]
    exact hinj
  set A := fderivWithin ℝ h s (e x)
  obtain ⟨K, hK, hAK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hAi)
  set C : ℝ := ((K : ℝ)⁻¹) / 2
  have hK0 : (0 : ℝ) < K := NNReal.coe_pos.2 hK
  have hC : 0 < C := by positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1
    (hhs.continuousOn_fderivWithin hsu le_rfl (e x) hxs) C hC
  set t := Metric.ball (e x) δ ∩ s
  have ht : t ∈ 𝓝[range I] (e x) := inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ))
    (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε)) self_mem_nhdsWithin)
  have hti : InjOn h t := by
    intro y hy z hz hyz
    have key := ((convex_ball (e x) δ).inter hs).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := h) (f' := fderivWithin ℝ h s) (φ := A) (C := C)
      (fun w hw => ((hhs.differentiableOn one_ne_zero w hw.2).hasFDerivWithinAt).mono
        inter_subset_right)
      (fun w hw => by
        have := hclose hw.2 (Metric.mem_ball.1 hw.1)
        rw [dist_eq_norm] at this
        exact this.le) hy hz
    rw [hyz, sub_self, zero_sub, norm_neg] at key
    have hlow := hAK.le_mul_dist (z - y) 0
    simp only [map_zero, dist_zero_right, ContinuousLinearMap.coe_coe] at hlow
    have : ‖z - y‖ ≤ 2⁻¹ * ‖z - y‖ := by
      calc ‖z - y‖ ≤ K * ‖A (z - y)‖ := hlow
        _ ≤ K * (C * ‖z - y‖) := by gcongr
        _ = 2⁻¹ * ‖z - y‖ := by simp only [C]; field_simp
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (z - y)]))).symm
  refine ⟨e ⁻¹' t ∩ (e.source ∩ f ⁻¹' e'.source), inter_mem ?_ (inter_mem
    (extChartAt_source_mem_nhds x) (hf.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds _))), fun a ha b hb hab => e.injOn ha.2.1 hb.2.1
        (hti ha.1 hb.1 ?_)⟩
  · rw [← nhdsWithin_univ x]
    exact ((continuousAt_extChartAt x).continuousWithinAt.tendsto_nhdsWithin
      (t := range I) fun y _ => mem_range_self (f := I) (chartAt H x y)).eventually ht
  · simp only [h, comp_apply, e.left_inv ha.2.1, e.left_inv hb.2.1, hab]

end Port
