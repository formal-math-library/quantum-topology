/-
A map with injective differential is injective near each point, boundary and corner points
included.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Local injectivity of immersions

For a model with corners whose range is convex, a `C¹` map with injective differential at a point
is injective on a neighbourhood of the point, boundary and corner points included.  This is what
makes a thin tube of an immersed surface embedded near each point of its core.

## Main results

* `TopologicalFour.exists_nhds_injOn_of_injective_mfderiv`: the local injectivity.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology NNReal

namespace TopologicalFour

/-- A `C¹` map on a convex set whose derivative within it at a point is injective is injective
near that point in the set. -/
theorem exists_injOn_nhdsWithin_of_injective_fderivWithin {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {C : Set E} {y₀ : E} (hy₀ : y₀ ∈ C) (hC : Convex ℝ C) (hCd : UniqueDiffOn ℝ C)
    (hg : ContDiffWithinAt ℝ 1 g C y₀) (hinj : Function.Injective (fderivWithin ℝ g C y₀)) :
    ∃ u ∈ 𝓝[C] y₀, InjOn g u := by
  obtain ⟨u, hu, -, hgu⟩ := hg.contDiffOn (m := 1) le_rfl (by simp)
  rw [insert_eq_of_mem hy₀] at hu
  obtain ⟨r, hr, hru⟩ := mem_nhdsWithin_iff.1 hu
  set L := fderivWithin ℝ g C y₀ with hL
  obtain ⟨K, hK, hKL⟩ := (L : E →ₗ[ℝ] F).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  set D := ball y₀ r ∩ C with hD
  have hDd : UniqueDiffOn ℝ D := by
    rw [hD, inter_comm]; exact hCd.inter isOpen_ball
  have hgD : ContDiffOn ℝ 1 g D := hgu.mono hru
  have hy₀D : y₀ ∈ D := ⟨mem_ball_self hr, hy₀⟩
  have hLD : fderivWithin ℝ g D y₀ = L := by
    rw [hD, inter_comm, fderivWithin_inter (ball_mem_nhds y₀ hr)]
  have hcont : ContinuousWithinAt (fderivWithin ℝ g D) D y₀ :=
    hgD.continuousOn_fderivWithin hDd le_rfl y₀ hy₀D
  have hε : (0 : ℝ) < 1 / (2 * K) := by positivity
  obtain ⟨δ, hδ, hδL⟩ := Metric.continuousWithinAt_iff.1 hcont _ hε
  refine ⟨ball y₀ (min r δ) ∩ C, inter_mem (mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds y₀ (lt_min hr hδ))) self_mem_nhdsWithin, fun x hx y hy hxy => ?_⟩
  have hsub : ball y₀ (min r δ) ∩ C ⊆ D := fun z hz =>
    ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
  have hderiv : ∀ z ∈ ball y₀ (min r δ) ∩ C,
      HasFDerivWithinAt g (fderivWithin ℝ g D z) (ball y₀ (min r δ) ∩ C) z := fun z hz =>
    ((hgD.differentiableOn (by simp)) z (hsub hz)).hasFDerivWithinAt.mono hsub
  have hbound : ∀ z ∈ ball y₀ (min r δ) ∩ C, ‖fderivWithin ℝ g D z - L‖ ≤ 1 / (2 * K) :=
    fun z hz => by
      have h := hδL (hsub hz) ((mem_ball.1 hz.1).trans_le (min_le_right _ _))
      rw [hLD, dist_eq_norm] at h
      exact h.le
  have key := ((convex_ball y₀ (min r δ)).inter hC).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hderiv hbound hx hy
  rw [hxy, sub_self, zero_sub, norm_neg] at key
  have hlow : ‖y - x‖ ≤ K * ‖L (y - x)‖ := by
    simpa using hKL.le_mul_norm (map_zero L) (y - x)
  have h1 : ‖y - x‖ ≤ 1 / 2 * ‖y - x‖ := by
    refine hlow.trans ((mul_le_mul_of_nonneg_left key K.coe_nonneg).trans_eq ?_)
    have hK0 : (K : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hK)
    field_simp
  have h2 : ‖y - x‖ = 0 := by linarith [norm_nonneg (y - x)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h2)).symm

/-- **Immersions are locally injective**, at boundary and corner points too. -/
theorem exists_nhds_injOn_of_injective_mfderiv {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {f : N → M} {p : N}
    (hf : ContMDiffAt I J 1 f p) (hinj : Function.Injective (mfderiv I J f p)) :
    ∃ U ∈ 𝓝 p, InjOn f U := by
  have hd : MDifferentiableAt I J f p := hf.mdifferentiableAt one_ne_zero
  rw [hd.mfderiv] at hinj
  have hy₀ : extChartAt I p p ∈ range I := mem_range_self _
  obtain ⟨u, hu, hinju⟩ := exists_injOn_nhdsWithin_of_injective_fderivWithin hy₀
    I.convex_range I.uniqueDiffOn (contMDiffAt_iff.1 hf).2 hinj
  have hev : ∀ᶠ q in 𝓝 p, extChartAt I p q ∈ u := by
    have h : Tendsto (extChartAt I p) (𝓝 p) (𝓝[range I] extChartAt I p p) := by
      rw [← map_extChartAt_nhds]
      exact tendsto_map
    exact h hu
  refine ⟨_, inter_mem hev (extChartAt_source_mem_nhds (I := I) p), ?_⟩
  intro x hx y hy hxy
  refine (extChartAt I p).injOn hx.2 hy.2 (hinju hx.1 hy.1 ?_)
  simp only [Function.comp_apply]
  rw [(extChartAt I p).left_inv hx.2, (extChartAt I p).left_inv hy.2, hxy]

end TopologicalFour
