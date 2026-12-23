/-
The two sides of a hypersurface.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The two sides of a hypersurface

A function that is locally constant off a hypersurface, such as a curve in the plane, has one value
on each side of it.

## Main results

* `PlaneTangle.exists_side`: the value where an equation of the hypersurface is positive.
* `PlaneTangle.exists_eventually_side`: the value on the side to which vectors point.
* `PlaneTangle.exists_fderiv_eq_smul`: functions that are positive on the same side.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace PlaneTangle

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {h : E → K} {G : E → ℝ}
  {q v : E}

/-- A function that is locally constant off `S` is constant on convex sets that do not meet `S`. -/
theorem eq_of_convex (hh : ∀ z ∉ S, ∀ᶠ z' in 𝓝 z, h z' = h z) {C : Set E} (hC : Convex ℝ C)
    (hCS : ∀ z ∈ C, z ∉ S) {z z' : E} (hz : z ∈ C) (hz' : z' ∈ C) : h z = h z' := by
  let _ : TopologicalSpace K := ⊥
  have _ : DiscreteTopology K := ⟨rfl⟩
  refine hC.isPreconnected.constant (f := h) (fun x hx => ?_) hz hz'
  exact tendsto_nhds_of_eventually_eq (nhdsWithin_le_nhds (hh x (hCS x hx)))

/-- **One side of a hypersurface.**  Where `S` is the set of zeros of a function `G` which grows in
the direction `v`, a function that is locally constant off `S` has one value where `G` is
positive. -/
theorem exists_side (hh : ∀ z ∉ S, ∀ᶠ z' in 𝓝 z, h z' = h z) (hG : ContDiff ℝ ∞ G)
    (hq : G q = 0) (hv : 0 < fderiv ℝ G q v) (hS : ∀ᶠ z in 𝓝 q, z ∈ S ↔ G z = 0) :
    ∃ κ, ∀ᶠ z in 𝓝 q, 0 < G z → h z = κ := by
  have h1 : ∀ᶠ z in 𝓝 q, 0 < fderiv ℝ G z v :=
    ((hG.continuous_fderiv (by simp)).clm_apply
      continuous_const).continuousAt.eventually_const_lt hv
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hS.and h1)
  -- along the direction `v` the function grows
  have hmono : ∀ z : E, ∀ t : ℝ, (∀ s ∈ Icc 0 t, z + s • v ∈ ball q r) →
      StrictMonoOn (fun s : ℝ => G (z + s • v)) (Icc 0 t) := fun z t ht => by
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => G (z + s • v)) (fderiv ℝ G (z + s • v) v) s :=
      fun s => by
        have h2 : HasDerivAt (fun s : ℝ => z + s • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add z
        exact (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h2
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt).continuousOn fun s hs => ?_
    rw [(hd s).deriv]
    exact (hB _ (ht s (interior_subset hs))).2
  set t : ℝ := r / (2 * (‖v‖ + 1)) with ht
  have ht0 : 0 < t := by positivity
  have htv : ∀ s ∈ Icc 0 t, ‖s • v‖ < r / 2 := fun s hs => by
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖v‖ ≤ t * ‖v‖ := by gcongr; exact hs.2
      _ < t * (‖v‖ + 1) := by gcongr; linarith
      _ = r / 2 := by rw [ht]; field_simp
  have hin : ∀ z ∈ ball q (r / 2), ∀ s ∈ Icc 0 t, z + s • v ∈ ball q r := fun z hz s hs => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [add_sub_right_comm]
    linarith [norm_add_le (z - q) (s • v), htv s hs]
  have hp : 0 < G (q + t • v) := by
    have := hmono q t (hin q (mem_ball_self (by positivity))) ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
    simpa [hq] using this
  obtain ⟨ρ, hρ, hρB⟩ := Metric.eventually_nhds_iff_ball.1
    ((hG.continuous.continuousAt.eventually_const_lt hp).and
      (isOpen_ball.mem_nhds (hin q (mem_ball_self (by positivity)) t ⟨ht0.le, le_rfl⟩)))
  refine ⟨h (q + t • v), Metric.eventually_nhds_iff_ball.2 ⟨min ρ (r / 2), by positivity,
    fun z hz hGz => ?_⟩⟩
  have hz1 : z ∈ ball q (r / 2) := ball_subset_ball (min_le_right _ _) hz
  have hS' : ∀ z ∈ ball q r, 0 < G z → z ∉ S := fun z hz h hzS => h.ne' ((hB z hz).1.1 hzS)
  have hseg : Convex ℝ ((fun s : ℝ => z + s • v) '' Icc 0 t) := by
    have := (convex_Icc (0 : ℝ) t).is_linear_image (f := fun s : ℝ => s • v)
      ⟨fun a b => add_smul a b v, fun (a b : ℝ) => smul_assoc a b v⟩
    have h2 := this.translate z
    rwa [image_image] at h2
  refine (eq_of_convex hh hseg ?_ ⟨0, ⟨le_rfl, ht0.le⟩, by simp⟩ ⟨t, ⟨ht0.le, le_rfl⟩, rfl⟩).trans
    (eq_of_convex hh (convex_ball (q + t • v) ρ) (fun w hw => hS' w (hρB w hw).2 (hρB w hw).1) ?_
      (mem_ball_self hρ))
  · rintro _ ⟨s, hs, rfl⟩
    refine hS' _ (hin z hz1 s hs) (hGz.trans_le ?_)
    have := (hmono z t (hin z hz1)).monotoneOn ⟨le_rfl, ht0.le⟩ hs hs.1
    simpa using this
  · rw [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]
    exact (mem_ball.1 hz).trans_le (min_le_left _ _)

theorem tendsto_add_smul (q v : E) : Tendsto (fun ε : ℝ => q + ε • v) (𝓝[>] 0) (𝓝 q) := by
  have h : Continuous fun ε : ℝ => q + ε • v := by fun_prop
  exact (h.tendsto' 0 q (by simp)).mono_left nhdsWithin_le_nhds

/-- A function is positive right after a zero in each direction in which it grows. -/
theorem eventually_pos (hG : DifferentiableAt ℝ G q) (hq : G q = 0) (hv : 0 < fderiv ℝ G q v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < G (q + ε • v) := by
  have h1 : HasDerivAt (fun ε : ℝ => q + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h2 : HasDerivAt (fun ε : ℝ => G (q + ε • v)) (fderiv ℝ G q v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h1
    rw [zero_smul, add_zero]
    exact hG.hasFDerivAt
  filter_upwards [h2.tendsto_slope_zero_right.eventually_const_lt hv, self_mem_nhdsWithin]
    with ε h3 hε
  simp only [zero_add, zero_smul, add_zero, hq, sub_zero, smul_eq_mul] at h3
  exact (pos_iff_pos_of_mul_pos h3).1 (inv_pos.2 hε)

/-- **The side to which vectors point.**  The function `h` has one value right beside the points of
the hypersurface `S` near `q`, in all directions in which an equation of `S` grows. -/
theorem exists_eventually_side (hh : ∀ z ∉ S, ∀ᶠ z' in 𝓝 z, h z' = h z) (hG : ContDiff ℝ ∞ G)
    (hq : G q = 0) (hv : 0 < fderiv ℝ G q v) (hS : ∀ᶠ z in 𝓝 q, z ∈ S ↔ G z = 0) :
    ∃ κ, ∀ᶠ z in 𝓝[S] q, ∀ μ, 0 < fderiv ℝ G z μ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), h (z + ε • μ) = κ := by
  obtain ⟨κ, hκ⟩ := exists_side hh hG hq hv hS
  refine ⟨κ, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hκ.eventually_nhds, nhdsWithin_le_nhds hS,
    self_mem_nhdsWithin] with z h1 h2 hz μ h3
  filter_upwards [(tendsto_add_smul z μ).eventually h1,
    eventually_pos (hG.differentiable (by simp) z) (h2.1 hz) h3] with ε h4 h5 using h4 h5

/-- Two functions that are positive on the same side of a hypersurface grow in the same
directions. -/
theorem exists_fderiv_eq_smul {G' : E → ℝ} (hG : DifferentiableAt ℝ G q)
    (hG' : DifferentiableAt ℝ G' q) (h0 : G q = 0) (h0' : G' q = 0) (hd : fderiv ℝ G q ≠ 0)
    (hd' : fderiv ℝ G' q ≠ 0) (h : ∀ᶠ z in 𝓝 q, 0 < G z → 0 < G' z) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ G' q = c • fderiv ℝ G q := by
  obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ G q := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L, L = fderiv ℝ G' q := ⟨_, rfl⟩
  have key : ∀ v, 0 < L v → 0 ≤ L' v := by
    intro v hv
    by_contra! hv'
    have h1 := eventually_pos (G := fun z => -G' z) (v := v) hG'.neg (by rw [h0', neg_zero]) (by
      rw [fderiv_fun_neg, ← hL']
      exact neg_pos.2 hv')
    obtain ⟨ε, h2, h3, h4⟩ := (h1.and ((eventually_pos hG h0 (hL ▸ hv)).and
      ((tendsto_add_smul q v).eventually h))).exists
    exact (neg_pos.1 h2).not_gt (h4 h3)
  rw [← hL] at hd ⊢
  rw [← hL'] at hd' ⊢
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hd
  obtain ⟨w, hw⟩ : ∃ w, L w = 1 := ⟨(L u)⁻¹ • u, by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (by simpa using hu)]⟩
  have h1 : ∀ v, L' v = L' w * L v := by
    intro v
    have h2 : ∀ t : ℝ, 0 ≤ L' w + t * L' (v - L v • w) := fun t => by
      have := key (w + t • (v - L v • w)) (by simp [hw])
      simpa using this
    have h3 : L' (v - L v • w) = 0 := by
      by_contra h3
      have := h2 (-(L' w + 1) / L' (v - L v • w))
      rw [div_mul_cancel₀ _ h3] at this
      linarith
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h3
    rw [h3, mul_comm]
  refine ⟨L' w, (key w (by rw [hw]; exact one_pos)).lt_of_ne fun h2 => hd' ?_,
    ContinuousLinearMap.ext h1⟩
  ext v
  rw [h1, ← h2, zero_mul]
  rfl

end PlaneTangle
