/-
End charts: a flat chart along the first part of an arc that leaves a marked point.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.MarkedSurface.EndCount
import Canon.Lemmas.MarkedSurface.SphereCharts

/-!
# End charts of an arc at a marked point

Let `γ` be a path on `[0, 1]` whose image is a curve diagram, injective except that its two ends
may coincide, and which starts at a marked point.  In a chart at the marked point the diagram is
a star of rays, and the first part of the path runs along one of the rays.  Rotating this ray to
the positive real axis and removing the other rays gives a chart in which the diagram is the
real axis and the path runs to the right, away from the origin, which corresponds to the marked
point although the marked point is not in the domain of the chart.

* `MarkedSurface.IsEndChart γ e τ`: the chart `e` is an end chart of `γ` at its start, covering
  exactly the part of the path over `(0, τ)`.
* `MarkedSurface.exists_isEndChart`: end charts exist.
-/

open Set Topology Filter Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The inverse of `upperChart` on the open upper half-plane. -/
theorem upperChart_symm_apply {w : ℂ} (hw : 0 < w.im) :
    upperChart.symm w = ⟨w, le_of_lt hw⟩ :=
  dif_pos (le_of_lt hw : 0 ≤ w.im)

/-- A positive multiple of a direction of a star of unit vectors is on no other ray of the
star. -/
theorem notMem_star_erase [DecidableEq ℂ] {dirs : Finset ℂ} (hdirs : ∀ u ∈ dirs, ‖u‖ = 1) {u : ℂ}
    (hu : u ∈ dirs) {t : ℝ} (ht : 0 < t) : (t : ℂ) * u ∉ star (dirs.erase u) := by
  rintro ⟨v, hv, s, hs, hsv⟩
  have hvu : v ≠ u := Finset.ne_of_mem_erase hv
  have hnorm : t = s := by
    have h1 : ‖(t : ℂ) * u‖ = ‖(s : ℂ) * v‖ := by rw [hsv]
    rw [norm_mul, norm_mul, hdirs u hu, hdirs v (Finset.mem_of_mem_erase hv), mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hs]
      at h1
    exact h1
  apply hvu
  have h2 : (t : ℂ) * u = (t : ℂ) * v := by rw [hsv, hnorm]
  exact (mul_left_cancel₀ (by exact_mod_cast ht.ne') h2).symm

/-- A chart near the start of a path that leaves a marked point of its curve diagram: the
diagram is a star in the chart, the first part of the path lies in the domain of the chart off
the origin, and the origin of the chart corresponds to the marked point. -/
theorem exists_star_chart_of_marked {M : Set S} {γ : ℝ → S}
    (hγ : IsCurveDiagram M (γ '' Icc 0 1)) (hγc : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ γ 0) (h0 : γ 0 ∈ M) :
    ∃ (e : OpenPartialHomeomorph S ℂ) (dirs : Finset ℂ) (ε : ℝ),
      (∀ u ∈ dirs, ‖u‖ = 1) ∧
      (∀ q ∈ e.source, (q ∈ γ '' Icc 0 1 ↔ e q ∈ star dirs)) ∧
      (∀ N ∈ 𝓝 (γ 0), ∃ r > 0, ∀ z ∈ e.target, ‖z‖ < r → e.symm z ∈ N) ∧
      0 < ε ∧ ε < 1 ∧ (∀ t ∈ Ioc 0 ε, γ t ∈ e.source ∧ e (γ t) ≠ 0) ∧
      Tendsto (fun t => e (γ t)) (𝓝[>] 0) (𝓝 0) := by
  have hp : γ 0 ∈ γ '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨dirs, -, hdirs, hcase⟩ := hγ.marked (γ 0) hp h0
  have hγ0 : ContinuousWithinAt γ (Icc 0 1) 0 := hγc 0 ⟨le_rfl, zero_le_one⟩
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self)
  -- small parameters stay in a neighbourhood of the marked point
  have hsmall : ∀ O : Set S, IsOpen O → γ 0 ∈ O →
      ∃ ε, 0 < ε ∧ ε < 1 ∧ ∀ t ∈ Icc 0 ε, γ t ∈ O := by
    intro O hO hpO
    have h1 : γ ⁻¹' O ∈ 𝓝[Icc 0 1] (0 : ℝ) := hγ0 (hO.mem_nhds hpO)
    obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun t ht => hδO ⟨?_, ht.1, ?_⟩⟩
    · rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
    · exact (ht.2.trans (min_le_right _ _)).trans (by norm_num)
  rcases hcase with ⟨e, hpe, hp0, hK⟩ | ⟨him, e, hpe, hp0, hK⟩
  · -- a planar chart at the marked point
    have hK' := (image_inter_source_eq_iff e).1 hK
    obtain ⟨ε, hε, hε1, hεsrc⟩ := hsmall e.source e.open_source hpe
    refine ⟨e, dirs, ε, hdirs, hK', ?_, hε, hε1, ?_, ?_⟩
    · intro N hN
      have h0t : (0 : ℂ) ∈ e.target := hp0 ▸ e.map_source hpe
      have h1 : e.symm 0 = γ 0 := by rw [← hp0, e.left_inv hpe]
      have h2 : e.symm ⁻¹' N ∈ 𝓝 (0 : ℂ) := (e.continuousAt_symm h0t) (h1 ▸ hN)
      obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 h2
      exact ⟨r, hr, fun z _ hz => hrN (by rwa [mem_ball, dist_zero_right])⟩
    · intro t ht
      have hts := hεsrc t ⟨ht.1.le, ht.2⟩
      exact ⟨hts, fun h => hne t ⟨ht.1, ht.2.trans_lt hε1⟩ (e.injOn hts hpe (h.trans hp0.symm))⟩
    · have h1 : ContinuousWithinAt (fun t => e (γ t)) (Icc 0 1) 0 :=
        (e.continuousAt hpe).comp_continuousWithinAt hγ0
      have h2 : Tendsto (fun t => e (γ t)) (𝓝[Icc 0 1] 0) (𝓝 (e (γ 0))) := h1
      rw [hp0] at h2
      exact h2.mono_left hle
  · -- a half-planar chart at the marked point: the open upper half of it
    have hK' := (image_inter_source_eq_iff e).1 hK
    obtain ⟨ε, hε, hε1, hεsrc⟩ := hsmall e.source e.open_source hpe
    have hpos : ∀ t ∈ Ioc 0 ε, 0 < ((e (γ t) : halfPlane) : ℂ).im := by
      intro t ht
      have htK : γ t ∈ γ '' Icc 0 1 := ⟨t, ⟨ht.1.le, ht.2.trans hε1.le⟩, rfl⟩
      obtain ⟨u, hu, s, hs, hsu⟩ := exists_pos_mul_of_mem_star_chart e hpe hp0 hK' htK
        (hεsrc t ⟨ht.1.le, ht.2⟩) (hne t ⟨ht.1, ht.2.trans_lt hε1⟩)
      rw [hsu, Complex.im_ofReal_mul]
      exact mul_pos hs (him u hu)
    refine ⟨e.trans upperChart, dirs, ε, hdirs, fun q hq => hK' q hq.1, ?_, hε, hε1, ?_, ?_⟩
    · intro N hN
      obtain ⟨r, hr, hrN⟩ := exists_pos_forall_symm_mem e hpe hp0 hN
      refine ⟨r, hr, fun z hz hzr => ?_⟩
      have hz' : 0 < z.im := hz.1
      have h1 : (e.trans upperChart).symm z = e.symm ⟨z, le_of_lt hz'⟩ :=
        congrArg e.symm (upperChart_symm_apply hz')
      rw [h1]
      exact (hrN ⟨z, le_of_lt hz'⟩ hzr).2.1
    · intro t ht
      refine ⟨⟨hεsrc t ⟨ht.1.le, ht.2⟩, hpos t ht⟩, fun h => ?_⟩
      have h1 : ((e (γ t) : halfPlane) : ℂ) = 0 := h
      have h2 := hpos t ht
      rw [h1, Complex.zero_im] at h2
      exact lt_irrefl _ h2
    · have h1 : ContinuousWithinAt (fun t => ((e (γ t) : halfPlane) : ℂ)) (Icc 0 1) 0 :=
        (continuous_subtype_val.continuousAt.comp (e.continuousAt hpe)).comp_continuousWithinAt
          hγ0
      have h2 : Tendsto (fun t => ((e (γ t) : halfPlane) : ℂ)) (𝓝[Icc 0 1] 0)
          (𝓝 ((e (γ 0) : halfPlane) : ℂ)) := h1
      rw [hp0] at h2
      exact h2.mono_left hle

/-- The chart `e` is an *end chart* of the path `γ` at its start: it carries the image of `γ`
on `[0, 1]` to the real axis, its domain meets the image in the connected piece over `(0, τ)`,
along which the path runs to the right in the chart, and the start `γ 0`, which is not in the
domain, corresponds to the origin: the chart tends to `0` along the path, `0` is not in the
target, and the points of the domain with small coordinates are close to `γ 0`. -/
structure IsEndChart (γ : ℝ → S) (e : OpenPartialHomeomorph S ℂ) (τ : ℝ) : Prop where
  /-- The parameter `τ` is positive. -/
  pos : 0 < τ
  /-- The parameter `τ` is less than `1`. -/
  lt_one : τ < 1
  /-- The chart carries the image of the path to the real axis. -/
  flat : e '' (γ '' Icc 0 1 ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target
  /-- The part of the image of the path in the domain of the chart is connected. -/
  isPreconnected : IsPreconnected (γ '' Icc 0 1 ∩ e.source)
  /-- The path is in the domain of the chart exactly over `(0, τ)`. -/
  mem_source_iff : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source ↔ 0 < t ∧ t < τ
  /-- The path runs to the right in the chart. -/
  strictMonoOn : StrictMonoOn (fun t : ℝ => (e (γ t)).re) (Ioo 0 τ)
  /-- The chart tends to the origin along the path at its start. -/
  tendsto : Tendsto (fun t : ℝ => e (γ t)) (𝓝[>] 0) (𝓝 0)
  /-- The origin is not in the target of the chart. -/
  zero_notMem : (0 : ℂ) ∉ e.target
  /-- The points of the domain with small coordinates are close to the start of the path. -/
  symm_mem : ∀ N ∈ 𝓝 (γ 0), ∃ r > 0, ∀ z ∈ e.target, ‖z‖ < r → e.symm z ∈ N

/-- A path on `[0, 1]` whose image is a curve diagram, injective except that its two ends may
coincide, and which starts at a marked point, has an end chart at its start. -/
theorem exists_isEndChart {M : Set S} {γ : ℝ → S} (hγ : IsCurveDiagram M (γ '' Icc 0 1))
    (hγc : ContinuousOn γ (Icc 0 1))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (h0 : γ 0 ∈ M) : ∃ e τ, IsEndChart γ e τ := by
  classical
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ γ 0 := fun t ht h => by
    rcases hinj t ⟨ht.1.le, ht.2.le⟩ 0 ⟨le_rfl, zero_le_one⟩ h with h | h | h
    · exact ht.1.ne' h
    · exact ht.1.ne' h.1
    · exact ht.2.ne h.1
  obtain ⟨e, dirs, ε, hdirs, hK, hlim, hε, hε1, hsrc, htend⟩ :=
    exists_star_chart_of_marked hγ hγc hne h0
  have hdirs0 : ∀ u ∈ dirs, u ≠ 0 := fun u hu h => by
    have := hdirs u hu
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hIK : ∀ t ∈ Ioc 0 ε, γ t ∈ γ '' Icc 0 1 := fun t ht =>
    ⟨t, ⟨ht.1.le, ht.2.trans hε1.le⟩, rfl⟩
  -- the distance to the origin in the chart
  set x : ℝ → ℝ := fun t => ‖e (γ t)‖ with hx
  have hxpos : ∀ t ∈ Ioc 0 ε, 0 < x t := fun t ht => norm_pos_iff.2 (hsrc t ht).2
  have hwc : ContinuousOn (fun t => e (γ t)) (Ioc 0 ε) :=
    e.continuousOn.comp (hγc.mono fun t ht => ⟨ht.1.le, ht.2.trans hε1.le⟩)
      fun t ht => (hsrc t ht).1
  have hxc : ContinuousOn x (Ioc 0 ε) := hwc.norm
  -- the first part of the path runs along one ray
  obtain ⟨u₀, hu₀, hray⟩ : ∃ u₀ ∈ dirs, ∀ t ∈ Ioc 0 ε, e (γ t) = (x t : ℂ) * u₀ := by
    have hmem : ∀ t ∈ Ioc 0 ε, e (γ t) / (x t : ℂ) ∈ (dirs : Set ℂ) ∧
        e (γ t) = (x t : ℂ) * (e (γ t) / (x t : ℂ)) := by
      intro t ht
      obtain ⟨u, hu, s, hs, hsu⟩ := (hK (γ t) (hsrc t ht).1).1 (hIK t ht)
      have hs0 : 0 < s := lt_of_le_of_ne hs fun h => (hsrc t ht).2 (by rw [hsu, ← h]; simp)
      have h1 : e (γ t) / (x t : ℂ) = u := by
        rw [hx]
        simp only
        rw [hsu]
        exact div_norm_of_pos_mul (hdirs u hu) hs0
      refine ⟨h1 ▸ hu, ?_⟩
      rw [mul_div_cancel₀]
      exact_mod_cast (hxpos t ht).ne'
    have hcont : ContinuousOn (fun t => e (γ t) / (x t : ℂ)) (Ioc 0 ε) :=
      hwc.div (Complex.continuous_ofReal.comp_continuousOn hxc)
        fun t ht => by exact_mod_cast (hxpos t ht).ne'
    have hconst : ∀ t ∈ Ioc 0 ε, e (γ t) / (x t : ℂ) = e (γ ε) / (x ε : ℂ) := fun t ht =>
      isPreconnected_Ioc.constant_of_mapsTo dirs.finite_toSet.isDiscrete hcont
        (fun t ht => (hmem t ht).1) ht ⟨hε, le_rfl⟩
    refine ⟨e (γ ε) / (x ε : ℂ), (hmem ε ⟨hε, le_rfl⟩).1, fun t ht => ?_⟩
    rw [← hconst t ht]
    exact (hmem t ht).2
  have hu₀1 : ‖u₀‖ = 1 := hdirs u₀ hu₀
  have hu₀0 : u₀ ≠ 0 := hdirs0 u₀ hu₀
  have hrot : ∀ s : ℝ, u₀⁻¹ * ((s : ℂ) * u₀) = (s : ℂ) := fun s => by
    rw [mul_comm (s : ℂ) u₀, inv_mul_cancel_left₀ hu₀0]
  -- the distance to the origin increases along the path
  have hxinj : InjOn x (Ioc 0 ε) := by
    intro s hs t ht hst
    have h1 : e (γ s) = e (γ t) := by rw [hray s hs, hray t ht, hst]
    have h2 : γ s = γ t := e.injOn (hsrc s hs).1 (hsrc t ht).1 h1
    rcases hinj s ⟨hs.1.le, hs.2.trans hε1.le⟩ t ⟨ht.1.le, ht.2.trans hε1.le⟩ h2 with h | h | h
    · exact h
    · exact absurd h.1 hs.1.ne'
    · exact absurd h.2 ht.1.ne'
  have hx0 : Tendsto x (𝓝[>] 0) (𝓝 0) := by simpa using htend.norm
  have hxmono : StrictMonoOn x (Ioc 0 ε) := by
    intro s hs t ht hst
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), x r < x t := hx0.eventually (gt_mem_nhds (hxpos t ht))
    obtain ⟨r, hr1, hr2⟩ := (hev.and (Ioo_mem_nhdsGT hs.1)).exists
    have hrt : r ≤ t := hr2.2.le.trans hst.le
    have hsub : Icc r t ⊆ Ioc 0 ε := fun v hv => ⟨hr2.1.trans_le hv.1, hv.2.trans ht.2⟩
    rcases (hxc.mono hsub).strictMonoOn_of_injOn_Icc' hrt (hxinj.mono hsub) with h | h
    · exact h ⟨hr2.2.le, hst.le⟩ ⟨hrt, le_rfl⟩ hst
    · exact absurd (h ⟨le_rfl, hrt⟩ ⟨hrt, le_rfl⟩ (hr2.2.trans hst)) (not_lt.2 hr1.le)
  have hεI : ε ∈ Ioc 0 ε := ⟨hε, le_rfl⟩
  have hsub : Ioo 0 ε ⊆ Ioc 0 ε := Ioo_subset_Ioc_self
  -- the chart: rotate the ray to the positive real axis and remove the other rays
  set V : Set ℂ := {w : ℂ | ‖w‖ < x ε ∧ 0 < (u₀⁻¹ * w).re} \ star (dirs.erase u₀) with hV
  have hVo : IsOpen V :=
    ((isOpen_lt continuous_norm continuous_const).and
      (isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_const.mul continuous_id)))).sdiff
      (isClosed_star_of_ne_zero fun v hv => hdirs0 v (Finset.mem_of_mem_erase hv))
  have hrayV : ∀ t ∈ Ioo 0 ε, e (γ t) ∈ V := by
    intro t ht
    rw [hray t (hsub ht)]
    refine ⟨⟨?_, ?_⟩, notMem_star_erase hdirs hu₀ (hxpos t (hsub ht))⟩
    · rw [norm_mul, hu₀1, mul_one, Complex.norm_real, Real.norm_of_nonneg (hxpos t (hsub ht)).le]
      exact hxmono (hsub ht) hεI ht.2
    · rw [hrot, Complex.ofReal_re]
      exact hxpos t (hsub ht)
  -- a point of `V` on the star is a point of the path
  have hVstar : ∀ w ∈ V, w ∈ star dirs → ∃ t ∈ Ioo 0 ε, w = e (γ t) := by
    rintro w ⟨⟨hw1, hw2⟩, hw3⟩ ⟨u, hu, s, hs, rfl⟩
    have huu : u = u₀ := by
      by_contra huu
      exact hw3 ⟨u, Finset.mem_erase.2 ⟨huu, hu⟩, s, hs, rfl⟩
    subst huu
    rw [norm_mul, hu₀1, mul_one, Complex.norm_real, Real.norm_of_nonneg hs] at hw1
    rw [hrot, Complex.ofReal_re] at hw2
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), x r < s := hx0.eventually (gt_mem_nhds hw2)
    obtain ⟨r, hr1, hr2⟩ := (hev.and (Ioo_mem_nhdsGT hε)).exists
    have hsubr : Icc r ε ⊆ Ioc 0 ε := fun v hv => ⟨hr2.1.trans_le hv.1, hv.2⟩
    obtain ⟨t, ht, hts⟩ := intermediate_value_Ioo hr2.2.le (hxc.mono hsubr) ⟨hr1, hw1⟩
    refine ⟨t, ⟨hr2.1.trans ht.1, ht.2⟩, ?_⟩
    rw [hray t ⟨hr2.1.trans ht.1, ht.2.le⟩, hts]
  -- a point of `V` on the rotated real axis is on the star
  have hVim : ∀ w ∈ V, (u₀⁻¹ * w).im = 0 → w ∈ star dirs := by
    rintro w ⟨⟨-, hw2⟩, -⟩ him
    refine ⟨u₀, hu₀, (u₀⁻¹ * w).re, hw2.le, ?_⟩
    have h1 : (((u₀⁻¹ * w).re : ℝ) : ℂ) = u₀⁻¹ * w := Complex.ext (by simp) (by simp [him])
    rw [h1, mul_comm, mul_inv_cancel_left₀ hu₀0]
  let φ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ u₀⁻¹ (inv_ne_zero hu₀0)
  let e' : OpenPartialHomeomorph S ℂ :=
    (e.trans (OpenPartialHomeomorph.ofSet V hVo)).transHomeomorph φ
  have he'src : ∀ q, q ∈ e'.source ↔ q ∈ e.source ∧ e q ∈ V := fun q => Iff.rfl
  have he'app : ∀ q, e' q = u₀⁻¹ * e q := fun q => rfl
  have he'tar : ∀ z, z ∈ e'.target → u₀ * z ∈ e.target ∧ u₀ * z ∈ V := by
    intro z hz
    have h1 : φ.symm z ∈ (e.trans (OpenPartialHomeomorph.ofSet V hVo)).target := hz
    have h2 : φ.symm z = u₀ * z := by
      change (u₀⁻¹)⁻¹ * z = u₀ * z
      rw [inv_inv]
    rw [h2, OpenPartialHomeomorph.trans_target] at h1
    exact ⟨h1.2, h1.1⟩
  have he'symm : ∀ z, e'.symm z = e.symm (u₀ * z) := by
    intro z
    change e.symm ((u₀⁻¹)⁻¹ * z) = e.symm (u₀ * z)
    rw [inv_inv]
  have hKsrc : γ '' Icc 0 1 ∩ e'.source = γ '' Ioo 0 ε := by
    ext q
    constructor
    · rintro ⟨hqK, hq⟩
      obtain ⟨hqs, hqV⟩ := (he'src q).1 hq
      obtain ⟨t, ht, hwt⟩ := hVstar _ hqV ((hK q hqs).1 hqK)
      exact ⟨t, ht, (e.injOn hqs (hsrc t (hsub ht)).1 hwt).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hIK t (hsub ht), (he'src _).2 ⟨(hsrc t (hsub ht)).1, hrayV t ht⟩⟩
  have hre : ∀ t ∈ Ioo 0 ε, (e' (γ t)).re = x t := by
    intro t ht
    rw [he'app, hray t (hsub ht), hrot, Complex.ofReal_re]
  refine ⟨e', ε, hε, hε1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (image_inter_source_eq_iff e').2 fun q hq => ?_
    obtain ⟨hqs, hqV⟩ := (he'src q).1 hq
    rw [hK q hqs]
    constructor
    · intro h
      obtain ⟨t, ht, hwt⟩ := hVstar _ hqV h
      change (u₀⁻¹ * e q).im = 0
      rw [hwt, hray t (hsub ht), hrot, Complex.ofReal_im]
    · exact fun h => hVim _ hqV h
  · rw [hKsrc]
    exact isPreconnected_Ioo.image γ
      (hγc.mono fun t ht => ⟨ht.1.le, (ht.2.trans hε1).le⟩)
  · intro t ht
    constructor
    · intro h
      have h1 : γ t ∈ γ '' Ioo 0 ε := hKsrc ▸ (⟨⟨t, ht, rfl⟩, h⟩ : γ t ∈ γ '' Icc 0 1 ∩ e'.source)
      obtain ⟨t', ht', htt⟩ := h1
      rcases hinj t' ⟨ht'.1.le, (ht'.2.trans hε1).le⟩ t ht htt with h | h | h
      · exact h ▸ ht'
      · exact absurd h.1 ht'.1.ne'
      · exact absurd h.1 (ht'.2.trans hε1).ne
    · intro h
      exact (he'src _).2 ⟨(hsrc t (hsub h)).1, hrayV t h⟩
  · intro s hs t ht hst
    change (e' (γ s)).re < (e' (γ t)).re
    rw [hre s hs, hre t ht]
    exact hxmono (hsub hs) (hsub ht) hst
  · have h1 := htend.const_mul u₀⁻¹
    rw [mul_zero] at h1
    exact h1
  · intro h
    have h1 := (he'tar 0 h).2.1.2
    rw [mul_zero, mul_zero, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  · intro N hN
    obtain ⟨r, hr, hrN⟩ := hlim N hN
    refine ⟨r, hr, fun z hz hzr => ?_⟩
    rw [he'symm]
    exact hrN _ (he'tar z hz).1 (by rwa [norm_mul, hu₀1, one_mul])

end MarkedSurface
