/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRightRelators
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The half-ball of a chart of the strip at a wall is a neighbourhood

An oriented chart `ψ` of the strip `[0, 1] × ℝ` at a boundary point maps the boundary line of the
half-plane into one wall.  The image of the standard half-disc is a neighbourhood, in the strip,
of the image of every point of the half-disc which is not on one of its three other sides; in
particular of the points of the wall.  With a change of heights the same holds for the
half-ball, and there is a box at the wall inside the image of the half-ball.

No extension of the chart across the boundary line is used.  Off the boundary line the chart is
a local diffeomorphism; on the line it is a continuous injective function into the wall.  A
small box at the point of the wall does not meet the images of the other sides, so that, off
the wall, the image of the half-disc is open and closed in the box, which is connected.

## Main statements

* `Skein.IsOrientedHalfDisc.map_nhds_eq`: the chart is open at the points off the boundary line.
* `Skein.Bigon.image_standardHalfDisc_mem_nhds`, `Skein.Bigon.image_standardHalfBall_mem_nhds`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- An oriented chart at the boundary maps the neighbourhoods of a point off the boundary line
onto the neighbourhoods of its image. -/
theorem IsOrientedHalfDisc.map_nhds_eq {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) {x : EuclideanHalfSpace 2}
    (hx : 0 < x.val 0) : Filter.map ψ (𝓝 x) = 𝓝 (ψ x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hint : (𝓡∂ 2).IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    exact hx.ne' ((Manifold.mem_boundary_euclideanHalfSpace_iff x).1 hb)
  have hbij : Function.Bijective (mfderiv (𝓡∂ 2) I ψ x) := by
    obtain ⟨A, hA, -⟩ := hψ.2.1 x
    have : ⇑A = ⇑(mfderiv (𝓡∂ 2) I ψ x) := funext hA
    rw [← this]
    exact A.bijective
  obtain ⟨Φ, hxΦ, heq⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
    (by simp) hint (Filter.Eventually.of_forall fun y => hψ.1 y) hbij
  have h1 : ψ =ᶠ[𝓝 x] Φ := Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hxΦ) heq
  rw [Filter.map_congr h1, heq hxΦ]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ

/-- The open half-squares of the half-plane are open. -/
theorem isOpen_setOf_forall_abs_lt (r : ℝ) :
    IsOpen {x : EuclideanHalfSpace 2 | ∀ k, |x.val k| < r} := by
  have h : {x : EuclideanHalfSpace 2 | ∀ k, |x.val k| < r} =
      ⋂ k : Fin 2, {x : EuclideanHalfSpace 2 | |x.val k| < r} := by
    ext x
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun k => isOpen_lt
    (continuous_abs.comp ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val))
    continuous_const

end General

namespace Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- The image of the standard half-disc under an oriented chart of the strip at a boundary point
is a neighbourhood, in the strip, of the image of every point `(0, b)` of the boundary line with
`|b| < 3`. -/
theorem image_standardHalfDisc_mem_nhds_halfPlanePt (hψ : IsOrientedHalfDisc orientation ψ)
    {b : ℝ} (hb : |b| < 3) : ψ '' standardHalfDisc ∈ 𝓝 (ψ (halfPlanePt 0 b)) := by
  set e : ℝ := ((ψ 0).1 : ℝ) with he_def
  have he : e = 0 ∨ e = 1 := (mem_boundary_strip_iff (ψ 0)).1 ((hψ.2.2.2 0).2 rfl)
  set g : ℝ → ℝ := fun u => (ψ (halfPlanePt 0 u)).2 with hg_def
  have hg1 : ∀ u, ((ψ (halfPlanePt 0 u)).1 : ℝ) = e := fun u => fst_halfPlanePt_eq hψ u
  have hgc : Continuous g := continuous_snd.comp (hψ.1.continuous.comp
    (continuous_halfPlanePt.comp (by fun_prop : Continuous fun u : ℝ => ((0 : ℝ), u))))
  have hmemD : ∀ u ∈ Icc (-3 : ℝ) 3, halfPlanePt 0 u ∈ standardHalfDisc := fun u hu =>
    halfPlanePt_mem_standardHalfDisc (by norm_num) (abs_le.2 hu)
  have hgi : InjOn g (Icc (-3) 3) := by
    intro u hu v hv huv
    have h1 : ψ (halfPlanePt 0 u) = ψ (halfPlanePt 0 v) :=
      Prod.ext (Subtype.ext ((hg1 u).trans (hg1 v).symm)) huv
    have h2 := hψ.2.2.1 (hmemD u hu) (hmemD v hv) h1
    simpa only [halfPlanePt_val_one] using congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h2
  -- the trace of the half-disc on the wall is a neighbourhood on the wall
  have hb' := abs_lt.1 hb
  have hbI : b ∈ Icc (-3 : ℝ) 3 := ⟨hb'.1.le, hb'.2.le⟩
  have hgn : g '' Icc (-3) 3 ∈ 𝓝 (g b) := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) hgc.continuousOn hgi
      with hm | hm
    · have h1 : g (-3) < g b := hm (by norm_num) hbI hb'.1
      have h2 : g b < g 3 := hm hbI (by norm_num) hb'.2
      exact mem_of_superset (Icc_mem_nhds h1 h2)
        (intermediate_value_Icc (by norm_num) hgc.continuousOn)
    · have h1 : g b < g (-3) := hm (by norm_num) hbI hb'.1
      have h2 : g 3 < g b := hm hbI (by norm_num) hb'.2
      exact mem_of_superset (Icc_mem_nhds h2 h1)
        (intermediate_value_Icc' (by norm_num) hgc.continuousOn)
  -- the sides of the half-disc other than the boundary line stay away from the point
  set U : Set (EuclideanHalfSpace 2) := {x | ∀ k, |x.val k| < 3} with hU_def
  have hU : IsOpen U := isOpen_setOf_forall_abs_lt 3
  set x₀ : EuclideanHalfSpace 2 := halfPlanePt 0 b with hx₀
  have hx₀U : x₀ ∈ U := by
    intro k
    fin_cases k
    · change |max (0 : ℝ) 0| < 3
      norm_num
    · exact hb
  have hx₀D : x₀ ∈ standardHalfDisc := hmemD b hbI
  have hDc : IsCompact (standardHalfDisc : Set (EuclideanHalfSpace 2)) :=
    TwoPunctures.isCompact_standardHalfDisc
  have hFc : IsCompact (standardHalfDisc \ U) := hDc.diff hU
  have hF : (ψ '' (standardHalfDisc \ U))ᶜ ∈ 𝓝 (ψ x₀) := by
    refine (hFc.image hψ.1.continuous).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨y, hy, hyx⟩
    exact hy.2 (hψ.2.2.1 hy.1 hx₀D hyx ▸ hx₀U)
  have hN : (ψ '' (standardHalfDisc \ U))ᶜ ∩ Prod.snd ⁻¹' (g '' Icc (-3) 3) ∈ 𝓝 (ψ x₀) :=
    inter_mem hF (continuous_snd.continuousAt.preimage_mem_nhds hgn)
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.mem_nhds_iff.1 hN
  set δ : ℝ := min δ₀ 1 with hδ_def
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hball : Metric.ball (ψ x₀) δ ⊆
      (ψ '' (standardHalfDisc \ U))ᶜ ∩ Prod.snd ⁻¹' (g '' Icc (-3) 3) :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
  have hmem : ∀ z : Icc (0 : ℝ) 1 × ℝ, z ∈ Metric.ball (ψ x₀) δ ↔
      |(z.1 : ℝ) - e| < δ ∧ |z.2 - g b| < δ := by
    intro z
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      hg1 b]
  -- the part of the ball off the walls is connected
  set W : Set (Icc (0 : ℝ) 1 × ℝ) :=
    {z | z ∈ Metric.ball (ψ x₀) δ ∧ (z.1 : ℝ) ∈ Ioo (0 : ℝ) 1} with hW_def
  have hW : IsPreconnected W := by
    have hA : IsPreconnected (Ioo (0 : ℝ) 1 ∩ Ioo (e - δ) (e + δ)) :=
      (ordConnected_Ioo.inter ordConnected_Ioo).isPreconnected
    have hB : IsPreconnected (Ioo (g b - δ) (g b + δ)) := isPreconnected_Ioo
    have hΦ : Continuous fun p : ℝ × ℝ =>
        ((projIcc (0 : ℝ) 1 zero_le_one p.1, p.2) : Icc (0 : ℝ) 1 × ℝ) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    have hWeq : W = (fun p : ℝ × ℝ =>
          ((projIcc (0 : ℝ) 1 zero_le_one p.1, p.2) : Icc (0 : ℝ) 1 × ℝ)) ''
        ((Ioo (0 : ℝ) 1 ∩ Ioo (e - δ) (e + δ)) ×ˢ Ioo (g b - δ) (g b + δ)) := by
      ext z
      constructor
      · rintro ⟨hz, hz1⟩
        have hz' := (hmem z).1 hz
        refine ⟨((z.1 : ℝ), z.2), ⟨⟨hz1, ?_⟩, ?_⟩, ?_⟩
        · have := abs_lt.1 hz'.1
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        · have := abs_lt.1 hz'.2
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        · exact Prod.ext (projIcc_val zero_le_one z.1) rfl
      · rintro ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, rfl⟩
        have hp : ((projIcc (0 : ℝ) 1 zero_le_one p.1 : Icc (0 : ℝ) 1) : ℝ) = p.1 := by
          rw [projIcc_of_mem zero_le_one ⟨hp1.1.le, hp1.2.le⟩]
        refine ⟨(hmem _).2 ⟨?_, ?_⟩, ?_⟩
        · rw [hp, abs_lt]
          exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
        · rw [abs_lt]
          exact ⟨by linarith [hp3.1], by linarith [hp3.2]⟩
        · rw [hp]
          exact hp1
    rw [hWeq]
    exact (hA.prod hB).image _ hΦ.continuousOn
  -- the points of the half-disc off its sides and off the boundary line
  set Dp : Set (EuclideanHalfSpace 2) := {x | 0 < x.val 0} ∩ U with hDp
  have hDpo : IsOpen Dp := (isOpen_lt continuous_const
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)).inter hU
  have hDpD : Dp ⊆ standardHalfDisc := fun x hx k => (hx.2 k).le
  have hu : IsOpen (ψ '' Dp) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hψ.map_nhds_eq hx.1]
    exact image_mem_map (hDpo.mem_nhds hx)
  have hv : IsOpen (ψ '' standardHalfDisc)ᶜ := (hDc.image hψ.1.continuous).isClosed.isOpen_compl
  have hint : ∀ x : EuclideanHalfSpace 2, ((ψ x).1 : ℝ) ∈ Ioo (0 : ℝ) 1 → 0 < x.val 0 := by
    intro x hx
    refine lt_of_le_of_ne x.property fun h0 => ?_
    rcases (mem_boundary_strip_iff (ψ x)).1 ((hψ.2.2.2 x).2 h0.symm) with h | h
    · exact hx.1.ne' h
    · exact hx.2.ne h
  have hWsub : W ⊆ ψ '' Dp ∪ (ψ '' standardHalfDisc)ᶜ := by
    intro z hz
    by_cases hzD : z ∈ ψ '' standardHalfDisc
    · obtain ⟨x, hxD, rfl⟩ := hzD
      refine Or.inl ⟨x, ⟨hint x hz.2, ?_⟩, rfl⟩
      by_contra hxU
      exact (hball hz.1).1 ⟨x, ⟨hxD, hxU⟩, rfl⟩
    · exact Or.inr hzD
  have hne : (W ∩ ψ '' Dp).Nonempty := by
    have hc : Continuous fun t : ℝ => ψ (halfPlanePt t b) := hψ.1.continuous.comp
      (continuous_halfPlanePt.comp (by fun_prop : Continuous fun t : ℝ => (t, b)))
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ (halfPlanePt t b) ∈ Metric.ball (ψ x₀) δ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ((hc.continuousAt (x := 0)).eventually_mem (Metric.ball_mem_nhds _ hδ))
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 3 := Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
    have hy0 : (halfPlanePt t b).val 0 = t := by
      rw [halfPlanePt_val_zero, max_eq_left ht2.1.le]
    have hyD : halfPlanePt t b ∈ Dp := by
      refine ⟨lt_of_lt_of_eq ht2.1 hy0.symm, fun k => ?_⟩
      fin_cases k
      · change |(halfPlanePt t b).val 0| < 3
        rw [hy0, abs_of_pos ht2.1]
        exact ht2.2
      · exact hb
    refine ⟨ψ (halfPlanePt t b), ⟨ht1, ?_⟩, ⟨_, hyD, rfl⟩⟩
    have hnb : ψ (halfPlanePt t b) ∉
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := fun hbd =>
      ht2.1.ne' (hy0 ▸ (hψ.2.2.2 _).1 hbd)
    rw [mem_boundary_strip_iff, not_or] at hnb
    exact ⟨lt_of_le_of_ne (ψ (halfPlanePt t b)).1.2.1 (Ne.symm hnb.1),
      lt_of_le_of_ne (ψ (halfPlanePt t b)).1.2.2 hnb.2⟩
  have hWD : W ⊆ ψ '' Dp := hW.subset_left_of_subset_union hu hv
    (disjoint_compl_right.mono_left (image_mono hDpD)) hWsub hne
  -- the ball lies in the image of the half-disc
  refine mem_of_superset (Metric.ball_mem_nhds _ hδ) fun z hz => ?_
  have hz' := (hmem z).1 hz
  by_cases hze : (z.1 : ℝ) = e
  · obtain ⟨u, hu, huz⟩ := (hball hz).2
    exact ⟨halfPlanePt 0 u, hmemD u hu, Prod.ext (Subtype.ext ((hg1 u).trans hze.symm)) huz⟩
  · have h01 : (z.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      have hz1 := z.1.2
      have habs := abs_lt.1 hz'.1
      rcases he with h | h
      · rw [h] at hze habs
        exact ⟨lt_of_le_of_ne hz1.1 (Ne.symm hze), by linarith [habs.2]⟩
      · rw [h] at hze habs
        exact ⟨by linarith [habs.1], lt_of_le_of_ne hz1.2 hze⟩
    exact image_mono hDpD (hWD ⟨hz, h01⟩)

/-- **The half-disc of a chart of the strip is a neighbourhood of its points.**  The image of
the standard half-disc under an oriented chart of the strip at a boundary point is a
neighbourhood, in the strip, of the image of every point of the half-disc both of whose
coordinates are less than `3` in absolute value: of the points off the boundary line, and of the
points of the boundary line, whose images lie on a wall. -/
theorem image_standardHalfDisc_mem_nhds (hψ : IsOrientedHalfDisc orientation ψ)
    {x : EuclideanHalfSpace 2} (hx : ∀ k, |x.val k| < 3) : ψ '' standardHalfDisc ∈ 𝓝 (ψ x) := by
  rcases x.property.eq_or_lt with h0 | h0
  · rw [eq_halfPlanePt_zero h0.symm rfl]
    exact image_standardHalfDisc_mem_nhds_halfPlanePt hψ (hx 1)
  · rw [← hψ.map_nhds_eq h0]
    exact image_mem_map (mem_of_superset ((isOpen_setOf_forall_abs_lt 3).mem_nhds hx)
      fun y hy k => (hy k).le)

/-- **The half-ball of a chart of the strip is a neighbourhood of its points.**  The image of
the standard half-ball under the product of an oriented chart of the strip at a boundary point
and a change of heights is a neighbourhood, in the thickened strip, of the image of every point
of the half-ball whose coordinates and height are less than `3` in absolute value. -/
theorem image_standardHalfBall_mem_nhds (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) {q : EuclideanHalfSpace 2 × ℝ} (hq : ∀ k, |q.1.val k| < 3)
    (hh : |q.2| < 3) : Prod.map ψ f '' standardHalfBall ∈ 𝓝 (Prod.map ψ f q) := by
  have hm : StrictMono f := strictMono_of_deriv_pos hf.2
  have hh' := abs_lt.1 hh
  have h2 : f '' Icc (-3) 3 ∈ 𝓝 (f q.2) :=
    mem_of_superset (Icc_mem_nhds (hm hh'.1) (hm hh'.2))
      (intermediate_value_Icc (by norm_num) hf.1.continuous.continuousOn)
  rw [prodMap_image_prod]
  exact prod_mem_nhds (image_standardHalfDisc_mem_nhds hψ hq) h2

end Bigon

end Skein
