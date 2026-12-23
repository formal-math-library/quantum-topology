/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.WallBox
import Canon.Lemmas.Skein.BigonWallExchange.ChartEstimates
import Canon.Lemmas.Skein.BigonWallExchange.Form

/-!
# The depth up to which a chart of the strip at a wall is straightened

The turn of an exchange of the strip is straightened near the wall of its chart `(ψ, f)` on the
part `0 < x₀ ≤ ρ₀`, `|x₁| ≤ 1` of the chart
(`Skein.Bigon.exists_isImplantWindow_straightTurn`).  This file provides the depth `ρ₀`: the
estimates of the chart (`Skein.Bigon.exists_chart_estimates`) hold up to it, the segments swept
by the straightening stay in the half-ball of the picture
(`Skein.Bigon.exists_wallBox_subset_image`), and the levels of the points of the chart beyond
this depth stay away from the wall, on the far side of a level `lam₀` of the squeezed strip.  It also provides, for a level of the squeezed
strip before the wall, a depth up to which all the points of the chart between the two lines
of the strands lie on the wall side of this level.

## Main statements

* `Skein.Bigon.chartSecond_zero_mem_uIcc`: along the wall, the second coordinates of the points
  between the two ends of the strands lie between those of the two ends.
* `Skein.Bigon.exists_depth_forall_abs_sub_lt`: near the wall the chart is uniformly close to
  its values on the wall.
* `Skein.Bigon.exists_straighten_depth`: the depth of the straightening and the level `lam₀`.
* `Skein.Bigon.exists_depth_forall_level`: a depth up to which the chart lies on the wall side
  of a given level.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- Along the wall, the second coordinate of a point of a chart of the strip between the two
points `(0, -1)`, `(0, 1)` lies between the second coordinates of these two points. -/
theorem chartSecond_zero_mem_uIcc (hψ : IsOrientedHalfDisc orientation ψ) {b : ℝ}
    (hb : b ∈ Icc (-1 : ℝ) 1) :
    chartSecond ψ (0, b) ∈ uIcc (chartSecond ψ (0, -1)) (chartSecond ψ (0, 1)) := by
  set g : ℝ → ℝ := fun u => chartSecond ψ (0, u) with hg
  have hgc : Continuous g := continuous_snd.comp (hψ.1.continuous.comp
    (continuous_halfPlanePt.comp (by fun_prop : Continuous fun u : ℝ => ((0 : ℝ), u))))
  have hinj : InjOn g (Icc (-1 : ℝ) 1) := by
    intro u hu v hv huv
    have h1 : ψ (halfPlanePt 0 u) = ψ (halfPlanePt 0 v) :=
      Prod.ext (Subtype.ext ((fst_halfPlanePt_eq hψ u).trans (fst_halfPlanePt_eq hψ v).symm)) huv
    have h2 := hψ.2.2.1
      (halfPlanePt_mem_standardHalfDisc (by norm_num)
        (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩))
      (halfPlanePt_mem_standardHalfDisc (by norm_num)
        (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)) h1
    have h3 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h2
    simpa [halfPlanePt_val_one] using h3
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 (by norm_num)
  have hr : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  rw [mem_uIcc]
  rcases hgc.continuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) hinj with hm | ha
  · exact Or.inl ⟨hm.monotoneOn hl hb hb.1, hm.monotoneOn hb hr hb.2⟩
  · exact Or.inr ⟨ha.antitoneOn hb hr hb.2, ha.antitoneOn hl hb hb.1⟩

/-- Near the wall a chart of the strip is uniformly close to its values on the wall: up to a
positive depth, and between the two lines `x₁ = -1`, `x₁ = 1`, the level of a point is close to
the level of the wall and its second coordinate is close to that of the point of the wall with
the same `x₁`. -/
theorem exists_depth_forall_abs_sub_lt (hψ : IsOrientedHalfDisc orientation ψ) {η : ℝ}
    (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧ ∀ q ∈ Icc (0 : ℝ) d ×ˢ Icc (-1 : ℝ) 1,
      |chartLevel ψ q - ((ψ 0).1 : ℝ)| < η ∧ |chartSecond ψ q - chartSecond ψ (0, q.2)| < η := by
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ {q : ℝ × ℝ | 0 ≤ q.1} := fun q hq => hq.1.1
  have hLc : ContinuousOn (chartLevel ψ) K :=
    (contDiffOn_chartLevel_halfPlane hψ.1).continuousOn.mono hsub
  have hSc : ContinuousOn (chartSecond ψ) K :=
    (contDiffOn_chartSecond_halfPlane hψ.1).continuousOn.mono hsub
  obtain ⟨δ₁, hδ₁, h1⟩ :=
    Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous hLc) η hη
  obtain ⟨δ₂, hδ₂, h2⟩ :=
    Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous hSc) η hη
  refine ⟨min (min (δ₁ / 2) (δ₂ / 2)) (1 / 2),
    lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by norm_num), min_le_right _ _, fun q hq => ?_⟩
  have hq1 : q.1 ≤ δ₁ / 2 := hq.1.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq2 : q.1 ≤ δ₂ / 2 := hq.1.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq3 : q.1 ≤ 1 / 2 := hq.1.2.trans (min_le_right _ _)
  have hqK : q ∈ K := ⟨⟨hq.1.1, by linarith⟩, hq.2⟩
  have h0K : ((0 : ℝ), q.2) ∈ K := ⟨⟨le_rfl, zero_le_one⟩, hq.2⟩
  have hd : dist q ((0 : ℝ), q.2) = q.1 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero,
      max_eq_left (abs_nonneg _), abs_of_nonneg hq.1.1]
  have e1 := h1 q hqK _ h0K (by rw [hd]; linarith)
  have e2 := h2 q hqK _ h0K (by rw [hd]; linarith)
  rw [Real.dist_eq] at e1 e2
  have hw : chartLevel ψ ((0 : ℝ), q.2) = ((ψ 0).1 : ℝ) := fst_halfPlanePt_eq hψ q.2
  rw [hw] at e1
  exact ⟨e1, e2⟩

/-- The levels of the points of a chart of the strip at a wall, at the depths from `ρ₀ > 0` to
`231/100` between the two lines `x₁ = -1`, `x₁ = 1`, stay away from the level of the wall. -/
theorem exists_forall_le_abs_chartLevel_sub (hψ : IsOrientedHalfDisc orientation ψ) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ q ∈ Icc ρ₀ (231 / 100 : ℝ) ×ˢ Icc (-1 : ℝ) 1,
      η ≤ |chartLevel ψ q - ((ψ 0).1 : ℝ)| := by
  set K : Set (ℝ × ℝ) := Icc ρ₀ (231 / 100 : ℝ) ×ˢ Icc (-1 : ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ {q : ℝ × ℝ | 0 ≤ q.1} := fun q hq => hρ₀.le.trans hq.1.1
  have hgc : ContinuousOn (fun q => |chartLevel ψ q - ((ψ 0).1 : ℝ)|) K :=
    (((contDiffOn_chartLevel_halfPlane hψ.1).continuousOn.mono hsub).sub continuousOn_const).abs
  have hpos : ∀ q ∈ K, 0 < |chartLevel ψ q - ((ψ 0).1 : ℝ)| := by
    intro q hq
    rw [abs_pos, sub_ne_zero]
    intro heq
    have h0 : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
    have hq' : ψ (halfPlanePt q.1 q.2) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
      rw [mem_boundary_strip_iff] at h0 ⊢
      change chartLevel ψ q = 0 ∨ chartLevel ψ q = 1
      rw [heq]
      exact h0
    have h1 := (hψ.2.2.2 _).1 hq'
    rw [halfPlanePt_val_zero, max_eq_left (hρ₀.le.trans hq.1.1)] at h1
    linarith [hq.1.1]
  by_cases hne : K.Nonempty
  · obtain ⟨q₀, hq₀, hmin⟩ := hKc.exists_isMinOn hne hgc
    exact ⟨_, hpos q₀ hq₀, fun q hq => hmin hq⟩
  · exact ⟨1, one_pos, fun q hq => (hne ⟨q, hq⟩).elim⟩

/-- **The depth of the straightening.**  For the chart `(ψ, f)` of a picture at the wall `r` of
the thickened strip there are a depth `ρ₀` and a level `lam₀` of the squeezed strip before the
wall such that, on the part `0 < x₀ ≤ ρ₀`, `|x₁| ≤ 1` of the chart: the mixed Jacobians of the
level and of the second coordinate of `ψ` are positive; the level varies with `x₀` in the
direction given by the order of the second coordinates of the two points `(0, 1)`, `(0, -1)`
of the wall, and moves away from the wall; the points of the thickened strip at the level of a
point `q` of this part, whose second coordinate lies between that of `ψ q` and those of the
two points of the wall, and whose height lies in `[f 0, f 1]`, are points of the part
`x₀ ≤ 231/100` of the half-ball; and the squeezed levels of the points of the chart at the
depths from `ρ₀` to `231/100` lie beyond `lam₀`, seen from the wall. -/
theorem exists_straighten_depth (hψ : IsOrientedHalfDisc orientation ψ) (hf : IsHeightChange f)
    (r : Bool) (hr : ((ψ 0).1 : ℝ) = wallX r) :
    ∃ ρ₀ lam₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2 ∧ cond r (lam₀ < 2 / 3) (1 / 3 < lam₀) ∧
      (∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1, ∀ η ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
        0 < fderiv ℝ (chartLevel ψ) ζ (1, 0) * fderiv ℝ (chartSecond ψ) η (0, 1) -
          fderiv ℝ (chartLevel ψ) ζ (0, 1) * fderiv ℝ (chartSecond ψ) η (1, 0)) ∧
      (∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
        0 < fderiv ℝ (chartLevel ψ) ζ (1, 0) *
          (chartSecond ψ (0, 1) - chartSecond ψ (0, -1))) ∧
      (∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
        0 < (1 - 2 * ((ψ 0).1 : ℝ)) * fderiv ℝ (chartLevel ψ) ζ (1, 0)) ∧
      (∀ q ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1, ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ,
        (p.1.1 : ℝ) = chartLevel ψ q →
        min (chartSecond ψ q) (min (chartSecond ψ (0, 1)) (chartSecond ψ (0, -1))) ≤ p.1.2 →
        p.1.2 ≤ max (chartSecond ψ q) (max (chartSecond ψ (0, 1)) (chartSecond ψ (0, -1))) →
        p.2 ∈ Icc (f 0) (f 1) →
        p ∈ Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 231 / 100})) ∧
      ∀ q ∈ Icc ρ₀ (231 / 100 : ℝ) ×ˢ Icc (-1 : ℝ) 1,
        cond r ((chartLevel ψ q + 1) / 3 ≤ lam₀) (lam₀ ≤ (chartLevel ψ q + 1) / 3) := by
  obtain ⟨ρ₁, hρ₁, hρ₁', hJ, hD, hW⟩ := exists_chart_estimates hψ
  obtain ⟨ε, hε, hbox⟩ := exists_wallBox_subset_image hψ hf
  obtain ⟨d, hd, -, hnear⟩ := exists_depth_forall_abs_sub_lt hψ hε
  have hρ₀ : 0 < min ρ₁ d := lt_min hρ₁ hd
  obtain ⟨η, hη, hfar⟩ := exists_forall_le_abs_chartLevel_sub hψ hρ₀
  have hfmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have hsubR : Ioc (0 : ℝ) (min ρ₁ d) ×ˢ Icc (-1 : ℝ) 1 ⊆ Ioc (0 : ℝ) ρ₁ ×ˢ Icc (-1 : ℝ) 1 :=
    fun q hq => ⟨⟨hq.1.1, hq.1.2.trans (min_le_left _ _)⟩, hq.2⟩
  refine ⟨min ρ₁ d, cond r ((2 - η) / 3) ((1 + η) / 3), hρ₀, (min_le_left _ _).trans hρ₁', ?_,
    fun ζ hζ η' hη' => hJ ζ (hsubR hζ) η' (hsubR hη'), fun ζ hζ => hD ζ (hsubR hζ),
    fun ζ hζ => hW ζ (hsubR hζ), ?_, ?_⟩
  · cases r
    · change 1 / 3 < (1 + η) / 3
      linarith
    · change (2 - η) / 3 < 2 / 3
      linarith
  · -- the segments swept by the straightening
    intro q hq p hp h1 h2 h3
    have hqd : q ∈ Icc (0 : ℝ) d ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨hq.1.1.le, hq.1.2.trans (min_le_right _ _)⟩, hq.2⟩
    obtain ⟨hn1, hn2⟩ := hnear q hqd
    have hseg := chartSecond_zero_mem_uIcc hψ hq.2
    rw [mem_uIcc] at hseg
    have hlo : min (chartSecond ψ (0, 1)) (chartSecond ψ (0, -1)) ≤ chartSecond ψ (0, q.2) ∧
        chartSecond ψ (0, q.2) ≤ max (chartSecond ψ (0, 1)) (chartSecond ψ (0, -1)) := by
      rcases hseg with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨(min_le_right _ _).trans ha, hb.trans (le_max_left _ _)⟩
      · exact ⟨(min_le_left _ _).trans ha, hb.trans (le_max_right _ _)⟩
    obtain ⟨hab1, hab2⟩ := abs_lt.1 hn2
    have hmono : Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 1}) ⊆
        Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 231 / 100}) :=
      image_mono (inter_subset_inter_right _ fun z (hz : z.1.1 0 ≤ 1) =>
        (le_trans hz (by norm_num) : z.1.1 0 ≤ 231 / 100))
    refine hmono (hbox p ?_ ?_ ?_ ?_)
    · rw [hp]
      exact hn1.le
    · exact (le_min (by linarith [hlo.1]) (by linarith)).trans h1
    · exact h2.trans (max_le (by linarith [hlo.2]) (by linarith))
    · exact ⟨(hfmono.monotone (by norm_num)).trans h3.1,
        h3.2.trans (hfmono.monotone (by norm_num))⟩
  · -- the levels beyond the depth
    intro q hq
    have h := hfar q hq
    have hl := chartLevel_mem ψ q
    cases r
    · have hw : ((ψ 0).1 : ℝ) = 0 := hr
      rw [hw, sub_zero, abs_of_nonneg hl.1] at h
      change (1 + η) / 3 ≤ (chartLevel ψ q + 1) / 3
      linarith
    · have hw : ((ψ 0).1 : ℝ) = 1 := hr
      rw [hw, abs_sub_comm, abs_of_nonneg (by linarith [hl.2])] at h
      change (chartLevel ψ q + 1) / 3 ≤ (2 - η) / 3
      linarith

/-- For a level `ls` of the squeezed strip before the wall `r` there is a depth up to which all
the points of a chart of the strip at this wall, between the two lines `x₁ = -1`, `x₁ = 1`,
have their squeezed level strictly on the wall side of `ls`. -/
theorem exists_depth_forall_level (hψ : IsOrientedHalfDisc orientation ψ) (r : Bool)
    (hr : ((ψ 0).1 : ℝ) = wallX r) {ls : ℝ} (hls : cond r (ls < 2 / 3) (1 / 3 < ls)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧ ∀ q ∈ Icc (0 : ℝ) d ×ˢ Icc (-1 : ℝ) 1,
      cond r (ls < (chartLevel ψ q + 1) / 3) ((chartLevel ψ q + 1) / 3 < ls) := by
  cases r
  · have hls' : 1 / 3 < ls := hls
    have hw : ((ψ 0).1 : ℝ) = 0 := hr
    obtain ⟨d, hd, hd', h⟩ := exists_depth_forall_abs_sub_lt hψ (η := 3 * ls - 1) (by linarith)
    refine ⟨d, hd, hd', fun q hq => ?_⟩
    have h1 := (abs_lt.1 (h q hq).1).2
    rw [hw] at h1
    change (chartLevel ψ q + 1) / 3 < ls
    linarith
  · have hls' : ls < 2 / 3 := hls
    have hw : ((ψ 0).1 : ℝ) = 1 := hr
    obtain ⟨d, hd, hd', h⟩ := exists_depth_forall_abs_sub_lt hψ (η := 2 - 3 * ls) (by linarith)
    refine ⟨d, hd, hd', fun q hq => ?_⟩
    have h1 := (abs_lt.1 (h q hq).1).1
    rw [hw] at h1
    change ls < (chartLevel ψ q + 1) / 3
    linarith

end Skein.Bigon
