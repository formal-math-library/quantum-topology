/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.StraightenDepth

/-!
# The level of the cut of the cap window, the depths of its ends, the turn

A chart `ψ` of the strip at a wall moves away from the wall with the depth, strictly so up to a
depth `ρ₀`, and beyond `ρ₀` it stays behind a level `lam₀`.  For a level `ls` between `lam₀` and
the squeezed wall this file chooses a level `lg` strictly between `ls` and the squeezed wall
which each of the two lines `x₁ = -1`, `x₁ = 1` of the chart crosses exactly once, at a depth
`d bb ≤ ρ₀`, together with a depth `2 ξ` below both crossings up to which the whole chart lies
strictly on the wall side of `lg`.

## Main statements

* `Skein.Bigon.exists_capTurn_levels`: the level `lg`, the depths `d bb` and the depth `ξ`.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}

/-- A function `M` of the depth and of a second coordinate which vanishes at the depth `0`, is
strictly increasing in the depth up to `ρ₀`, is at least `m₀` beyond `ρ₀` and is small near the
depth `0`, uniformly in the second coordinate: for `0 < ms < m₀` there are a value `mg` of
`(0, ms)` which each of the two lines `-1`, `1` takes exactly once, at a depth `d bb ≤ ρ₀`, below
it before this depth and above it after, and a depth `2 ξ` below both `d bb` up to which `M` is
less than `mg`. -/
theorem exists_level_of_strictMonoOn {M : ℝ × ℝ → ℝ} {ρ₀ m₀ ms : ℝ} (hρ₀ : 0 < ρ₀)
    (hc : ∀ y : ℝ, ContinuousOn (fun e => M (e, y)) (Icc 0 ρ₀)) (h0 : ∀ y : ℝ, M (0, y) = 0)
    (hmono : ∀ y ∈ Icc (-1 : ℝ) 1, StrictMonoOn (fun e => M (e, y)) (Icc 0 ρ₀))
    (hfar : ∀ q ∈ Icc ρ₀ (231 / 100 : ℝ) ×ˢ Icc (-1 : ℝ) 1, m₀ ≤ M q)
    (hnear : ∀ m, 0 < m → ∃ d, 0 < d ∧ ∀ q ∈ Icc (0 : ℝ) d ×ˢ Icc (-1 : ℝ) 1, M q < m)
    (hms : 0 < ms) (hms' : ms < m₀) :
    ∃ (mg ξ : ℝ) (d : Bool → ℝ), 0 < mg ∧ mg < ms ∧ 0 < ξ ∧
      (∀ bb, 2 * ξ < d bb ∧ d bb ≤ ρ₀ ∧ M (d bb, cond bb (-1) 1) = mg) ∧
      (∀ bb, ∀ e ∈ Icc 0 (d bb), M (e, cond bb (-1) 1) ≤ mg) ∧
      (∀ bb, ∀ e ∈ Ioc (d bb) (231 / 100), mg < M (e, cond bb (-1) 1)) ∧
      ∀ q ∈ Icc (0 : ℝ) (2 * ξ) ×ˢ Icc (-1 : ℝ) 1, M q < mg := by
  obtain ⟨d₁, hd₁, hn₁⟩ := hnear ms hms
  have hd'0 : 0 < min d₁ ρ₀ := lt_min hd₁ hρ₀
  have hd'ρ : min d₁ ρ₀ ≤ ρ₀ := min_le_right _ _
  have hymem : ∀ bb : Bool, (cond bb (-1) 1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    intro bb
    cases bb <;> norm_num
  have hd'mem : min d₁ ρ₀ ∈ Icc 0 ρ₀ := ⟨hd'0.le, hd'ρ⟩
  have h0mem : (0 : ℝ) ∈ Icc 0 ρ₀ := ⟨le_rfl, hρ₀.le⟩
  have hpos : ∀ bb : Bool, 0 < M (min d₁ ρ₀, cond bb (-1) 1) := by
    intro bb
    have h : M (0, cond bb (-1) 1) < M (min d₁ ρ₀, cond bb (-1) 1) :=
      hmono _ (hymem bb) h0mem hd'mem hd'0
    rwa [h0] at h
  have hlt : ∀ bb : Bool, M (min d₁ ρ₀, cond bb (-1) 1) < ms := fun bb =>
    hn₁ _ ⟨⟨hd'0.le, min_le_left _ _⟩, hymem bb⟩
  have hmg0 : 0 < min (M (min d₁ ρ₀, cond true (-1) 1)) (M (min d₁ ρ₀, cond false (-1) 1)) :=
    lt_min (hpos true) (hpos false)
  have hmgle : ∀ bb : Bool,
      min (M (min d₁ ρ₀, cond true (-1) 1)) (M (min d₁ ρ₀, cond false (-1) 1)) ≤
        M (min d₁ ρ₀, cond bb (-1) 1) := by
    intro bb
    cases bb
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hex : ∀ bb : Bool, ∃ d, 0 < d ∧ d ≤ min d₁ ρ₀ ∧ M (d, cond bb (-1) 1) =
      min (M (min d₁ ρ₀, cond true (-1) 1)) (M (min d₁ ρ₀, cond false (-1) 1)) := by
    intro bb
    have hcont : ContinuousOn (fun e => M (e, cond bb (-1) 1)) (Icc 0 (min d₁ ρ₀)) :=
      (hc _).mono (Icc_subset_Icc_right hd'ρ)
    have hmem : min (M (min d₁ ρ₀, cond true (-1) 1)) (M (min d₁ ρ₀, cond false (-1) 1)) ∈
        Icc (M (0, cond bb (-1) 1)) (M (min d₁ ρ₀, cond bb (-1) 1)) := by
      rw [h0]
      exact ⟨hmg0.le, hmgle bb⟩
    obtain ⟨d, hd, hdv⟩ := intermediate_value_Icc hd'0.le hcont hmem
    have hdv' : M (d, cond bb (-1) 1) =
        min (M (min d₁ ρ₀, cond true (-1) 1)) (M (min d₁ ρ₀, cond false (-1) 1)) := hdv
    refine ⟨d, lt_of_le_of_ne hd.1 ?_, hd.2, hdv'⟩
    rintro rfl
    rw [h0] at hdv'
    exact hmg0.ne hdv'
  choose d hd0 hdd' hdv using hex
  obtain ⟨d₂, hd₂, hn₂⟩ := hnear _ hmg0
  have hm0 : 0 < min d₂ (min (d true) (d false)) := lt_min hd₂ (lt_min (hd0 true) (hd0 false))
  have hξd : ∀ bb, 2 * (min d₂ (min (d true) (d false)) / 4) < d bb := by
    intro bb
    have h1 : min d₂ (min (d true) (d false)) ≤ d bb := by
      cases bb
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hξ2 : 2 * (min d₂ (min (d true) (d false)) / 4) ≤ d₂ := by
    have h1 : min d₂ (min (d true) (d false)) ≤ d₂ := min_le_left _ _
    linarith
  have hdm : ∀ bb, d bb ∈ Icc 0 ρ₀ := fun bb => ⟨(hd0 bb).le, (hdd' bb).trans hd'ρ⟩
  refine ⟨_, min d₂ (min (d true) (d false)) / 4, d, hmg0,
    (min_le_left _ _).trans_lt (hlt true), by positivity,
    fun bb => ⟨hξd bb, (hdm bb).2, hdv bb⟩, ?_, ?_, ?_⟩
  · intro bb e he
    have hem : e ∈ Icc 0 ρ₀ := ⟨he.1, he.2.trans (hdm bb).2⟩
    have h : M (e, cond bb (-1) 1) ≤ M (d bb, cond bb (-1) 1) :=
      (hmono _ (hymem bb)).monotoneOn hem (hdm bb) he.2
    rwa [hdv bb] at h
  · intro bb e he
    rcases le_total e ρ₀ with h | h
    · have hem : e ∈ Icc 0 ρ₀ := ⟨(hdm bb).1.trans he.1.le, h⟩
      have h' : M (d bb, cond bb (-1) 1) < M (e, cond bb (-1) 1) :=
        hmono _ (hymem bb) (hdm bb) hem he.1
      rwa [hdv bb] at h'
    · exact ((min_le_left _ _).trans_lt (hlt true)).trans_le
        (hms'.le.trans (hfar _ ⟨⟨h, he.2⟩, hymem bb⟩))
  · intro q hq
    exact hn₂ q ⟨⟨hq.1.1, hq.1.2.trans hξ2⟩, hq.2⟩

/-- **The level of the cut of the cap window.**  Let `ψ` be a chart of the strip at the wall
`r` whose level moves strictly away from the wall with the depth up to the depth `ρ₀`, and whose
squeezed level stays behind `lam₀` at the depths of `[ρ₀, 231/100]`, between the lines
`x₁ = -1`, `x₁ = 1`.  For every level `ls` strictly between `lam₀` and the squeezed wall there
are a level `lg` strictly between `ls` and the squeezed wall, depths `d bb ≤ ρ₀` and `ξ > 0`
with `2 ξ < d bb` such that the line `x₁ = -1` (for `bb = true`; `x₁ = 1` for `bb = false`) has
the squeezed level `lg` at the depth `d bb`, lies on the wall side of `lg` up to this depth and
strictly behind `lg` after it, and such that the whole chart lies strictly on the wall side of
`lg` up to the depth `2 ξ`. -/
theorem exists_capTurn_levels (hψ : IsOrientedHalfDisc orientation ψ) (r : Bool)
    (hwall : ((ψ 0).1 : ℝ) = wallX r) {ρ₀ lam₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀' : ρ₀ ≤ 1 / 2)
    (hCH1 : ∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
      0 < (1 - 2 * ((ψ 0).1 : ℝ)) * fderiv ℝ (chartLevel ψ) ζ (1, 0))
    (hlev : ∀ q ∈ Icc ρ₀ (231 / 100 : ℝ) ×ˢ Icc (-1 : ℝ) 1,
      cond r ((chartLevel ψ q + 1) / 3 ≤ lam₀) (lam₀ ≤ (chartLevel ψ q + 1) / 3))
    {ls : ℝ} (hls : cond r (lam₀ < ls ∧ ls < 2 / 3) (1 / 3 < ls ∧ ls < lam₀)) :
    ∃ (lg ξ : ℝ) (d : Bool → ℝ), cond r (ls < lg ∧ lg < 2 / 3) (1 / 3 < lg ∧ lg < ls) ∧
      0 < ξ ∧
      (∀ bb, 2 * ξ < d bb ∧ d bb ≤ ρ₀ ∧ (chartLevel ψ (d bb, cond bb (-1) 1) + 1) / 3 = lg) ∧
      (∀ bb, ∀ e ∈ Icc 0 (d bb),
        cond r (lg ≤ (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3)
          ((chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 ≤ lg)) ∧
      (∀ bb, ∀ e ∈ Ioc (d bb) (231 / 100),
        cond r ((chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 < lg)
          (lg < (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3)) ∧
      ∀ q ∈ Icc (0 : ℝ) (2 * ξ) ×ˢ Icc (-1 : ℝ) 1,
        cond r (lg < (chartLevel ψ q + 1) / 3) ((chartLevel ψ q + 1) / 3 < lg) := by
  have _ := hρ₀'
  obtain ⟨M, hM⟩ : ∃ M : ℝ × ℝ → ℝ, ∀ q, M q =
      (1 - 2 * ((ψ 0).1 : ℝ)) * (chartLevel ψ q - ((ψ 0).1 : ℝ)) / 3 := ⟨_, fun _ => rfl⟩
  have hc : ∀ y : ℝ, ContinuousOn (fun e => M (e, y)) (Icc 0 ρ₀) := by
    intro y
    have h1 : Continuous fun x : ℝ => halfPlanePt x y :=
      continuous_halfPlanePt.comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous fun e : ℝ => chartLevel ψ (e, y) :=
      continuous_subtype_val.comp (continuous_fst.comp (hψ.1.continuous.comp h1))
    simp only [hM]
    exact ((continuous_const.mul (h2.sub continuous_const)).div_const 3).continuousOn
  have h0 : ∀ y : ℝ, M (0, y) = 0 := by
    intro y
    have h : chartLevel ψ (0, y) = ((ψ 0).1 : ℝ) := fst_halfPlanePt_eq hψ y
    rw [hM, h]
    ring
  have hmono : ∀ y ∈ Icc (-1 : ℝ) 1, StrictMonoOn (fun e => M (e, y)) (Icc 0 ρ₀) := by
    intro y hy
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ρ₀) (hc y) fun x hx => ?_
    rw [interior_Icc] at hx
    have hcl : DifferentiableAt ℝ (chartLevel ψ) (x, y) :=
      ((contDiffOn_chartLevel hψ).differentiableOn (by simp)).differentiableAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds hx.1)
    have hcurve : HasDerivAt (fun t : ℝ => ((t, y) : ℝ × ℝ)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    have h := hcl.hasFDerivAt.comp_hasDerivAt x hcurve
    have h' : HasDerivAt (fun e => M (e, y))
        ((1 - 2 * ((ψ 0).1 : ℝ)) * fderiv ℝ (chartLevel ψ) (x, y) (1, 0) / 3) x := by
      simp only [hM]
      exact ((h.sub_const _).const_mul _).div_const 3
    rw [h'.deriv]
    exact div_pos (hCH1 (x, y) ⟨⟨hx.1, hx.2.le⟩, hy⟩) (by norm_num)
  cases r
  · have hw : ((ψ 0).1 : ℝ) = 0 := hwall
    have hM' : ∀ q, M q = (chartLevel ψ q + 1) / 3 - 1 / 3 := by
      intro q
      rw [hM, hw]
      ring
    obtain ⟨hls1, hls2⟩ : 1 / 3 < ls ∧ ls < lam₀ := hls
    have hfar : ∀ q ∈ Icc ρ₀ (231 / 100 : ℝ) ×ˢ Icc (-1 : ℝ) 1, lam₀ - 1 / 3 ≤ M q := by
      intro q hq
      have h : lam₀ ≤ (chartLevel ψ q + 1) / 3 := hlev q hq
      rw [hM']
      linarith
    have hnear : ∀ m, 0 < m → ∃ d, 0 < d ∧ ∀ q ∈ Icc (0 : ℝ) d ×ˢ Icc (-1 : ℝ) 1, M q < m := by
      intro m hm
      obtain ⟨d, hd, -, h⟩ := exists_depth_forall_level hψ false hwall (ls := 1 / 3 + m)
        (show 1 / 3 < 1 / 3 + m by linarith)
      refine ⟨d, hd, fun q hq => ?_⟩
      have h1 : (chartLevel ψ q + 1) / 3 < 1 / 3 + m := h q hq
      rw [hM']
      linarith
    obtain ⟨mg, ξ, d, hmg0, hmgs, hξ, h1, h2, h3, h4⟩ := exists_level_of_strictMonoOn hρ₀ hc h0
      hmono hfar hnear (show 0 < ls - 1 / 3 by linarith)
      (show ls - 1 / 3 < lam₀ - 1 / 3 by linarith)
    refine ⟨1 / 3 + mg, ξ, d, ?_, hξ, fun bb => ⟨(h1 bb).1, (h1 bb).2.1, ?_⟩,
      fun bb e he => ?_, fun bb e he => ?_, fun q hq => ?_⟩
    · change 1 / 3 < 1 / 3 + mg ∧ 1 / 3 + mg < ls
      constructor <;> linarith
    · have h := (h1 bb).2.2
      rw [hM'] at h
      linarith
    · have h := h2 bb e he
      rw [hM'] at h
      change (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 ≤ 1 / 3 + mg
      linarith
    · have h := h3 bb e he
      rw [hM'] at h
      change 1 / 3 + mg < (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3
      linarith
    · have h := h4 q hq
      rw [hM'] at h
      change (chartLevel ψ q + 1) / 3 < 1 / 3 + mg
      linarith
  · have hw : ((ψ 0).1 : ℝ) = 1 := hwall
    have hM' : ∀ q, M q = 2 / 3 - (chartLevel ψ q + 1) / 3 := by
      intro q
      rw [hM, hw]
      ring
    obtain ⟨hls1, hls2⟩ : lam₀ < ls ∧ ls < 2 / 3 := hls
    have hfar : ∀ q ∈ Icc ρ₀ (231 / 100 : ℝ) ×ˢ Icc (-1 : ℝ) 1, 2 / 3 - lam₀ ≤ M q := by
      intro q hq
      have h : (chartLevel ψ q + 1) / 3 ≤ lam₀ := hlev q hq
      rw [hM']
      linarith
    have hnear : ∀ m, 0 < m → ∃ d, 0 < d ∧ ∀ q ∈ Icc (0 : ℝ) d ×ˢ Icc (-1 : ℝ) 1, M q < m := by
      intro m hm
      obtain ⟨d, hd, -, h⟩ := exists_depth_forall_level hψ true hwall (ls := 2 / 3 - m)
        (show 2 / 3 - m < 2 / 3 by linarith)
      refine ⟨d, hd, fun q hq => ?_⟩
      have h1 : 2 / 3 - m < (chartLevel ψ q + 1) / 3 := h q hq
      rw [hM']
      linarith
    obtain ⟨mg, ξ, d, hmg0, hmgs, hξ, h1, h2, h3, h4⟩ := exists_level_of_strictMonoOn hρ₀ hc h0
      hmono hfar hnear (show 0 < 2 / 3 - ls by linarith)
      (show 2 / 3 - ls < 2 / 3 - lam₀ by linarith)
    refine ⟨2 / 3 - mg, ξ, d, ?_, hξ, fun bb => ⟨(h1 bb).1, (h1 bb).2.1, ?_⟩,
      fun bb e he => ?_, fun bb e he => ?_, fun q hq => ?_⟩
    · change ls < 2 / 3 - mg ∧ 2 / 3 - mg < 2 / 3
      constructor <;> linarith
    · have h := (h1 bb).2.2
      rw [hM'] at h
      linarith
    · have h := h2 bb e he
      rw [hM'] at h
      change 2 / 3 - mg ≤ (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3
      linarith
    · have h := h3 bb e he
      rw [hM'] at h
      change (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 < 2 / 3 - mg
      linarith
    · have h := h4 q hq
      rw [hM'] at h
      change 2 / 3 - mg < (chartLevel ψ q + 1) / 3
      linarith

end Skein.Bigon
