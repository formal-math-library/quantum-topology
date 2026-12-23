/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.FreeRegion
import Canon.Lemmas.Skein.BigonWallExchange.CollarStrands

/-!
# The segments swept out by the straightening of the strands of a collar are free

The two strands of the collar of a parametrisation with standard strands, in a picture at a
wall of the strip, are straightened by moving each point of a strand, at fixed level, to the
segment orthogonal to the wall through the end of the strand.  The points swept out lie, as
long as the depth of the point of the strand in the chart is small, in the free region of the
collar: in the box at the wall over a rectangle of the wall in the gap of the ends, or in the
squeeze of the part of the half-ball of the picture near the wall.  So a point of a core of the
collar which is swept out is a point of one of the two strands, of small depth.

## Main statements

* `Skein.Bigon.exists_depth_forall_swept_mem`: the swept points lie in the box at the wall, or
  they are squeezed points of the part of the half-ball near the wall.
* `Skein.KRel.IsStrandParam.exists_depth_forall_core_eq_swept`: a point of a core of the collar
  which is swept out is a point of one of the two strands, of small depth.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- The squeeze onto the middle third of the point with given coordinates. -/
theorem collarPt_stripPt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y h : ℝ) :
    collarPt (stripPt x y h) = stripPt ((x + 1) / 3) y h := by
  have h3 : (x + 1) / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine coords_injective ?_
  rw [coords_collarPt, coords_stripPt hx, coords_stripPt h3]
  simp only [squeezeMap, squeeze]
  norm_num

/-- **The swept points lie in the free region.**  Let `[y₀, y₁] × [h₀, h₁]` be a rectangle of
the wall `r`, inside the trace of the half-ball of the picture `(ψ, f)`, with the segment
between the two ends of the picture in its interior.  For every `β > 0` there is a depth `ρ`
such that a point at the level of the point of depth `d ≤ ρ` of a line `x₁ = b` of the chart,
slid towards the wall by `cs ≤ 3/4` and squeezed, whose second coordinate lies between those of
this point and of the end of the line, at a height of `[f 0, f 1]`, is a point of the open box
at the wall over the rectangle, beyond the middle third, or the squeeze of a point of the part
`x₀ ≤ β` of the half-ball. -/
theorem exists_depth_forall_swept_mem (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) (r : Bool) (hwall : ((ψ 0).1 : ℝ) = wallX r) {y₀ y₁ h₀ h₁ : ℝ}
    (hy₀ : y₀ < min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2)
    (hy₁ : max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 < y₁) (hh₀ : h₀ < f 0)
    (hh₁ : f 1 < h₁)
    (htrace : ∀ e ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁, ∃ b h : ℝ, |b| < 3 ∧ |h| < 3 ∧
      e = ((ψ (halfPlanePt 0 b)).2, f h)) {β : ℝ} (hβ : 0 < β) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b ∈ Icc (-1 : ℝ) 1, ∀ d ∈ Icc (0 : ℝ) ρ, ∀ cs ∈ Icc (0 : ℝ) (3 / 4),
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ hh ∈ Icc (f 0) (f 1),
        (stripPt ((((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3)
            ((ψ (halfPlanePt d b)).2 + v * ((ψ (halfPlanePt 0 b)).2 - (ψ (halfPlanePt d b)).2))
            hh ∈ collarWallBox r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) ∧
          cond r (2 / 3 < (((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3)
            ((((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3 < 1 / 3)) ∨
        ∃ p ∈ Prod.map ψ f '' (standardHalfBall ∩ {q | q.1.1 0 ≤ β}),
          stripPt ((((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3)
            ((ψ (halfPlanePt d b)).2 + v * ((ψ (halfPlanePt 0 b)).2 - (ψ (halfPlanePt d b)).2))
            hh = collarPt p := by
  obtain ⟨η, hη, hbox⟩ := exists_wallBox_subset_image_standardHalfBall hψ hf
    (isCompact_Icc.prod isCompact_Icc) htrace hβ
  obtain ⟨ρ, hρ, hin⟩ := exists_depth_forall_mem_rect hψ hy₀ hy₁ hη
  refine ⟨ρ, hρ, fun b hb d hd cs hcs v hv hh hhh => ?_⟩
  obtain ⟨hyd, hxd⟩ := hin d hd b hb
  obtain ⟨hy0, -⟩ := hin 0 ⟨le_rfl, hρ.le⟩ b hb
  set px : ℝ := ((ψ (halfPlanePt d b)).1 : ℝ) with hpx
  have hpx01 : px ∈ Icc (0 : ℝ) 1 := (ψ (halfPlanePt d b)).1.2
  set y : ℝ := (ψ (halfPlanePt d b)).2 + v * ((ψ (halfPlanePt 0 b)).2 - (ψ (halfPlanePt d b)).2)
    with hy
  -- the second coordinate and the height lie in the rectangle
  have hyK : y ∈ Icc y₀ y₁ := by
    have e : y = (1 - v) * (ψ (halfPlanePt d b)).2 + v * (ψ (halfPlanePt 0 b)).2 := by
      rw [hy]
      ring
    rw [e]
    constructor
    · nlinarith [hyd.1, hy0.1, hv.1, hv.2]
    · nlinarith [hyd.2, hy0.2, hv.1, hv.2]
  have hhK : hh ∈ Icc h₀ h₁ := ⟨by linarith [hhh.1], by linarith [hhh.2]⟩
  rw [hwall] at hxd
  cases r
  · -- the left wall
    have hω : wallX false = 0 := rfl
    rw [hω] at hxd ⊢
    rw [sub_zero, abs_of_nonneg hpx01.1] at hxd
    simp only [mul_zero, sub_zero, one_mul, cond_false]
    rcases lt_or_ge (px - cs) 0 with hneg | hpos
    · left
      have hlv : (px - cs + 1) / 3 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hpx01.1, hcs.2], by linarith [hpx01.2, hcs.1]⟩
      refine ⟨⟨?_, ?_⟩, by linarith⟩
      · change 0 < (((stripPt ((px - cs + 1) / 3) y hh).1.1 : ℝ)) ∧
          (((stripPt ((px - cs + 1) / 3) y hh).1.1 : ℝ)) < 1 / 3
        rw [show (((stripPt ((px - cs + 1) / 3) y hh).1.1 : ℝ)) = (px - cs + 1) / 3 from
          congrArg Prod.fst (coords_stripPt hlv y hh)]
        exact ⟨by linarith [hpx01.1, hcs.2], by linarith⟩
      · exact ⟨hyK, hhK⟩
    · right
      have hl : px - cs ∈ Icc (0 : ℝ) 1 := ⟨hpos, by linarith [hpx01.2, hcs.1]⟩
      refine ⟨stripPt (px - cs) y hh, hbox _ ?_ ⟨hyK, hhK⟩, (collarPt_stripPt hl y hh).symm⟩
      rw [show (((stripPt (px - cs) y hh).1.1 : ℝ)) = px - cs from
        congrArg Prod.fst (coords_stripPt hl y hh), hwall, hω, sub_zero, abs_of_nonneg hpos]
      linarith [hcs.1]
  · -- the right wall
    have hω : wallX true = 1 := rfl
    rw [hω] at hxd ⊢
    have hxd' : 1 - px < η := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hpx01.2])] at hxd
      exact hxd
    simp only [cond_true]
    have e : px - (1 - 2 * 1) * cs + 1 = px + cs + 1 := by ring
    rw [e]
    rcases lt_or_ge 1 (px + cs) with hbig | hsmall
    · left
      have hlv : (px + cs + 1) / 3 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hpx01.1, hcs.1], by linarith [hpx01.2, hcs.2]⟩
      refine ⟨⟨?_, ?_⟩, by linarith⟩
      · change 2 / 3 < (((stripPt ((px + cs + 1) / 3) y hh).1.1 : ℝ)) ∧
          (((stripPt ((px + cs + 1) / 3) y hh).1.1 : ℝ)) < 1
        rw [show (((stripPt ((px + cs + 1) / 3) y hh).1.1 : ℝ)) = (px + cs + 1) / 3 from
          congrArg Prod.fst (coords_stripPt hlv y hh)]
        exact ⟨by linarith, by linarith [hpx01.2, hcs.2]⟩
      · exact ⟨hyK, hhK⟩
    · right
      have hl : px + cs ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hpx01.1, hcs.1], hsmall⟩
      refine ⟨stripPt (px + cs) y hh, hbox _ ?_ ⟨hyK, hhK⟩, (collarPt_stripPt hl y hh).symm⟩
      rw [show (((stripPt (px + cs) y hh).1.1 : ℝ)) = px + cs from
        congrArg Prod.fst (coords_stripPt hl y hh), hwall, hω, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      linarith [hcs.1]

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}

/-- **A core point of the collar which is swept out is a point of a strand of small depth.**
Let `(c, a)` be a parametrisation with standard strands in the picture `(ψ, f)` at the wall
`r`, and `[y₀, y₁] × [h₀, h₁]` a rectangle of the wall as in `exists_gapRect`.  For every depth
`ρ₁` there are a depth `ρ ≤ ρ₁` and a width `δ₀` such that, for every width `δ ≤ δ₀` for which
the free region of the collar meets its cores only along the two strands, a point of a core of
the collar which is a swept point of depth at most `ρ` (`exists_depth_forall_swept_mem`) is a
point of one of the two strands, at a distance `τ ≤ 3/4` from its end and of depth at most
`ρ₁` in the chart. -/
theorem _root_.Skein.KRel.IsStrandParam.exists_depth_forall_core_eq_swept
    (hs : IsStrandParam orientation ψ f c a ju jl eu el μu μl) (r : Bool)
    (hwall : ((ψ 0).1 : ℝ) = wallX r) {y₀ y₁ h₀ h₁ : ℝ}
    (hy₀ : y₀ < min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2)
    (hy₁ : max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 < y₁) (hh₀ : h₀ < f 0)
    (hh₁ : f 1 < h₁)
    (htrace : ∀ e ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁, ∃ b h : ℝ, |b| < 3 ∧ |h| < 3 ∧
      e = ((ψ (halfPlanePt 0 b)).2, f h)) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁' : ρ₁ ≤ 231 / 100) :
    ∃ ρ δ₀ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s ∈
          collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) ∪
            collarWallBox r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) →
        (k = Sum.inr ju ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd eu τ ∧
          (τ ≤ 1 / 4 ∨ μu * collarParam δ 1 τ ≤ 231 / 100)) ∨
        (k = Sum.inr jl ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd el τ ∧
          (τ ≤ 1 / 4 ∨ μl * collarParam δ 1 τ ≤ 231 / 100))) →
      ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ b ∈ Icc (-1 : ℝ) 1, ∀ d ∈ Icc (0 : ℝ) ρ,
        ∀ cs ∈ Icc (0 : ℝ) (3 / 4), ∀ v ∈ Icc (0 : ℝ) 1, ∀ hh ∈ Icc (f 0) (f 1),
        core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s =
          stripPt ((((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * wallX r) * cs + 1) / 3)
            ((ψ (halfPlanePt d b)).2 + v * ((ψ (halfPlanePt 0 b)).2 - (ψ (halfPlanePt d b)).2))
            hh →
        (k = Sum.inr ju ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd eu τ ∧
          μu * collarParam δ 1 τ ≤ ρ₁) ∨
        (k = Sum.inr jl ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd el τ ∧
          μl * collarParam δ 1 τ ≤ ρ₁) := by
  have hψ := hs.chart
  have hf := hs.height
  have hμu : 0 < μu := lt_of_lt_of_le (by norm_num) hs.speed_upper
  have hμl : 0 < μl := lt_of_lt_of_le (by norm_num) hs.speed_lower
  obtain ⟨ρ, hρ, hswept⟩ := exists_depth_forall_swept_mem hψ hf r hwall hy₀ hy₁ hh₀ hh₁ htrace hρ₁
  refine ⟨min ρ ρ₁, min 1 (min (ρ₁ / μu) (ρ₁ / μl)), lt_min hρ hρ₁, min_le_right _ _,
    lt_min one_pos (lt_min (div_pos hρ₁ hμu) (div_pos hρ₁ hμl)), min_le_left _ _,
    fun δ hδ hF1 k s hsk b hb d hd cs hcs v hv hh hhh hcore => ?_⟩
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2.trans (min_le_left _ _)⟩
  have hδu : μu * δ ≤ ρ₁ := by
    have := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hμu, mul_comm] at this
  have hδl : μl * δ ≤ ρ₁ := by
    have := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hμl, mul_comm] at this
  have hsw := hswept b hb d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩ cs hcs v hv hh hhh
  rw [← hcore] at hsw
  -- the point lies in the free region
  have hfree : core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s ∈
      collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) ∪
        collarWallBox r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
    rcases hsw with ⟨hbox, -⟩ | ⟨p, ⟨z, ⟨hzB, hzβ⟩, rfl⟩, hp⟩
    · exact Or.inr hbox
    · exact Or.inl ⟨_, ⟨z, ⟨hzB, le_trans hzβ hρ₁'⟩, rfl⟩, hp.symm⟩
  -- a squeezed point of a line of the chart which is swept out has a small depth
  have key : ∀ (b' d' g : ℝ), |b'| ≤ 3 → 0 ≤ d' → d' ≤ 231 / 100 → g ∈ Icc (-3 : ℝ) 3 →
      core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s =
        stripPt ((((ψ (halfPlanePt d' b')).1 : ℝ) + 1) / 3) (ψ (halfPlanePt d' b')).2 (f g) →
      d' ≤ ρ₁ := by
    intro b' d' g hb' hd'0 hd' hg heq
    have hz' : ((halfPlanePt d' b', g) : EuclideanHalfSpace 2 × ℝ) ∈ standardHalfBall :=
      ⟨halfPlanePt_mem_standardHalfDisc (by linarith) hb', hg⟩
    have hsq : core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s =
        collarPt (Prod.map ψ f (halfPlanePt d' b', g)) := by
      rw [heq, ← collarPt_stripPt (ψ (halfPlanePt d' b')).1.2]
      exact congrArg collarPt (stripPt_coords (Prod.map ψ f (halfPlanePt d' b', g)))
    rcases hsw with ⟨hbox, -⟩ | ⟨p, ⟨z, ⟨hzB, hzβ⟩, rfl⟩, hp⟩
    · -- the box at the wall lies beyond the middle third
      exfalso
      have hlev := coords_collarPt_fst_mem (Prod.map ψ f (halfPlanePt d' b', g))
      rw [← hsq] at hlev
      have hbox' := hbox.1
      change (coords _).1 ∈ Icc (1 / 3 : ℝ) (2 / 3) at hlev
      cases r
      · simp only [cond_false] at hbox'
        exact absurd hbox'.2 (not_lt.2 hlev.1)
      · simp only [cond_true] at hbox'
        exact absurd hbox'.1 (not_lt.2 hlev.2)
    · have hzz : z = (halfPlanePt d' b', g) :=
        injOn_prodMap_standardHalfBall hψ.2.2.1 (strictMono_of_deriv_pos hf.2).injective hzB hz'
          (collarPt_injective (hp.symm.trans hsq))
      have h0 : z.1.1 0 = d' := by
        rw [hzz]
        exact (halfPlanePt_val_zero d' b').trans (max_eq_left hd'0)
      rw [← h0]
      exact hzβ
  rcases hF1 k s hsk hfree with ⟨hk, τ, hτ, hsτ, hdep⟩ | ⟨hk, τ, hτ, hsτ, hdep⟩
  · refine Or.inl ⟨hk, τ, hτ, hsτ, ?_⟩
    have hκ0 : 0 ≤ collarParam δ 1 τ := (collarParam_mem hδI 1 ⟨hτ.1, by linarith [hτ.2]⟩).1
    rcases le_or_gt τ (1 / 4) with hq | hq
    · rw [collarParam_time_one_of_le_quarter δ hq]
      have h1 : δ * collarStep τ ≤ δ := mul_le_of_le_one_right hδ.1.le (collarStep_mem τ).2
      exact (mul_le_mul_of_nonneg_left h1 hμu.le).trans hδu
    · have hd' : μu * collarParam δ 1 τ ≤ 231 / 100 := hdep.resolve_left (not_le.2 hq)
      refine key (-1) _ (Real.smoothTransition (1 - μu * collarParam δ 1 τ) + 0 / 4)
        (by norm_num) (mul_nonneg hμu.le hκ0) hd' ?_ ?_
      · have h0 := Real.smoothTransition.nonneg (1 - μu * collarParam δ 1 τ)
        have h1 := Real.smoothTransition.le_one (1 - μu * collarParam δ 1 τ)
        exact ⟨by linarith, by linarith⟩
      · subst hk
        rw [hsτ, core_inr, hs.collarArc_upper hδI hτ (by linarith)
          (by norm_num : |(0 : ℝ)| ≤ 1 / 2), collarShift_of_ge hq.le, mul_zero, sub_zero]
  · refine Or.inr ⟨hk, τ, hτ, hsτ, ?_⟩
    have hκ0 : 0 ≤ collarParam δ 1 τ := (collarParam_mem hδI 1 ⟨hτ.1, by linarith [hτ.2]⟩).1
    rcases le_or_gt τ (1 / 4) with hq | hq
    · rw [collarParam_time_one_of_le_quarter δ hq]
      have h1 : δ * collarStep τ ≤ δ := mul_le_of_le_one_right hδ.1.le (collarStep_mem τ).2
      exact (mul_le_mul_of_nonneg_left h1 hμl.le).trans hδl
    · have hd' : μl * collarParam δ 1 τ ≤ 231 / 100 := hdep.resolve_left (not_le.2 hq)
      refine key 1 _ (0 / 4) (by norm_num) (mul_nonneg hμl.le hκ0) hd' ⟨by norm_num, by norm_num⟩ ?_
      subst hk
      rw [hsτ, core_inr, hs.collarArc_lower hδI hτ (by linarith)
        (by norm_num : |(0 : ℝ)| ≤ 1 / 2), collarShift_of_ge hq.le, mul_zero, sub_zero]


end Skein.Bigon
