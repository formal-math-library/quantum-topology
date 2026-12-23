/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.StrandLevel
import Canon.Lemmas.Skein.BigonWallExchange.StrandProfile
import Canon.Lemmas.Skein.BigonWallExchange.SweptFree

/-!
# The segments swept out by the straightening of the lower strand are free

The lower strand of the collar of a parametrisation with standard strands, in a picture at a
wall of the strip, is straightened by moving each of its points, at fixed level and at the
height `f 0`, to the segment orthogonal to the wall through the end of the strand.  As long as
the depth of the point of the strand in the chart is small, a point of a core of the collar
which is swept out from it is this point of the strand: it is a point of a strand of small
depth (`Skein.KRel.IsStrandParam.exists_depth_forall_core_eq_swept`); the upper strand is
higher there; and along the lower strand the level is strictly monotone near the wall
(`Skein.Bigon.exists_depth_forall_deriv_strandLevel`).

## Main statements

* `Skein.Bigon.eq_of_strandLevel_eq`: two points of small depth of a strand of a collar with
  the same level are equal.
* `Skein.KRel.IsStrandParam.exists_forall_eq_of_core_eq_lower`: the swept segments of the lower
  strand meet the cores of the collar only at the lower strand.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- **The level decides along a strand near the wall.**  Let the level of the collar of a line
`x₁ = b` of the chart move away from the wall at a nonzero rate as long as the depth is at most
`ρ₁` (`exists_depth_forall_deriv_strandLevel`).  Then two points of the collar of the line, at
distances at most `3/4` from its end and of depths at most `ρ₁`, which have the same level, are
equal. -/
theorem eq_of_strandLevel_eq {b δ μ ρ₁ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (hμ : 0 < μ)
    (hmono : ∀ τ ∈ Icc (0 : ℝ) (3 / 4), μ * collarParam δ 1 τ ≤ ρ₁ →
      0 < (1 - 2 * ((ψ 0).1 : ℝ)) * deriv (strandLevel ψ μ δ b) τ)
    {τ τ' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (3 / 4)) (hτ' : τ' ∈ Icc (0 : ℝ) (3 / 4))
    (hd : μ * collarParam δ 1 τ ≤ ρ₁) (hd' : μ * collarParam δ 1 τ' ≤ ρ₁)
    (heq : strandLevel ψ μ δ b τ = strandLevel ψ μ δ b τ') : τ = τ' := by
  set L : ℝ → ℝ := strandLevel ψ μ δ b with hL
  set w : ℝ := 1 - 2 * ((ψ 0).1 : ℝ) with hw
  -- between two points of small depth the weighted level is strictly increasing
  have key : ∀ t t' : ℝ, t ∈ Icc (0 : ℝ) (3 / 4) → t' ∈ Icc (0 : ℝ) (3 / 4) →
      μ * collarParam δ 1 t' ≤ ρ₁ → t < t' → w * L t < w * L t' := by
    intro t t' ht ht' hdt' hlt
    have hpos : ∀ x ∈ Icc t t', 0 < w * deriv L x := fun x hx =>
      hmono x ⟨ht.1.trans hx.1, hx.2.trans ht'.2⟩
        ((mul_le_mul_of_nonneg_left (monotone_collarParam hδ 1 hx.2) hμ.le).trans hdt')
    have hdiff : ∀ x ∈ Icc t t', DifferentiableAt ℝ L x := fun x hx =>
      differentiableAt_of_deriv_ne_zero fun h0 => by
        have := hpos x hx
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this
    have hmonoOn : StrictMonoOn (fun x => w * L x) (Icc t t') := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t t')
        (fun x hx => ((hdiff x hx).const_mul w).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      have hx' : x ∈ Icc t t' := ⟨hx.1.le, hx.2.le⟩
      rw [deriv_const_mul w (hdiff x hx')]
      exact hpos x hx'
    exact hmonoOn (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  have heq' : w * L τ = w * L τ' := congrArg (fun z => w * z) heq
  rcases lt_trichotomy τ τ' with h | h | h
  · exact absurd heq' (key τ τ' hτ hτ' hd' h).ne
  · exact h
  · exact absurd heq'.symm (key τ' τ hτ' hτ hd h).ne

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}

/-- **The swept segments of the lower strand are free.**  Let `(c, a)` be a parametrisation
with standard strands in the picture `(ψ, f)` at the wall `r`, and `[y₀, y₁] × [h₀, h₁]` a
rectangle of the wall as in `exists_gapRect`.  There are a depth `ρ` and a width `δ₀` such that,
for every width `δ ≤ δ₀` for which the free region of the collar meets its cores only along the
two strands, a point of a core of the collar which lies, at the height `f 0`, on the segment
swept out at fixed level from the point of the lower strand at the distance `τ` from its end,
of depth at most `ρ`, to the segment orthogonal to the wall through the end, is this point of
the lower strand. -/
theorem _root_.Skein.KRel.IsStrandParam.exists_forall_eq_of_core_eq_lower
    (hs : IsStrandParam orientation ψ f c a ju jl eu el μu μl) (r : Bool)
    (hwall : ((ψ 0).1 : ℝ) = wallX r) {y₀ y₁ h₀ h₁ : ℝ}
    (hy₀ : y₀ < min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2)
    (hy₁ : max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 < y₁) (hh₀ : h₀ < f 0)
    (hh₁ : f 1 < h₁)
    (htrace : ∀ e ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁, ∃ b h : ℝ, |b| < 3 ∧ |h| < 3 ∧
      e = ((ψ (halfPlanePt 0 b)).2, f h)) :
    ∃ ρ δ₀ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s ∈
          collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) ∪
            collarWallBox r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) →
        (k = Sum.inr ju ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd eu τ ∧
          (τ ≤ 1 / 4 ∨ μu * collarParam δ 1 τ ≤ 231 / 100)) ∨
        (k = Sum.inr jl ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd el τ ∧
          (τ ≤ 1 / 4 ∨ μl * collarParam δ 1 τ ≤ 231 / 100))) →
      ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ τ ∈ Icc (1 / 16 : ℝ) (3 / 4),
        μl * collarParam δ 1 τ ≤ ρ → ∀ v ∈ Icc (0 : ℝ) 1,
        core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s =
          stripPt (strandLevel ψ μl δ 1 τ) (strandSecond ψ μl δ 1 τ +
            v * ((ψ (halfPlanePt 0 1)).2 - strandSecond ψ μl δ 1 τ)) (f 0) →
        k = Sum.inr jl ∧ s = fromEnd el τ := by
  have hψ := hs.chart
  have hf := hs.height
  have hfmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have hμu : 0 < μu := lt_of_lt_of_le (by norm_num) hs.speed_upper
  have hμl : 0 < μl := lt_of_lt_of_le (by norm_num) hs.speed_lower
  obtain ⟨ρ₁, hρ₁, hρ₁', hmono⟩ :=
    exists_depth_forall_deriv_strandLevel hψ (b := 1) (by norm_num)
  obtain ⟨ρ, δ₀, hρ, hρρ₁, hδ₀, hδ₀1, H⟩ := hs.exists_depth_forall_core_eq_swept r hwall hy₀ hy₁
    hh₀ hh₁ htrace hρ₁ (by linarith)
  refine ⟨ρ, δ₀, hρ, hρρ₁.trans hρ₁', hδ₀, hδ₀1,
    fun δ hδ hF1 k s hsk τ hτ hdep v hv hcore => ?_⟩
  have hδ1 : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans hδ₀1⟩
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ1.1.le, hδ1.2⟩
  have hτ0 : τ ∈ Icc (0 : ℝ) (3 / 4) := ⟨by linarith [hτ.1], hτ.2⟩
  have hκ0 : 0 ≤ collarParam δ 1 τ := (collarParam_mem hδI 1 ⟨hτ0.1, by linarith [hτ.2]⟩).1
  -- the slide of the point of the strand
  have hcs : collarShift τ ∈ Icc (0 : ℝ) (3 / 4) := by
    refine ⟨(collarShift_mem hτ0.1).1, ?_⟩
    rcases le_or_gt τ (1 / 4) with hq | hq
    · have h1 := strictAntiOn_collarShift.antitoneOn
        (mem_Iic.2 (by norm_num : (1 / 16 : ℝ) ≤ 1 / 4)) (mem_Iic.2 hq) hτ.1
      rw [collarShift_of_le (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8)] at h1
      linarith
    · rw [collarShift_of_ge hq.le]
      norm_num
  -- the swept point, written out at the wall `r`
  have hcore' := hcore
  unfold strandLevel strandSecond at hcore'
  rw [hwall] at hcore'
  rcases H δ hδ hF1 k s hsk 1 ⟨by norm_num, le_rfl⟩ (μl * collarParam δ 1 τ)
      ⟨mul_nonneg hμl.le hκ0, hdep⟩ (collarShift τ) hcs v hv (f 0)
      ⟨le_rfl, hfmono.monotone zero_le_one⟩ hcore' with
    ⟨hk, τ', hτ', hsτ', hdep'⟩ | ⟨hk, τ', hτ', hsτ', hdep'⟩
  · -- a point of the upper strand of small depth is higher
    exfalso
    subst hk
    rw [hsτ', core_inr, hs.collarArc_upper_eq hδI τ' hτ' (by linarith) 0 (by norm_num)]
      at hcore
    have hht : Real.smoothTransition (1 - μu * collarParam δ 1 τ') + 0 / 4 = 0 :=
      hfmono.injective (congrArg Prod.snd hcore)
    have hpos := Real.smoothTransition.pos_of_pos
      (show 0 < 1 - μu * collarParam δ 1 τ' by linarith)
    linarith
  · -- a point of the lower strand of small depth with the same level
    refine ⟨hk, ?_⟩
    subst hk
    rw [hsτ', core_inr, hs.collarArc_lower_eq hδI τ' hτ' (by linarith) 0 (by norm_num)]
      at hcore
    have hl := congrArg (fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (coords p).1) hcore
    rw [coords_stripPt (strandLevel_mem_Icc ψ μl δ 1 hτ'.1),
      coords_stripPt (strandLevel_mem_Icc ψ μl δ 1 hτ0.1)] at hl
    have hττ : τ' = τ := eq_of_strandLevel_eq hδI hμl (hmono δ hδ1 μl hμl) hτ' hτ0 hdep'
      (hdep.trans hρρ₁) hl
    rw [hsτ', hττ]

end Skein.Bigon
