/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.StrandLevel
import Canon.Lemmas.Skein.BigonWallExchange.StrandProfile
import Canon.Lemmas.Skein.BigonWallExchange.SweptFree

/-!
# The segments swept out in straightening the upper strand of a collar are free

The upper strand of the collar of a parametrisation with standard strands, in a picture at a
wall of the strip, is straightened by moving each of its points, at fixed level, to the segment
orthogonal to the wall through the end of the strand.  As long as the depth of the point of the
strand in the chart is small, the segment from the point of the strand to the point of the leg
meets the cores of the collar only at the point of the strand: a core point on the segment is a
point of one of the two strands, of small depth
(`Skein.KRel.IsStrandParam.exists_depth_forall_core_eq_swept`); the lower strand runs at a
smaller height; and the level of the upper strand is injective near the wall, its derivative
having a sign there (`Skein.Bigon.exists_depth_forall_deriv_strandLevel`).

## Main statements

* `Skein.Bigon.injOn_Icc_of_deriv_ne_zero`: a function with a nowhere vanishing derivative on a
  segment is injective on it.
* `Skein.KRel.IsStrandParam.exists_forall_eq_of_core_eq_upper`: a core point of the collar on a
  segment swept out from the upper strand is the point of the strand.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- A function with a nowhere vanishing derivative on a segment is injective on it. -/
theorem injOn_Icc_of_deriv_ne_zero {L : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hLd : ∀ x ∈ Icc x₁ x₂, deriv L x ≠ 0) : InjOn L (Icc x₁ x₂) := by
  have hc : ∀ p q : ℝ, x₁ ≤ p → q ≤ x₂ → ContinuousOn L (Icc p q) := fun p q hp hq x hx =>
    (differentiableAt_of_deriv_ne_zero
      (hLd x ⟨hp.trans hx.1, hx.2.trans hq⟩)).continuousAt.continuousWithinAt
  intro p hp q hq hpq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨r, hr, hr0⟩ := exists_deriv_eq_zero h (hc p q hp.1 hq.2) hpq
    exact hLd r ⟨hp.1.trans hr.1.le, hr.2.le.trans hq.2⟩ hr0
  · obtain ⟨r, hr, hr0⟩ := exists_deriv_eq_zero h (hc q p hq.1 hp.2) hpq.symm
    exact hLd r ⟨hq.1.trans hr.1.le, hr.2.le.trans hp.2⟩ hr0

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}

/-- **The segments swept out from the upper strand of a collar are free.**  Let `(c, a)` be a
parametrisation with standard strands, of the speeds `20`, in the picture `(ψ, f)` at the wall
`r`, and let `[y₀, y₁] × [h₀, h₁]` be a rectangle of the wall as in `exists_gapRect`.  Then
there are a depth `ρ` and a width `δ₀` such that, for every width `δ ≤ δ₀` for which the free
region of the collar meets its cores only along the two strands, and every distance `τ` of
`[1/16, 3/4]` from the end of the upper strand at which the depth `20 · collarParam δ 1 τ` is at
most `ρ`: a core point of the collar on the segment at the level of the point of the upper
strand at the distance `τ`, from this point to the point over the end of the strand at the
height `f 1`, is this point of the strand. -/
theorem _root_.Skein.KRel.IsStrandParam.exists_forall_eq_of_core_eq_upper
    (hs : IsStrandParam orientation ψ f c a ju jl eu el μu μl) (hμu : μu = 20) (hμl : μl = 20)
    (r : Bool) (hwall : ((ψ 0).1 : ℝ) = wallX r) {y₀ y₁ h₀ h₁ : ℝ}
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
        20 * collarParam δ 1 τ ≤ ρ → ∀ v ∈ Icc (0 : ℝ) 1,
          core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s =
            stripPt (strandLevel ψ 20 δ (-1) τ)
              (strandSecond ψ 20 δ (-1) τ +
                v * ((ψ (halfPlanePt 0 (-1))).2 - strandSecond ψ 20 δ (-1) τ))
              (upperHeight f 20 δ (τ, 0) + v * (f 1 - upperHeight f 20 δ (τ, 0))) →
          k = Sum.inr ju ∧ s = fromEnd eu τ := by
  subst hμu hμl
  have hψ := hs.chart
  have hfm : StrictMono f := strictMono_of_deriv_pos hs.height.2
  obtain ⟨ρ₁, hρ₁, -, hmono⟩ := exists_depth_forall_deriv_strandLevel hψ
    (b := -1) (by norm_num)
  obtain ⟨ρ, δ₀, hρ, hρle, hδ₀, hδ₀1, hsw⟩ := hs.exists_depth_forall_core_eq_swept r hwall hy₀ hy₁
    hh₀ hh₁ htrace (ρ₁ := min ρ₁ (1 / 2)) (lt_min hρ₁ (by norm_num))
    ((min_le_right _ _).trans (by norm_num))
  have hρ₁' : ρ ≤ ρ₁ := hρle.trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 / 2 := hρle.trans (min_le_right _ _)
  refine ⟨ρ, δ₀, hρ, hρ2, hδ₀, hδ₀1, fun δ hδ hF1 k s hsk τ hτ hd v hv hcore => ?_⟩
  simp only [strandLevel, strandSecond, upperHeight, zero_div, add_zero] at hcore
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2.trans hδ₀1⟩
  have hδ1 : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans hδ₀1⟩
  have hτ34 : τ ∈ Icc (0 : ℝ) (3 / 4) := ⟨by linarith [hτ.1], hτ.2⟩
  have hκ0 : 0 ≤ collarParam δ 1 τ := (collarParam_mem hδI 1 ⟨hτ34.1, by linarith [hτ.2]⟩).1
  -- the shift of the point of the strand
  have hcs : collarShift τ ∈ Icc (0 : ℝ) (3 / 4) := by
    refine ⟨(collarShift_mem hτ34.1).1, ?_⟩
    rcases le_or_gt τ (1 / 8) with h8 | h8
    · rw [collarShift_of_le h8]
      linarith [hτ.1]
    · linarith [collarShift_lt_half h8]
  -- the heights of the segment lie above the height of the lower strand
  have hsT : 0 < Real.smoothTransition (1 - 20 * collarParam δ 1 τ) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have hH0 : f 0 < f (Real.smoothTransition (1 - 20 * collarParam δ 1 τ)) := hfm hsT
  have hH1 : f (Real.smoothTransition (1 - 20 * collarParam δ 1 τ)) ≤ f 1 :=
    hfm.monotone (Real.smoothTransition.le_one _)
  have hhh : f 0 < f (Real.smoothTransition (1 - 20 * collarParam δ 1 τ)) +
        v * (f 1 - f (Real.smoothTransition (1 - 20 * collarParam δ 1 τ))) ∧
      f (Real.smoothTransition (1 - 20 * collarParam δ 1 τ)) +
        v * (f 1 - f (Real.smoothTransition (1 - 20 * collarParam δ 1 τ))) ≤ f 1 := by
    constructor <;> nlinarith [hv.1, hv.2]
  have hcore' := hcore
  rw [hwall] at hcore'
  rcases hsw δ hδ hF1 k s hsk (-1) ⟨le_rfl, by norm_num⟩ (20 * collarParam δ 1 τ)
      ⟨by positivity, hd⟩ (collarShift τ) hcs v hv _ ⟨hhh.1.le, hhh.2⟩ hcore' with
    ⟨rfl, τ', hτ', rfl, hd'⟩ | ⟨rfl, τ', hτ', rfl, hd'⟩
  · -- the upper strand: the level is injective
    refine ⟨rfl, ?_⟩
    have hd5 : 20 * collarParam δ 1 τ' ≤ 5 / 2 :=
      hd'.trans ((min_le_right _ _).trans (by norm_num))
    have hlev01 : ∀ t : ℝ, 0 ≤ t → (((ψ (halfPlanePt (20 * collarParam δ 1 t) (-1))).1 : ℝ) -
        (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift t + 1) / 3 ∈ Icc (0 : ℝ) 1 := by
      intro t ht
      have h1 := (ψ (halfPlanePt (20 * collarParam δ 1 t) (-1))).1.2
      have h2 := collarShift_mem ht
      rw [hwall]
      cases r
      · simp only [wallX, cond_false]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · simp only [wallX, cond_true]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [core_inr, hs.collarArc_upper hδI hτ' hd5 (by norm_num : |(0 : ℝ)| ≤ 1 / 2),
      fst_halfPlanePt_eq hψ (-1)] at hcore
    have hcoords := congrArg coords hcore
    rw [coords_stripPt (hlev01 τ' hτ'.1), coords_stripPt (hlev01 τ hτ34.1)] at hcoords
    have hlev := (Prod.mk.inj hcoords).1
    have hinj : InjOn (fun t => (((ψ (halfPlanePt (20 * collarParam δ 1 t) (-1))).1 : ℝ) -
        (1 - 2 * ((ψ 0).1 : ℝ)) * collarShift t + 1) / 3) (Icc (min τ τ') (max τ τ')) := by
      refine injOn_Icc_of_deriv_ne_zero fun t ht h0 => ?_
      have ht34 : t ∈ Icc (0 : ℝ) (3 / 4) :=
        ⟨(le_min hτ34.1 hτ'.1).trans ht.1, ht.2.trans (max_le hτ34.2 hτ'.2)⟩
      have hdt : 20 * collarParam δ 1 t ≤ ρ₁ := by
        have hm := monotone_collarParam hδI 1 ht.2
        rcases max_cases τ τ' with ⟨he, -⟩ | ⟨he, -⟩
        · rw [he] at hm
          linarith
        · rw [he] at hm
          linarith [min_le_left ρ₁ (1 / 2 : ℝ)]
      have hpos := hmono δ hδ1 20 (by norm_num) t ht34 hdt
      rw [h0, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have hττ : τ' = τ :=
      hinj ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩ hlev
    rw [hττ]
  · -- the lower strand runs at the height `f 0`
    exfalso
    rw [core_inr, hs.collarArc_lower hδI hτ'
      (hd'.trans ((min_le_right _ _).trans (by norm_num))) (by norm_num : |(0 : ℝ)| ≤ 1 / 2)]
      at hcore
    have hht : f (0 / 4) = f (Real.smoothTransition (1 - 20 * collarParam δ 1 τ)) +
        v * (f 1 - f (Real.smoothTransition (1 - 20 * collarParam δ 1 τ))) :=
      congrArg Prod.snd hcore
    rw [zero_div] at hht
    linarith [hhh.1]

end Skein.Bigon
