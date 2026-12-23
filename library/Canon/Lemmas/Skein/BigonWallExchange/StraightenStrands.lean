/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.StraightenEnd
import Canon.Lemmas.Skein.BigonWallExchange.StraightenFree
import Canon.Lemmas.Skein.BigonWallExchange.StraightenFree2
import Canon.Lemmas.Skein.BigonWallExchange.LevelCut
import Canon.Lemmas.Skein.BigonGermValue
import Canon.Lemmas.Skein.BigonCollarGerm
import Canon.Lemmas.Skein.BigonRightRelators
import Canon.Lemmas.Skein.Wall.StrandZone

/-!
# Straightening the two strands of the collar of a picture at a wall

Let `(c, a)` be a parametrisation with standard strands, of the speeds `20`, in a picture
`(ψ, f)` at a wall of the strip.  In the collar of the germ `(c, clampArc a)` the two strands of
the picture leave the wall as straight legs, run through the junctions and then along the
squeezed strands of the chart.  Here they are moved, by two families of germs, onto the curves
obtained by blending, at each level, the second coordinate and the heights of the transversals
with those of the legs, with a weight `θ` of the level which is `1` near the wall and `0` far
from it: near the wall the two strands become straight.

## Main statements

* `Skein.Bigon.exists_straighten_weight`: the levels and the weight, from the chart alone.
* `Skein.Bigon.exists_straighten_two_ends`: two uses of `Skein.Bigon.exists_straighten_end`, for
  two end legs of an arbitrary germ of the strip.
* `Skein.Bigon.straightenPt_readback`: the new arc is `Skein.Bigon.straightenPt` of the old one.
* `Skein.KRel.IsStrandParam.exists_straighten`: the two strands of the collar are straightened.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ} {R : Type*} [CommRing R]

/-! ## The weight of the levels -/

/-- The weight of the levels of the straightening. -/
theorem exists_straighten_weight (hψ : IsOrientedHalfDisc orientation ψ) (r : Bool)
    (hwall : ((ψ 0).1 : ℝ) = wallX r) {lam₀ : ℝ}
    (hlam₀ : cond r (lam₀ < 2 / 3) (1 / 3 < lam₀)) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ₁' : ρ₁ ≤ 5 / 2) :
    ∃ (θ : ℝ → ℝ) (lamb lams ρ₃ : ℝ),
      cond r (lam₀ < lamb ∧ lamb < lams ∧ lams < 2 / 3)
        (1 / 3 < lams ∧ lams < lamb ∧ lamb < lam₀) ∧
      ContDiff ℝ ∞ θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, cond r (x ≤ lamb) (lamb ≤ x) → θ x = 0) ∧
      (∀ x, cond r (lams ≤ x) (x ≤ lams) → θ x = 1) ∧ 0 < ρ₃ ∧
      (∀ b : ℝ, b = -1 ∨ b = 1 → ∀ d ∈ Icc (0 : ℝ) ρ₃, ∀ cs : ℝ, 0 ≤ cs →
        cond r
          (lams ≤ (((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * ((ψ 0).1 : ℝ)) * cs + 1) / 3)
          ((((ψ (halfPlanePt d b)).1 : ℝ) - (1 - 2 * ((ψ 0).1 : ℝ)) * cs + 1) / 3 ≤ lams)) ∧
      ∀ b : ℝ, b = -1 ∨ b = 1 → ∀ d ∈ Icc ρ₁ (5 / 2),
        cond r ((((ψ (halfPlanePt d b)).1 : ℝ) + 1) / 3 < lamb)
          (lamb < (((ψ (halfPlanePt d b)).1 : ℝ) + 1) / 3) := by
  -- the distance from the wall along the two lines
  have hb1 : ∀ b : ℝ, b = -1 ∨ b = 1 → |b| ≤ 1 := by
    rintro b (rfl | rfl) <;> norm_num
  have hD0 : ∀ b : ℝ, ((ψ (halfPlanePt 0 b)).1 : ℝ) - ((ψ 0).1 : ℝ) = 0 := fun b => by
    rw [fst_halfPlanePt_eq hψ b, sub_self]
  -- far points are far from the wall
  have hfar : ∀ b : ℝ, b = -1 ∨ b = 1 → ∃ mb : ℝ, 0 < mb ∧ ∀ d ∈ Icc ρ₁ (5 / 2),
      mb < |((ψ (halfPlanePt d b)).1 : ℝ) - ((ψ 0).1 : ℝ)| := by
    intro b hb
    obtain ⟨ρ₂, hρ₂, hρ₂1, h2⟩ := exists_depth_forall_level_lt hψ (hb1 b hb) hρ₁
    obtain ⟨ρ₂', hρ₂', -, h2'⟩ := exists_depth_forall_level_lt hψ (hb1 b hb) hρ₂
    refine ⟨|((ψ (halfPlanePt ρ₂ b)).1 : ℝ) - ((ψ 0).1 : ℝ)|, ?_, fun d hd =>
      h2 ρ₂ ⟨hρ₂.le, le_rfl⟩ d hd⟩
    have := h2' 0 ⟨le_rfl, hρ₂'.le⟩ ρ₂ ⟨le_rfl, by linarith⟩
    rwa [hD0 b, abs_zero] at this
  obtain ⟨mm, hmm, hfm⟩ := hfar (-1) (Or.inl rfl)
  obtain ⟨mp, hmp, hfp⟩ := hfar 1 (Or.inr rfl)
  -- near points are near the wall
  have hnear : ∀ b : ℝ, ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ d ∈ Icc (0 : ℝ) ρ,
      |((ψ (halfPlanePt d b)).1 : ℝ) - ((ψ 0).1 : ℝ)| < ε := by
    intro b ε hε
    have hc : Continuous fun d : ℝ => |((ψ (halfPlanePt d b)).1 : ℝ) - ((ψ 0).1 : ℝ)| := by
      have h1 : Continuous fun d : ℝ => halfPlanePt d b :=
        continuous_halfPlanePt.comp (continuous_id.prodMk continuous_const)
      exact ((continuous_subtype_val.comp (continuous_fst.comp (hψ.1.continuous.comp h1))).sub
        continuous_const).abs
    have h0 : |((ψ (halfPlanePt 0 b)).1 : ℝ) - ((ψ 0).1 : ℝ)| < ε := by
      rw [hD0 b, abs_zero]
      exact hε
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
      (hc.continuousAt.eventually_lt continuousAt_const h0)
    refine ⟨ρ / 2, by linarith, fun d hd => hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd.1]
    linarith [hd.2]
  have hψ01 : ∀ d b, ((ψ (halfPlanePt d b)).1 : ℝ) ∈ Icc (0 : ℝ) 1 := fun d b =>
    (ψ (halfPlanePt d b)).1.2
  have hθ01 : ∀ θ : ℝ → ℝ, (∀ x, ∃ y, θ x = Real.smoothTransition y) →
      ∀ x, θ x ∈ Icc (0 : ℝ) 1 := by
    intro θ hθ x
    obtain ⟨y, hy⟩ := hθ x
    rw [hy]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  cases r
  · -- the left wall
    have hω : ((ψ 0).1 : ℝ) = 0 := hwall
    simp only [cond_false] at hlam₀ ⊢
    set gb : ℝ := min ((lam₀ - 1 / 3) / 2) (min mm mp / 3) with hgb
    have hgb0 : 0 < gb := lt_min (by linarith) (div_pos (lt_min hmm hmp) (by norm_num))
    have hgb1 : gb ≤ (lam₀ - 1 / 3) / 2 := min_le_left _ _
    have hgb2 : gb ≤ min mm mp / 3 := min_le_right _ _
    have hgbm : 3 * gb ≤ mm := by linarith [min_le_left mm mp]
    have hgbp : 3 * gb ≤ mp := by linarith [min_le_right mm mp]
    obtain ⟨ρm, hρm, hnm⟩ := hnear (-1) (3 * (gb / 2)) (by positivity)
    obtain ⟨ρp, hρp, hnp⟩ := hnear 1 (3 * (gb / 2)) (by positivity)
    refine ⟨fun x => Real.smoothTransition ((1 / 3 + gb - x) / (gb / 2)), 1 / 3 + gb,
      1 / 3 + gb / 2, min ρm ρp, ⟨by linarith, by linarith, by linarith⟩, ?_,
      hθ01 _ fun x => ⟨_, rfl⟩, fun x hx => ?_, fun x hx => ?_, lt_min hρm hρp, ?_, ?_⟩
    · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
    · exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    · refine Real.smoothTransition.one_of_one_le ?_
      rw [le_div_iff₀ (by positivity)]
      linarith
    · rintro b hb d hd cs hcs
      have hlt : |((ψ (halfPlanePt d b)).1 : ℝ) - ((ψ 0).1 : ℝ)| < 3 * (gb / 2) := by
        rcases hb with rfl | rfl
        · exact hnm d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩
        · exact hnp d ⟨hd.1, hd.2.trans (min_le_right _ _)⟩
      rw [hω, sub_zero, abs_of_nonneg (hψ01 d b).1] at hlt
      rw [hω]
      linarith
    · rintro b hb d hd
      have hlt : 3 * gb < |((ψ (halfPlanePt d b)).1 : ℝ) - ((ψ 0).1 : ℝ)| := by
        rcases hb with rfl | rfl
        · exact lt_of_le_of_lt hgbm (hfm d hd)
        · exact lt_of_le_of_lt hgbp (hfp d hd)
      rw [hω, sub_zero, abs_of_nonneg (hψ01 d b).1] at hlt
      linarith
  · -- the right wall
    have hω : ((ψ 0).1 : ℝ) = 1 := hwall
    simp only [cond_true] at hlam₀ ⊢
    set gb : ℝ := min ((2 / 3 - lam₀) / 2) (min mm mp / 3) with hgb
    have hgb0 : 0 < gb := lt_min (by linarith) (div_pos (lt_min hmm hmp) (by norm_num))
    have hgb1 : gb ≤ (2 / 3 - lam₀) / 2 := min_le_left _ _
    have hgb2 : gb ≤ min mm mp / 3 := min_le_right _ _
    have hgbm : 3 * gb ≤ mm := by linarith [min_le_left mm mp]
    have hgbp : 3 * gb ≤ mp := by linarith [min_le_right mm mp]
    obtain ⟨ρm, hρm, hnm⟩ := hnear (-1) (3 * (gb / 2)) (by positivity)
    obtain ⟨ρp, hρp, hnp⟩ := hnear 1 (3 * (gb / 2)) (by positivity)
    have habs : ∀ d b, |((ψ (halfPlanePt d b)).1 : ℝ) - 1| =
        1 - ((ψ (halfPlanePt d b)).1 : ℝ) := fun d b => by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [(hψ01 d b).2])]
    refine ⟨fun x => Real.smoothTransition ((x - (2 / 3 - gb)) / (gb / 2)), 2 / 3 - gb,
      2 / 3 - gb / 2, min ρm ρp, ⟨by linarith, by linarith, by linarith⟩, ?_,
      hθ01 _ fun x => ⟨_, rfl⟩, fun x hx => ?_, fun x hx => ?_, lt_min hρm hρp, ?_, ?_⟩
    · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    · exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    · refine Real.smoothTransition.one_of_one_le ?_
      rw [le_div_iff₀ (by positivity)]
      linarith
    · rintro b hb d hd cs hcs
      have hlt : |((ψ (halfPlanePt d b)).1 : ℝ) - ((ψ 0).1 : ℝ)| < 3 * (gb / 2) := by
        rcases hb with rfl | rfl
        · exact hnm d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩
        · exact hnp d ⟨hd.1, hd.2.trans (min_le_right _ _)⟩
      rw [hω, habs] at hlt
      rw [hω]
      linarith
    · rintro b hb d hd
      have hlt : 3 * gb < |((ψ (halfPlanePt d b)).1 : ℝ) - ((ψ 0).1 : ℝ)| := by
        rcases hb with rfl | rfl
        · exact lt_of_le_of_lt hgbm (hfm d hd)
        · exact lt_of_le_of_lt hgbp (hfp d hd)
      rw [hω, habs] at hlt
      linarith


/-! ## The distance of a given depth, and the end of the window -/

/-- At the distance `1/2` from an end the changed distance of a thin collar is at least
`1/4`. -/
theorem quarter_le_collarParam_half {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2)) :
    1 / 4 ≤ collarParam δ 1 (1 / 2) := by
  have hcore : collarCore (1 / 2) = 1 / 2 := by
    have h := collarCore_one_sub (1 / 2)
    norm_num at h
    linarith
  have h1 : collarParam δ 1 (1 / 2) = δ * collarStep (1 / 2) + (1 - δ) * collarCore (1 / 2) := by
    rw [collarParam_of_half_le δ (by norm_num), Real.smoothTransition.one_of_one_le
      (by norm_num)]
    ring
  rw [h1, hcore]
  nlinarith [(collarStep_mem (1 / 2)).1, hδ.1, hδ.2]

/-- In a thin collar the depth of the points of a strand of speed `20` reaches every value of
`(0, 1/2]` at a distance from the end strictly between `1/4` and `1/2`. -/
theorem exists_collarParam_eq {δ ρ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2)) (hρ : 20 * δ < ρ)
    (hρ' : ρ ≤ 1 / 2) : ∃ T : ℝ, 1 / 4 < T ∧ T < 1 / 2 ∧ 20 * collarParam δ 1 T = ρ := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2.trans (by norm_num)⟩
  have hc : ContinuousOn (fun τ : ℝ => 20 * collarParam δ 1 τ) (Icc (1 / 4 : ℝ) (1 / 2)) :=
    (continuous_const.mul (contDiff_collarParam.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).continuousOn
  have h4 : 20 * collarParam δ 1 (1 / 4) < ρ := by
    rw [collarParam_time_one_of_le_quarter δ le_rfl]
    nlinarith [(collarStep_mem (1 / 4)).2, hδ.1]
  have h2 : ρ < 20 * collarParam δ 1 (1 / 2) := by
    linarith [quarter_le_collarParam_half hδ]
  obtain ⟨T, hT, hTρ⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hc
    ⟨h4.le, h2.le⟩
  have hTρ' : 20 * collarParam δ 1 T = ρ := hTρ
  refine ⟨T, lt_of_le_of_ne hT.1 ?_, lt_of_le_of_ne hT.2 ?_, hTρ'⟩
  · rintro rfl
    exact h4.ne hTρ'
  · rintro rfl
    exact h2.ne' hTρ'

/-- Where the level of a curve is strictly beyond the level up to which a weight vanishes, the
weight vanishes on a window ending there. -/
theorem exists_lt_forall_weight_eq_zero {L θ : ℝ → ℝ} (hL : Continuous L) (r : Bool)
    {lamb T t₀ : ℝ} (hθ0 : ∀ x, cond r (x ≤ lamb) (lamb ≤ x) → θ x = 0)
    (hT : cond r (L T < lamb) (lamb < L T)) (ht₀ : t₀ < T) :
    ∃ T' : ℝ, t₀ < T' ∧ T' < T ∧ ∀ τ ∈ Icc T' T, θ (L τ) = 0 := by
  have hev : ∀ᶠ τ in 𝓝 T, cond r (L τ ≤ lamb) (lamb ≤ L τ) := by
    cases r
    · exact (continuousAt_const.eventually_lt hL.continuousAt hT).mono fun τ h => h.le
    · exact (hL.continuousAt.eventually_lt continuousAt_const hT).mono fun τ h => h.le
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨max ((t₀ + T) / 2) (T - η / 2), lt_of_lt_of_le (by linarith) (le_max_left _ _),
    max_lt (by linarith) (by linarith), fun τ hτ => hθ0 _ (hball ?_)⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hτ.2])]
  linarith [(le_max_right ((t₀ + T) / 2) (T - η / 2)).trans hτ.1]


/-- Two distances smaller than `1/2` from the two ends of an arc are different parameters. -/
theorem fromEnd_ne_of_lt_half {e e' : Bool} (h : e' = !e) {τ τ' : ℝ} (hτ : τ < 1 / 2)
    (hτ' : τ' < 1 / 2) : fromEnd e τ ≠ fromEnd e' τ' := by
  subst h
  intro h'
  cases e <;> simp at h' <;> linarith

/-! ## The straightened point -/

/-- The straightening of the point with given coordinates. -/
theorem straightenPt_stripPt (θ : ℝ → ℝ) (y h : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (y' h' : ℝ) :
    straightenPt θ y h (stripPt x y' h') =
      stripPt x ((1 - θ x) * y' + θ x * y) ((1 - θ x) * h' + θ x * h) := by
  have e : (((stripPt x y' h').1.1 : Icc (0 : ℝ) 1) : ℝ) = x :=
    congrArg Prod.fst (coords_stripPt hx y' h')
  unfold straightenPt
  rw [e]
  rfl

/-- **Reading back a straightened strand.**  Let the arc `j` be, along a set `S` of distances
from its end `e`, a curve with given coordinates, on the straight leg before the distance
`1/16`, and let `A'` be this arc off the distances of `[1/16, T]` and the blend of the arc and
of the leg with the weight `θ` of the level there.  If the weight vanishes on the levels of the
distances beyond `T`, then `A'` is the arc straightened with the weight `θ` along `S`. -/
theorem straightenPt_readback {A' a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {j : Fin m}
    {e : Bool} {L Y θ : ℝ → ℝ} {Hh : ℝ × ℝ → ℝ} {y₁ : ℝ} {h₁ : ℝ → ℝ} {T : ℝ} {S : Set ℝ}
    (hform : ∀ τ ∈ S, ∀ s, |s| ≤ 1 / 2 →
      a j (fromEnd e τ, s) = stripPt (L τ) (Y τ) (Hh (τ, s)))
    (hL01 : ∀ τ ∈ S, L τ ∈ Icc (0 : ℝ) 1)
    (hleg : ∀ τ ∈ S, τ < 1 / 16 → Y τ = y₁ ∧ ∀ s, Hh (τ, s) = h₁ s)
    (hfar : ∀ τ ∈ S, T < τ → θ (L τ) = 0)
    (hoff : ∀ τ ∈ S, τ < 1 / 16 ∨ T < τ → ∀ s, A' j (fromEnd e τ, s) = a j (fromEnd e τ, s))
    (hnew : ∀ τ ∈ Icc (1 / 16 : ℝ) T, ∀ s, |s| ≤ 1 / 6 → A' j (fromEnd e τ, s) =
      stripPt (L τ) (Y τ + θ (L τ) * (y₁ - Y τ)) (Hh (τ, s) + θ (L τ) * (h₁ s - Hh (τ, s)))) :
    ∀ τ ∈ S, ∀ s, |s| ≤ 1 / 6 →
      A' j (fromEnd e τ, s) = straightenPt θ y₁ (h₁ s) (a j (fromEnd e τ, s)) := by
  intro τ hτ s hs'
  have hs2 : |s| ≤ 1 / 2 := by linarith
  rw [hform τ hτ s hs2, straightenPt_stripPt θ y₁ (h₁ s) (hL01 τ hτ)]
  rcases lt_or_ge τ (1 / 16) with h16 | h16
  · obtain ⟨hY, hH⟩ := hleg τ hτ h16
    have e1 : (1 - θ (L τ)) * y₁ + θ (L τ) * y₁ = y₁ := by ring
    have e2 : (1 - θ (L τ)) * h₁ s + θ (L τ) * h₁ s = h₁ s := by ring
    rw [hoff τ hτ (Or.inl h16) s, hform τ hτ s hs2, hY, hH s, e1, e2]
  · rcases le_or_gt τ T with hT | hT
    · have e1 : Y τ + θ (L τ) * (y₁ - Y τ) = (1 - θ (L τ)) * Y τ + θ (L τ) * y₁ := by ring
      have e2 : Hh (τ, s) + θ (L τ) * (h₁ s - Hh (τ, s)) =
          (1 - θ (L τ)) * Hh (τ, s) + θ (L τ) * h₁ s := by ring
      rw [hnew τ ⟨h16, hT⟩ s hs', e1, e2]
    · have h0 := hfar τ hτ hT
      have e1 : (1 - θ (L τ)) * Y τ + θ (L τ) * y₁ = Y τ := by rw [h0]; ring
      have e2 : (1 - θ (L τ)) * Hh (τ, s) + θ (L τ) * h₁ s = Hh (τ, s) := by rw [h0]; ring
      rw [hoff τ hτ (Or.inr hT) s, hform τ hτ s hs2, e1, e2]

/-! ## Two strands of an arbitrary germ -/

/-- **Straightening two end legs.**  Two arcs `ju`, `jl` of a germ of the strip (or the two ends
of one arc) are straightened near their ends `eu`, `el` by two successive uses of
`exists_straighten_end`, on windows of distances smaller than `1/2` from the ends.  The segments
swept out by the second strand have to be free of the cores of the given germ, and of the moved
points of the first strand. -/
theorem exists_straighten_two_ends
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {ju jl : Fin m} {eu el : Bool}
    (hne : ju = jl → el = !eu) {T Tu Tl : ℝ} (hT : T < 1 / 2) (hTu : 1 / 8 < Tu) (hTu' : Tu < T)
    (hTl : 1 / 8 < Tl) (hTl' : Tl < T) {Lu Yu βu Ll Yl βl : ℝ → ℝ} {Hu Hl : ℝ × ℝ → ℝ}
    (hLu : ContDiff ℝ ∞ Lu) (hYu : ContDiff ℝ ∞ Yu) (hHu : ContDiff ℝ ∞ Hu)
    (hβu : ContDiff ℝ ∞ βu) (hβu01 : ∀ τ, βu τ ∈ Icc (0 : ℝ) 1)
    (hβu0 : ∀ τ ∈ Icc Tu T, βu τ = 0)
    (hformu : ∀ τ ∈ Icc (1 / 16 : ℝ) T, ∀ s, |s| ≤ 1 / 2 →
      a ju (endAt eu τ, s) = stripPt (Lu τ) (Yu τ) (Hu (τ, s)))
    (hLu01 : ∀ τ ∈ Icc (1 / 16 : ℝ) T, Lu τ ∈ Ioo (0 : ℝ) 1)
    (hLud : ∀ τ ∈ Icc (1 / 16 : ℝ) T, deriv Lu τ ≠ 0)
    (hHud : ∀ τ ∈ Icc (1 / 16 : ℝ) T, 0 < deriv (fun s => Hu (τ, s)) 0)
    {yu : ℝ} {hu : ℝ → ℝ} (hhu : ContDiff ℝ ∞ hu) (hhud : 0 < deriv hu 0)
    (hstru : ∀ τ ∈ Icc (1 / 16 : ℝ) (1 / 8), Yu τ = yu ∧ ∀ s, Hu (τ, s) = hu s)
    (hfreeu : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ τ ∈ Icc (1 / 16 : ℝ) T,
      ∀ v ∈ Icc (0 : ℝ) 1,
      core c a k s =
        stripPt (Lu τ) (Yu τ + v * (yu - Yu τ)) (Hu (τ, 0) + v * (hu 0 - Hu (τ, 0))) →
      k = Sum.inr ju ∧ s = endAt eu τ)
    (hLl : ContDiff ℝ ∞ Ll) (hYl : ContDiff ℝ ∞ Yl) (hHl : ContDiff ℝ ∞ Hl)
    (hβl : ContDiff ℝ ∞ βl) (hβl01 : ∀ τ, βl τ ∈ Icc (0 : ℝ) 1)
    (hβl0 : ∀ τ ∈ Icc Tl T, βl τ = 0)
    (hforml : ∀ τ ∈ Icc (1 / 16 : ℝ) T, ∀ s, |s| ≤ 1 / 2 →
      a jl (endAt el τ, s) = stripPt (Ll τ) (Yl τ) (Hl (τ, s)))
    (hLl01 : ∀ τ ∈ Icc (1 / 16 : ℝ) T, Ll τ ∈ Ioo (0 : ℝ) 1)
    (hLld : ∀ τ ∈ Icc (1 / 16 : ℝ) T, deriv Ll τ ≠ 0)
    (hHld : ∀ τ ∈ Icc (1 / 16 : ℝ) T, 0 < deriv (fun s => Hl (τ, s)) 0)
    {yl : ℝ} {hl : ℝ → ℝ} (hhl : ContDiff ℝ ∞ hl) (hhld : 0 < deriv hl 0)
    (hstrl : ∀ τ ∈ Icc (1 / 16 : ℝ) (1 / 8), Yl τ = yl ∧ ∀ s, Hl (τ, s) = hl s)
    (hfreel : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ τ ∈ Icc (1 / 16 : ℝ) T,
      ∀ v ∈ Icc (0 : ℝ) 1,
      core c a k s =
        stripPt (Ll τ) (Yl τ + v * (yl - Yl τ)) (Hl (τ, 0) + v * (hl 0 - Hl (τ, 0))) →
      k = Sum.inr jl ∧ s = endAt el τ)
    (hsep : ∀ τ' ∈ Icc (1 / 8 : ℝ) Tu, ∀ τ ∈ Icc (1 / 16 : ℝ) T, ∀ v ∈ Icc (0 : ℝ) 1,
      Hu (τ', 0) + βu τ' * (hu 0 - Hu (τ', 0)) ≠ Hl (τ, 0) + v * (hl 0 - Hl (τ, 0)))
    (w : Rˣ) (b : Bool) :
    ∃ A' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c A' ∧
      (∀ (s t : List ℤˣ) (x : R), IsGermValue w b c a s t x → IsGermValue w b c A' s t x) ∧
      (IsStraightEnded c a → IsStraightEnded c A') ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ¬(j = ju ∧ ∃ τ ∈ Icc (1 / 8 : ℝ) Tu, t = endAt eu τ) →
        ¬(j = jl ∧ ∃ τ ∈ Icc (1 / 8 : ℝ) Tl, t = endAt el τ) →
        ∀ s, A' j (t, s) = a j (t, s)) ∧
      (∀ τ ∈ Icc (1 / 16 : ℝ) T, ∀ s, |s| ≤ 1 / 6 → A' ju (endAt eu τ, s) =
        stripPt (Lu τ) (Yu τ + βu τ * (yu - Yu τ)) (Hu (τ, s) + βu τ * (hu s - Hu (τ, s)))) ∧
      ∀ τ ∈ Icc (1 / 16 : ℝ) T, ∀ s, |s| ≤ 1 / 6 → A' jl (endAt el τ, s) =
        stripPt (Ll τ) (Yl τ + βl τ * (yl - Yl τ)) (Hl (τ, s) + βl τ * (hl s - Hl (τ, s))) := by
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmem : ∀ (e : Bool) (τ : ℝ), τ ∈ Icc (1 / 16 : ℝ) T → endAt e τ ∈ Icc (0 : ℝ) 1 :=
    fun e τ hτ => fromEnd_mem_Icc e ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  -- the first strand
  obtain ⟨C1, A1, hfam1, hC10, hA10, hoff1, hstr1, hnew1⟩ :=
    exists_straighten_end hg ju eu hTu hTu' (by linarith) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) hLu hYu hHu hβu hβu01 hβu0 hformu hLu01 hLud hHud hhu hhud
      hstru hfreeu
  have hC1 : C1 1 = c := by
    funext i p
    exact hoff1 1 h01 (Sum.inl i) p.1 (mem_univ _) (by rintro ⟨h, -⟩; cases h) p.2
  have hA1 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ¬(j = ju ∧ ∃ τ ∈ Icc (1 / 8 : ℝ) Tu, t = endAt eu τ) →
      ∀ s, A1 1 j (t, s) = a j (t, s) := fun j t ht hn s =>
    hoff1 1 h01 (Sum.inr j) t ht (fun h => hn ⟨Sum.inr_injective h.1, h.2⟩) s
  have hg1 := hfam1.isTangleGerm h01
  rw [hC1] at hg1
  -- the second strand
  have hforml1 : ∀ τ ∈ Icc (1 / 16 : ℝ) T, ∀ s, |s| ≤ 1 / 2 →
      A1 1 jl (endAt el τ, s) = stripPt (Ll τ) (Yl τ) (Hl (τ, s)) := by
    intro τ hτ s hs'
    rw [hA1 jl (endAt el τ) (hmem el τ hτ) ?_ s]
    · exact hforml τ hτ s hs'
    · rintro ⟨hj, τ', hτ', e⟩
      exact fromEnd_ne_of_lt_half (hne hj.symm) (by linarith [hτ'.2] : τ' < 1 / 2)
        (by linarith [hτ.2] : τ < 1 / 2) e.symm
  have hfreel1 : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ τ ∈ Icc (1 / 16 : ℝ) T,
      ∀ v ∈ Icc (0 : ℝ) 1,
      core c (A1 1) k s =
        stripPt (Ll τ) (Yl τ + v * (yl - Yl τ)) (Hl (τ, 0) + v * (hl 0 - Hl (τ, 0))) →
      k = Sum.inr jl ∧ s = endAt el τ := by
    intro k s hs τ hτ v hv e
    by_cases hch : k = Sum.inr ju ∧ ∃ τ' ∈ Icc (1 / 8 : ℝ) Tu, s = endAt eu τ'
    · obtain ⟨rfl, τ', hτ', rfl⟩ := hch
      exfalso
      rw [core_inr, hnew1 τ' ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩ 0 (by norm_num)] at e
      exact hsep τ' hτ' τ hτ v hv (congrArg Prod.snd e)
    · refine hfreel k s hs τ hτ v hv ?_
      rw [← e]
      cases k with
      | inl i => rfl
      | inr j => exact (hA1 j s hs (fun h => hch ⟨congrArg Sum.inr h.1, h.2⟩) 0).symm
  obtain ⟨C2, A2, hfam2, hC20, hA20, hoff2, hstr2, hnew2⟩ :=
    exists_straighten_end hg1 jl el hTl hTl' (by linarith) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) hLl hYl hHl hβl hβl01 hβl0 hforml1 hLl01 hLld hHld hhl hhld
      hstrl hfreel1
  have hC2 : C2 1 = c := by
    funext i p
    exact hoff2 1 h01 (Sum.inl i) p.1 (mem_univ _) (by rintro ⟨h, -⟩; cases h) p.2
  have hA2 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ¬(j = jl ∧ ∃ τ ∈ Icc (1 / 8 : ℝ) Tl, t = endAt el τ) →
      ∀ s, A2 1 j (t, s) = A1 1 j (t, s) := fun j t ht hn s =>
    hoff2 1 h01 (Sum.inr j) t ht (fun h => hn ⟨Sum.inr_injective h.1, h.2⟩) s
  refine ⟨A2 1, ?_, fun s t x hv => ?_, fun h0 => ?_, fun j t ht hnu hnl s => ?_,
    fun τ hτ s hs' => ?_, fun τ hτ s hs' => hnew2 τ hτ s (by linarith)⟩
  · have h := hfam2.isTangleGerm h01
    rwa [hC2] at h
  · have h1 : IsGermValue w b (C1 1) (A1 1) s t x :=
      IsGermValue.of_isTangleGermFamily hfam1 (by rw [hC10, hA10]; exact hv)
    rw [hC1] at h1
    have h2 : IsGermValue w b (C2 1) (A2 1) s t x :=
      IsGermValue.of_isTangleGermFamily hfam2 (by rw [hC20, hA20]; exact h1)
    rwa [hC2] at h2
  · have h1 := hstr1 h0
    rw [hC1] at h1
    have h2 := hstr2 h1
    rwa [hC2] at h2
  · rw [hA2 j t ht hnl s, hA1 j t ht hnu s]
  · rw [hA2 ju (endAt eu τ) (hmem eu τ hτ) ?_ s]
    · exact hnew1 τ hτ s (by linarith)
    · rintro ⟨hj, τ', hτ', e⟩
      exact fromEnd_ne_of_lt_half (hne hj) (by linarith [hτ.2] : τ < 1 / 2)
        (by linarith [hτ'.2] : τ' < 1 / 2) e


/-! ## The main theorem -/

theorem _root_.Skein.KRel.IsStrandParam.exists_straighten
    (hs : IsStrandParam orientation ψ f c a ju jl eu el μu μl) (hμu : μu = 20) (hμl : μl = 20)
    (r : Bool) (hwall : ((ψ 0).1 : ℝ) = wallX r) {y₀ y₁ h₀ h₁ : ℝ}
    (hy₀ : y₀ < min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2)
    (hy₁ : max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 < y₁) (hh₀ : h₀ < f 0)
    (hh₁ : f 1 < h₁)
    (htrace : ∀ e ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁, ∃ b h : ℝ, |b| < 3 ∧ |h| < 3 ∧
      e = ((ψ (halfPlanePt 0 b)).2, f h)) (w : Rˣ) (b : Bool) {lam₀ : ℝ}
    (hlam₀ : cond r (lam₀ < 2 / 3) (1 / 3 < lam₀)) :
    ∃ (θ : ℝ → ℝ) (lamb lams δ₀ : ℝ),
      cond r (lam₀ < lamb ∧ lamb < lams ∧ lams < 2 / 3)
        (1 / 3 < lams ∧ lams < lamb ∧ lamb < lam₀) ∧
      ContDiff ℝ ∞ θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, cond r (x ≤ lamb) (lamb ≤ x) → θ x = 0) ∧
      (∀ x, cond r (lams ≤ x) (x ≤ lams) → θ x = 1) ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, IsCollarWidth c (clampArc a) δ →
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s ∈
          collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) ∪
            collarWallBox r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) →
        (k = Sum.inr ju ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd eu τ ∧
          (τ ≤ 1 / 4 ∨ μu * collarParam δ 1 τ ≤ 231 / 100)) ∨
        (k = Sum.inr jl ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd el τ ∧
          (τ ≤ 1 / 4 ∨ μl * collarParam δ 1 τ ≤ 231 / 100))) →
      -- (J) the junctions of the two strands lie in the zone where the weight is `1`
      (∀ τ ∈ Icc (0 : ℝ) (1 / 4),
        θ ((collarArc δ 1 (clampArc a ju) (fromEnd eu τ, 0)).1.1 : ℝ) = 1 ∧
          θ ((collarArc δ 1 (clampArc a jl) (fromEnd el τ, 0)).1.1 : ℝ) = 1) ∧
      -- (J') so do the squeezed points of the two lines up to the depth of the junctions
      (∀ d ∈ Icc (0 : ℝ) (20 * collarParam δ 1 (1 / 4)),
        θ ((((ψ (halfPlanePt d (-1))).1 : ℝ) + 1) / 3) = 1 ∧
          θ ((((ψ (halfPlanePt d 1)).1 : ℝ) + 1) / 3) = 1) ∧
      -- (K) the points of the two strands from the depth `231/100` on have the weight `0`
      (∀ τ ∈ Icc (1 / 4 : ℝ) (3 / 4), 231 / 100 ≤ 20 * collarParam δ 1 τ →
        20 * collarParam δ 1 τ ≤ 5 / 2 →
        θ ((collarArc δ 1 (clampArc a ju) (fromEnd eu τ, 0)).1.1 : ℝ) = 0 ∧
          θ ((collarArc δ 1 (clampArc a jl) (fromEnd el τ, 0)).1.1 : ℝ) = 0) ∧
      ∃ (A' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : ℝ), 0 < σ ∧ σ ≤ 1 / 2 ∧
        IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
          (fun i => collarClosed 1 (c i)) A' ∧
        (∀ (s t : List ℤˣ) (x : R),
          IsGermValue w b (fun i => collarClosed 1 (c i))
            (fun j => collarArc δ 1 (clampArc a j)) s t x →
          IsGermValue w b (fun i => collarClosed 1 (c i)) A' s t x) ∧
        IsStraightEnded (fun i => collarClosed 1 (c i)) A' ∧
        (∀ (j : Fin m), ∀ t ∈ Icc (0 : ℝ) 1,
          ¬(j = ju ∧ ∃ τ ∈ Icc (1 / 8 : ℝ) (3 / 4), μu * collarParam δ 1 τ ≤ 1 / 2 ∧
            t = fromEnd eu τ) →
          ¬(j = jl ∧ ∃ τ ∈ Icc (1 / 8 : ℝ) (3 / 4), μl * collarParam δ 1 τ ≤ 1 / 2 ∧
            t = fromEnd el τ) →
          ∀ s, A' j (t, s) = collarArc δ 1 (clampArc a j) (t, s)) ∧
        (∀ τ ∈ Icc (0 : ℝ) (3 / 4), μu * collarParam δ 1 τ ≤ 5 / 2 → ∀ s, |s| ≤ σ →
          A' ju (fromEnd eu τ, s) =
            straightenPt θ (ψ (halfPlanePt 0 (-1))).2 (f (1 + s / 4))
              (collarArc δ 1 (clampArc a ju) (fromEnd eu τ, s))) ∧
        ∀ τ ∈ Icc (0 : ℝ) (3 / 4), μl * collarParam δ 1 τ ≤ 5 / 2 → ∀ s, |s| ≤ σ →
          A' jl (fromEnd el τ, s) =
            straightenPt θ (ψ (halfPlanePt 0 1)).2 (f (s / 4))
              (collarArc δ 1 (clampArc a jl) (fromEnd el τ, s)) := by
  subst hμu hμl
  have hψ := hs.chart
  have hf := hs.height
  have hfm : StrictMono f := strictMono_of_deriv_pos hf.2
  -- the depths of the two strands
  obtain ⟨ρbu, hρbu, -, hmonou⟩ := exists_depth_forall_deriv_strandLevel hψ (b := -1)
    (by norm_num)
  obtain ⟨ρbl, hρbl, -, hmonol⟩ := exists_depth_forall_deriv_strandLevel hψ (b := 1)
    (by norm_num)
  obtain ⟨ρFu, δFu, hρFu, hρFu', hδFu, hδFu', hfreeu⟩ :=
    hs.exists_forall_eq_of_core_eq_upper rfl rfl r hwall hy₀ hy₁ hh₀ hh₁ htrace
  obtain ⟨ρFl, δFl, hρFl, hρFl', hδFl, hδFl', hfreel⟩ :=
    hs.exists_forall_eq_of_core_eq_lower r hwall hy₀ hy₁ hh₀ hh₁ htrace
  set ρ : ℝ := min (min ρFu ρFl) (min ρbu ρbl) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρFu hρFl) (lt_min hρbu hρbl)
  have hρFu'' : ρ ≤ ρFu := (min_le_left _ _).trans (min_le_left _ _)
  have hρFl'' : ρ ≤ ρFl := (min_le_left _ _).trans (min_le_right _ _)
  have hρbu' : ρ ≤ ρbu := (min_le_right _ _).trans (min_le_left _ _)
  have hρbl' : ρ ≤ ρbl := (min_le_right _ _).trans (min_le_right _ _)
  have hρ2 : ρ ≤ 1 / 2 := hρFu''.trans hρFu'
  -- the levels and the weight
  obtain ⟨θ, lamb, lams, ρ₃, hchain, hθ, hθ01, hθ0, hθ1, hρ₃, hnear, hfar⟩ :=
    exists_straighten_weight hψ r hwall hlam₀ hρ (by linarith)
  have hle : ∀ x : ℝ, cond r (x < lamb) (lamb < x) → cond r (x ≤ lamb) (lamb ≤ x) := by
    intro x h
    cases r <;> exact le_of_lt h
  refine ⟨θ, lamb, lams, min (min δFu δFl) (min (ρ₃ / 20) (ρ / 40)), hchain, hθ, hθ01, hθ0, hθ1,
    lt_min (lt_min hδFu hδFl) (lt_min (by positivity) (by positivity)),
    (min_le_left _ _).trans ((min_le_left _ _).trans hδFu'), fun δ hδ hw hF1 => ?_⟩
  -- the width
  have hδFu'' : δ ∈ Ioc (0 : ℝ) δFu :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδFl'' : δ ∈ Ioc (0 : ℝ) δFl :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hδρ₃ : 20 * δ ≤ ρ₃ := by
    have h := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hδρ : 20 * δ ≤ ρ / 2 := by
    have h := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hδ1 : δ ≤ 1 := hδFu''.2.trans hδFu'
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ1⟩
  have hδ' : δ ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1, hδ1⟩
  have hδ2 : δ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hδ.1, by linarith⟩
  -- the depth along the strands
  have hκmono : ∀ τ τ' : ℝ, τ ≤ τ' → 20 * collarParam δ 1 τ ≤ 20 * collarParam δ 1 τ' :=
    fun τ τ' h => by
      have := monotone_collarParam hδI 1 h
      linarith
  have hκ0 : ∀ τ : ℝ, 0 ≤ 20 * collarParam δ 1 τ := fun τ => by
    have := collarParam_time_one_nonneg hδI τ
    linarith
  have hκq : ∀ τ : ℝ, τ ≤ 1 / 4 → 20 * collarParam δ 1 τ ≤ 20 * δ := fun τ hτ => by
    rw [collarParam_time_one_of_le_quarter δ hτ]
    nlinarith [(collarStep_mem τ).2, hδ.1]
  have hlt2 : ∀ τ : ℝ, 20 * collarParam δ 1 τ ≤ 5 / 2 → τ < 1 / 2 := by
    intro τ hτ
    by_contra hge
    have h1 := hκmono (1 / 2) τ (not_lt.1 hge)
    have h2 := quarter_le_collarParam_half hδ2
    linarith
  obtain ⟨T, hT4, hT2, hTρ⟩ := exists_collarParam_eq hδ2 (by linarith) hρ2
  have hκT : ∀ τ : ℝ, τ ≤ T → 20 * collarParam δ 1 τ ≤ ρ := fun τ hτ => by
    rw [← hTρ]
    exact hκmono τ T hτ
  have hTκ : ∀ τ : ℝ, T ≤ τ → ρ ≤ 20 * collarParam δ 1 τ := fun τ hτ => by
    rw [← hTρ]
    exact hκmono T τ hτ
  -- the two strands of the collar
  have h20 : (0 : ℝ) ≤ 20 := by norm_num
  have hLu := contDiff_strandLevel hψ h20 hδI (-1)
  have hLl := contDiff_strandLevel hψ h20 hδI 1
  have hlevu : ∀ τ ∈ Icc (0 : ℝ) (3 / 4), 20 * collarParam δ 1 τ ≤ 5 / 2 →
      ((collarArc δ 1 (clampArc a ju) (fromEnd eu τ, 0)).1.1 : ℝ) =
        strandLevel ψ 20 δ (-1) τ := by
    intro τ hτ hκ
    rw [hs.collarArc_upper_eq hδI τ hτ hκ 0 (by norm_num)]
    exact congrArg Prod.fst (coords_stripPt (strandLevel_mem_Icc ψ 20 δ (-1) hτ.1)
      (strandSecond ψ 20 δ (-1) τ) (upperHeight f 20 δ (τ, 0)))
  have hlevl : ∀ τ ∈ Icc (0 : ℝ) (3 / 4), 20 * collarParam δ 1 τ ≤ 5 / 2 →
      ((collarArc δ 1 (clampArc a jl) (fromEnd el τ, 0)).1.1 : ℝ) =
        strandLevel ψ 20 δ 1 τ := by
    intro τ hτ hκ
    rw [hs.collarArc_lower_eq hδI τ hτ hκ 0 (by norm_num)]
    exact congrArg Prod.fst (coords_stripPt (strandLevel_mem_Icc ψ 20 δ 1 hτ.1)
      (strandSecond ψ 20 δ 1 τ) (lowerHeight f (τ, 0)))
  -- the windows
  have hLTu : cond r (strandLevel ψ 20 δ (-1) T < lamb) (lamb < strandLevel ψ 20 δ (-1) T) := by
    rw [strandLevel_of_quarter_le ψ 20 δ (-1) hT4.le, hTρ]
    exact hfar (-1) (Or.inl rfl) ρ ⟨le_rfl, by linarith⟩
  have hLTl : cond r (strandLevel ψ 20 δ 1 T < lamb) (lamb < strandLevel ψ 20 δ 1 T) := by
    rw [strandLevel_of_quarter_le ψ 20 δ 1 hT4.le, hTρ]
    exact hfar 1 (Or.inr rfl) ρ ⟨le_rfl, by linarith⟩
  obtain ⟨Tu, hTu4, hTuT, hβu0⟩ :=
    exists_lt_forall_weight_eq_zero hLu.continuous r hθ0 hLTu hT4
  obtain ⟨Tl, hTl4, hTlT, hβl0⟩ :=
    exists_lt_forall_weight_eq_zero hLl.continuous r hθ0 hLTl hT4
  -- the levels are strictly monotone up to the distance `T`
  have hLud : ∀ τ ∈ Icc (1 / 16 : ℝ) T, deriv (strandLevel ψ 20 δ (-1)) τ ≠ 0 := by
    intro τ hτ h0
    have h := hmonou δ hδ' 20 (by norm_num) τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      ((hκT τ hτ.2).trans hρbu')
    change 0 < _ * deriv (strandLevel ψ 20 δ (-1)) τ at h
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  have hLld : ∀ τ ∈ Icc (1 / 16 : ℝ) T, deriv (strandLevel ψ 20 δ 1) τ ≠ 0 := by
    intro τ hτ h0
    have h := hmonol δ hδ' 20 (by norm_num) τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      ((hκT τ hτ.2).trans hρbl')
    change 0 < _ * deriv (strandLevel ψ 20 δ 1) τ at h
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  -- the swept segments are free
  have hfreeu' : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ τ ∈ Icc (1 / 16 : ℝ) T,
      ∀ v ∈ Icc (0 : ℝ) 1,
      core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s =
        stripPt (strandLevel ψ 20 δ (-1) τ)
          (strandSecond ψ 20 δ (-1) τ +
            v * ((ψ (halfPlanePt 0 (-1))).2 - strandSecond ψ 20 δ (-1) τ))
          (upperHeight f 20 δ (τ, 0) + v * (f (1 + 0 / 4) - upperHeight f 20 δ (τ, 0))) →
      k = Sum.inr ju ∧ s = endAt eu τ := by
    intro k s hsk τ hτ v hv e
    refine hfreeu δ hδFu'' hF1 k s hsk τ ⟨hτ.1, by linarith [hτ.2]⟩
      ((hκT τ hτ.2).trans hρFu'') v hv ?_
    rw [e, zero_div, add_zero]
  have hfreel' : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ τ ∈ Icc (1 / 16 : ℝ) T,
      ∀ v ∈ Icc (0 : ℝ) 1,
      core (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (clampArc a j)) k s =
        stripPt (strandLevel ψ 20 δ 1 τ)
          (strandSecond ψ 20 δ 1 τ + v * ((ψ (halfPlanePt 0 1)).2 - strandSecond ψ 20 δ 1 τ))
          (lowerHeight f (τ, 0) + v * (f (0 / 4) - lowerHeight f (τ, 0))) →
      k = Sum.inr jl ∧ s = endAt el τ := by
    intro k s hsk τ hτ v hv e
    refine hfreel δ hδFl'' hF1 k s hsk τ ⟨hτ.1, by linarith [hτ.2]⟩
      ((hκT τ hτ.2).trans hρFl'') v hv ?_
    rw [e]
    simp [lowerHeight]
  have hsep : ∀ τ' ∈ Icc (1 / 8 : ℝ) Tu, ∀ τ ∈ Icc (1 / 16 : ℝ) T, ∀ v ∈ Icc (0 : ℝ) 1,
      upperHeight f 20 δ (τ', 0) + θ (strandLevel ψ 20 δ (-1) τ') *
          (f (1 + 0 / 4) - upperHeight f 20 δ (τ', 0)) ≠
        lowerHeight f (τ, 0) + v * (f (0 / 4) - lowerHeight f (τ, 0)) := by
    intro τ' hτ' τ hτ v hv
    have hd : 20 * collarParam δ 1 τ' ≤ 1 / 2 := (hκT τ' (by linarith [hτ'.2])).trans hρ2
    have h1 : f 0 < upperHeight f 20 δ (τ', 0) := by
      have h := Real.smoothTransition.pos_of_pos
        (show 0 < 1 - 20 * collarParam δ 1 τ' by linarith)
      show f 0 < f (Real.smoothTransition (1 - 20 * collarParam δ 1 τ') + 0 / 4)
      exact hfm (by linarith)
    have h2 : upperHeight f 20 δ (τ', 0) ≤ f (1 + 0 / 4) := by
      have h := Real.smoothTransition.le_one (1 - 20 * collarParam δ 1 τ')
      show f (Real.smoothTransition (1 - 20 * collarParam δ 1 τ') + 0 / 4) ≤ f (1 + 0 / 4)
      exact hfm.monotone (by linarith)
    have h3 := hθ01 (strandLevel ψ 20 δ (-1) τ')
    have h4 : lowerHeight f (τ, 0) + v * (f (0 / 4) - lowerHeight f (τ, 0)) = f 0 := by
      simp [lowerHeight]
    rw [h4]
    refine ne_of_gt ?_
    nlinarith [mul_nonneg h3.1 (sub_nonneg.2 h2)]
  -- the two calls
  obtain ⟨A', hgerm, hval, hstr, hoff, hnewu, hnewl⟩ := exists_straighten_two_ends
    (c := fun i => collarClosed 1 (c i)) (a := fun j => collarArc δ 1 (clampArc a j))
    (ju := ju) (jl := jl) (eu := eu) (el := el) (T := T) (Tu := Tu) (Tl := Tl)
    (Lu := strandLevel ψ 20 δ (-1)) (Yu := strandSecond ψ 20 δ (-1))
    (βu := fun τ => θ (strandLevel ψ 20 δ (-1) τ)) (Ll := strandLevel ψ 20 δ 1)
    (Yl := strandSecond ψ 20 δ 1) (βl := fun τ => θ (strandLevel ψ 20 δ 1 τ))
    (Hu := upperHeight f 20 δ) (Hl := lowerHeight f) (yu := (ψ (halfPlanePt 0 (-1))).2)
    (hu := fun s => f (1 + s / 4)) (yl := (ψ (halfPlanePt 0 1)).2) (hl := fun s => f (s / 4))
    (hw.2.2 δ ⟨hw.1, le_rfl⟩) (fun h => (hs.ne_and_lt.2.2.2 h).1) hT2 (by linarith) hTuT
    (by linarith) hTlT hLu (contDiff_strandSecond hψ h20 hδI (-1)) (contDiff_upperHeight hf 20 δ)
    (hθ.comp hLu) (fun τ => hθ01 _) hβu0
    (fun τ hτ s hs' => hs.collarArc_upper_eq hδI τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (by linarith [hκT τ hτ.2]) s hs')
    (fun τ hτ => strandLevel_mem_Ioo ψ 20 δ (-1) hτ.1) hLud
    (fun τ _ => deriv_upperHeight_pos hf 20 δ τ) (contDiff_height_leg hf 1)
    (deriv_height_leg_pos hf 1 0)
    (fun τ hτ => ⟨strandSecond_of_le ψ 20 δ (-1) hτ.2, fun s => upperHeight_of_le f 20 δ hτ.2 s⟩)
    hfreeu' hLl (contDiff_strandSecond hψ h20 hδI 1) (contDiff_lowerHeight hf) (hθ.comp hLl)
    (fun τ => hθ01 _) hβl0
    (fun τ hτ s hs' => hs.collarArc_lower_eq hδI τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (by linarith [hκT τ hτ.2]) s hs')
    (fun τ hτ => strandLevel_mem_Ioo ψ 20 δ 1 hτ.1) hLld
    (fun τ _ => deriv_lowerHeight_pos hf τ) (contDiff_lowerLeg hf) (deriv_lowerLeg_pos hf 0)
    (fun τ hτ => ⟨strandSecond_of_le ψ 20 δ 1 hτ.2, fun s => rfl⟩) hfreel' hsep w b
  have hne := fun h : ju = jl => (hs.ne_and_lt.2.2.2 h).1
  have hinj : ∀ (e : Bool) {τ τ' : ℝ}, fromEnd e τ = fromEnd e τ' → τ = τ' := by
    intro e τ τ' h
    cases e <;> simp at h <;> linarith
  refine ⟨fun τ hτ => ⟨?_, ?_⟩, fun d hd => ⟨?_, ?_⟩, fun τ hτ h1 h2 => ⟨?_, ?_⟩, A', 1 / 6,
    by norm_num, by norm_num, hgerm, hval,
    hstr (isStraightEnded_collar hs.param.isTangleGerm_clampArc hδ'),
    fun j t ht hnu hnl s => ?_, fun τ hτ hκ s hs' => ?_, fun τ hτ hκ s hs' => ?_⟩
  · -- (J)
    rw [hlevu τ ⟨hτ.1, by linarith [hτ.2]⟩ (by linarith [hκq τ hτ.2])]
    exact hθ1 _ (hnear (-1) (Or.inl rfl) _ ⟨hκ0 τ, (hκq τ hτ.2).trans hδρ₃⟩ _
      (collarShift_mem hτ.1).1)
  · rw [hlevl τ ⟨hτ.1, by linarith [hτ.2]⟩ (by linarith [hκq τ hτ.2])]
    exact hθ1 _ (hnear 1 (Or.inr rfl) _ ⟨hκ0 τ, (hκq τ hτ.2).trans hδρ₃⟩ _
      (collarShift_mem hτ.1).1)
  · -- (J')
    have h := hnear (-1) (Or.inl rfl) d ⟨hd.1, hd.2.trans ((hκq _ le_rfl).trans hδρ₃)⟩ 0 le_rfl
    rw [mul_zero, sub_zero] at h
    exact hθ1 _ h
  · have h := hnear 1 (Or.inr rfl) d ⟨hd.1, hd.2.trans ((hκq _ le_rfl).trans hδρ₃)⟩ 0 le_rfl
    rw [mul_zero, sub_zero] at h
    exact hθ1 _ h
  · -- (K)
    rw [hlevu τ ⟨by linarith [hτ.1], hτ.2⟩ h2, strandLevel_of_quarter_le ψ 20 δ (-1) hτ.1]
    exact hθ0 _ (hle _ (hfar (-1) (Or.inl rfl) _ ⟨by linarith, h2⟩))
  · rw [hlevl τ ⟨by linarith [hτ.1], hτ.2⟩ h2, strandLevel_of_quarter_le ψ 20 δ 1 hτ.1]
    exact hθ0 _ (hle _ (hfar 1 (Or.inr rfl) _ ⟨by linarith, h2⟩))
  · -- off the two windows the arcs are those of the collar
    exact hoff j t ht
      (fun ⟨hj, τ, hτ, e⟩ => hnu ⟨hj, τ, ⟨hτ.1, by linarith [hτ.2]⟩,
        (hκT τ (by linarith [hτ.2])).trans hρ2, e⟩)
      (fun ⟨hj, τ, hτ, e⟩ => hnl ⟨hj, τ, ⟨hτ.1, by linarith [hτ.2]⟩,
        (hκT τ (by linarith [hτ.2])).trans hρ2, e⟩) s
  · -- the upper strand
    exact straightenPt_readback
      (S := {τ | τ ∈ Icc (0 : ℝ) (3 / 4) ∧ 20 * collarParam δ 1 τ ≤ 5 / 2}) (A' := A')
      (a := fun j => collarArc δ 1 (clampArc a j)) (j := ju) (e := eu)
      (L := strandLevel ψ 20 δ (-1)) (Y := strandSecond ψ 20 δ (-1)) (θ := θ)
      (Hh := upperHeight f 20 δ) (y₁ := (ψ (halfPlanePt 0 (-1))).2)
      (h₁ := fun s => f (1 + s / 4)) (T := T)
      (fun τ hτ s hs' => hs.collarArc_upper_eq hδI τ hτ.1 hτ.2 s hs')
      (fun τ hτ => strandLevel_mem_Icc ψ 20 δ (-1) hτ.1.1)
      (fun τ hτ h16 => ⟨strandSecond_of_le ψ 20 δ (-1) (by linarith),
        fun s => upperHeight_of_le f 20 δ (by linarith) s⟩)
      (fun τ hτ hT => by
        rw [strandLevel_of_quarter_le ψ 20 δ (-1) (by linarith)]
        exact hθ0 _ (hle _ (hfar (-1) (Or.inl rfl) _ ⟨hTκ τ hT.le, hτ.2⟩)))
      (fun τ hτ hor s => hoff ju (fromEnd eu τ)
        (fromEnd_mem_Icc eu ⟨hτ.1.1, by linarith [hτ.1.2]⟩)
        (fun ⟨_, τ', hτ', e⟩ => by
          have e' := hinj _ e
          subst e'
          rcases hor with h | h <;> linarith [hτ'.1, hτ'.2])
        (fun ⟨hj, τ', hτ', e⟩ => fromEnd_ne_of_lt_half (hne hj) (hlt2 τ hτ.2)
          (by linarith [hτ'.2] : τ' < 1 / 2) e) s)
      (fun τ hτ s hs' => hnewu τ hτ s hs') τ ⟨hτ, hκ⟩ s hs'
  · -- the lower strand
    exact straightenPt_readback
      (S := {τ | τ ∈ Icc (0 : ℝ) (3 / 4) ∧ 20 * collarParam δ 1 τ ≤ 5 / 2}) (A' := A')
      (a := fun j => collarArc δ 1 (clampArc a j)) (j := jl) (e := el)
      (L := strandLevel ψ 20 δ 1) (Y := strandSecond ψ 20 δ 1) (θ := θ)
      (Hh := lowerHeight f) (y₁ := (ψ (halfPlanePt 0 1)).2) (h₁ := fun s => f (s / 4)) (T := T)
      (fun τ hτ s hs' => hs.collarArc_lower_eq hδI τ hτ.1 hτ.2 s hs')
      (fun τ hτ => strandLevel_mem_Icc ψ 20 δ 1 hτ.1.1)
      (fun τ hτ h16 => ⟨strandSecond_of_le ψ 20 δ 1 (by linarith), fun s => rfl⟩)
      (fun τ hτ hT => by
        rw [strandLevel_of_quarter_le ψ 20 δ 1 (by linarith)]
        exact hθ0 _ (hle _ (hfar 1 (Or.inr rfl) _ ⟨hTκ τ hT.le, hτ.2⟩)))
      (fun τ hτ hor s => hoff jl (fromEnd el τ)
        (fromEnd_mem_Icc el ⟨hτ.1.1, by linarith [hτ.1.2]⟩)
        (fun ⟨hj, τ', hτ', e⟩ => fromEnd_ne_of_lt_half (hne hj.symm)
          (by linarith [hτ'.2] : τ' < 1 / 2) (hlt2 τ hτ.2) e.symm)
        (fun ⟨_, τ', hτ', e⟩ => by
          have e' := hinj _ e
          subst e'
          rcases hor with h | h <;> linarith [hτ'.1, hτ'.2]) s)
      (fun τ hτ s hs' => hnewl τ hτ s hs') τ ⟨hτ, hκ⟩ s hs'

end Skein.Bigon

