/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.FoldPatch
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stages of the deformation of a fold

Near a nondegenerate maximum of `x` on a strand the level is moved to the maximum while the
strand is pushed by `v` near it, so that its crossings are kept.  A stage changes the strand
without changing `x`; then for all small `v ≠ 0` it gives patches, provided that the heights of
the two crossings stay in one order.

## Main definitions

* `Skein.SLnCut.IsFold`: a strand with a maximum of `x` at the time `0`.
* `Skein.SLnCut.IsFoldStage`: a stage.
* `Skein.SLnCut.Separates`: the order of the heights of the two crossings.

## Main results

* `Skein.SLnCut.IsFoldStage.foldStep`: steps between stages.
* `Skein.SLnCut.IsFold.foldStep_base`: the first step.
-/

open scoped ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.SLnCut

/-- A smooth bump: `1` for `|s| ≤ r / 2`, `0` for `r ≤ |s|`. -/
def foldBump (r s : ℝ) : ℝ :=
  smoothTransition (2 - (2 * s / r) ^ 2)

/-- The bump of a fold is smooth. -/
theorem contDiff_foldBump (r : ℝ) : ContDiff ℝ ∞ (foldBump r) :=
  smoothTransition.contDiff.comp
    (contDiff_const.sub (((contDiff_const.mul contDiff_id).div_const r).pow 2))

/-- The bump takes values in the unit interval. -/
theorem foldBump_mem (r s : ℝ) : foldBump r s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The bump is one on the inner half. -/
theorem foldBump_eq_one {r s : ℝ} (hr : 0 < r) (h : |s| ≤ r / 2) : foldBump r s = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have h1 : |2 * s / r| ≤ 1 := by
    rw [abs_div, abs_mul, abs_two, abs_of_pos hr, div_le_one hr]
    linarith
  nlinarith [abs_le.1 h1]

/-- The bump vanishes outside the radius. -/
theorem foldBump_eq_zero {r s : ℝ} (hr : 0 < r) (h : r ≤ |s|) : foldBump r s = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  have h1 : 2 ≤ |2 * s / r| := by
    rw [abs_div, abs_mul, abs_two, abs_of_pos hr, le_div_iff₀ hr]
    linarith
  nlinarith [sq_abs (2 * s / r)]

/-- Near an interior point of the inner half the bump is one. -/
theorem eventually_foldBump_eq_one {r s : ℝ} (hr : 0 < r) (h : |s| < r / 2) :
    foldBump r =ᶠ[𝓝 s] fun _ => 1 := by
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with t ht
  exact foldBump_eq_one hr (le_of_lt ht)

/-- The bump falls away from `0`, no faster than `1 / r`. -/
theorem exists_deriv_foldBump_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ s : ℝ,
    s * deriv (foldBump r) s ≤ 0 ∧ |deriv (foldBump r) s| * r ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    ((smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).continuousOn
  refine ⟨8 * |M|, by positivity, fun r hr s => ?_⟩
  have hd : HasDerivAt (foldBump r)
      (deriv smoothTransition (2 - (2 * s / r) ^ 2) * -(2 * (2 * s / r) * (2 / r))) s :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp s
      ((((((hasDerivAt_id s).const_mul (2 : ℝ)).div_const r).pow 2).const_sub 2).congr_deriv
        (by simp))
  rw [hd.deriv]
  have hn := smoothTransition.monotone.deriv_nonneg (x := 2 - (2 * s / r) ^ 2)
  refine ⟨?_, ?_⟩
  · rw [show s * (deriv smoothTransition (2 - (2 * s / r) ^ 2) * -(2 * (2 * s / r) * (2 / r))) =
      -(2 * (deriv smoothTransition (2 - (2 * s / r) ^ 2)) * (2 * s / r) ^ 2) by
        field_simp]
    exact neg_nonpos.2 (by positivity)
  · rcases le_or_gt |s| r with h | h
    · have h1 : |2 * s / r| ≤ 2 := by
        rw [abs_div, abs_mul, abs_two, abs_of_pos hr, div_le_iff₀ hr]
        linarith
      have h3 : 2 - (2 * s / r) ^ 2 ∈ Icc (-3 : ℝ) 3 := by
        constructor <;> nlinarith [abs_le.1 h1, sq_nonneg (2 * s / r)]
      have h4 := (Real.norm_eq_abs _).symm.le.trans ((hM _ h3).trans (le_abs_self M))
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_two, abs_div 2 r, abs_two, abs_of_pos hr,
        mul_assoc, show 2 * |2 * s / r| * (2 / r) * r = 4 * |2 * s / r| by field_simp; ring]
      calc |deriv smoothTransition (2 - (2 * s / r) ^ 2)| * (4 * |2 * s / r|)
          ≤ |M| * (4 * 2) := by gcongr
        _ = 8 * |M| := by ring
    · have h1 : foldBump r =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with t ht
        exact foldBump_eq_zero hr (le_of_lt ht)
      rw [← hd.deriv, h1.deriv_eq, deriv_const, abs_zero, zero_mul]
      positivity

/-- The curve `P` pushed by `v` near the time `0`. -/
def foldShift (R v : ℝ) (P : ℝ → Coords) (s : ℝ) : Coords :=
  P s + (v * foldBump R s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- A shift by zero changes nothing. -/
theorem foldShift_zero (R : ℝ) (P : ℝ → Coords) : foldShift R 0 P = P := by
  funext s
  simp [foldShift]

/-- The shift adds a multiple of the bump to the first coordinate. -/
theorem foldShift_apply_zero (R v : ℝ) (P : ℝ → Coords) (s : ℝ) :
    foldShift R v P s 0 = P s 0 + v * foldBump R s := by
  simp [foldShift]

/-- The shift keeps the other coordinates. -/
theorem foldShift_apply_of_ne (R v : ℝ) (P : ℝ → Coords) (s : ℝ) {i : Fin 3} (hi : i ≠ 0) :
    foldShift R v P s i = P s i := by
  simp [foldShift, hi]

/-- The velocity of a shifted curve. -/
theorem hasDerivAt_foldShift {R v s : ℝ} {P : ℝ → Coords} {w : Coords} (h : HasDerivAt P w s) :
    HasDerivAt (foldShift R v P)
      (w + (v * deriv (foldBump R) s) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) s :=
  h.add ((((contDiff_foldBump R).differentiable (by simp) s).hasDerivAt.const_mul v).smul_const _)

/-- Each coordinate of a differentiable curve is differentiable. -/
theorem hasDerivAt_apply {P : ℝ → Coords} {w : Coords} {s : ℝ} (h : HasDerivAt P w s) (i : Fin 3) :
    HasDerivAt (fun t => P t i) (w i) s :=
  (EuclideanSpace.proj i : Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h

/-- A strand whose first coordinate has its only maximum at the time `0`, where it is at the
point `z` of the level `x = 0`, and which is a graph over one of the other coordinates. -/
structure IsFold (γ φ : ℝ → Coords) (ρ R : ℝ) (B : Set Coords) (z : Coords) : Prop where
  /-- The radius of the changes is positive. -/
  radius_pos : 0 < R
  /-- It is less than that of the window. -/
  lt : R < ρ
  /-- The strand is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ γ (Ioo (-ρ) ρ)
  /-- The framing is continuous. -/
  continuousOn : ContinuousOn φ (Ioo (-ρ) ρ)
  /-- The framing is not along the velocity. -/
  indep : ∀ s ∈ Ioo (-ρ) ρ, LinearIndependent ℝ ![deriv γ s, φ s]
  /-- The middle point. -/
  apply_zero : γ 0 = z
  /-- It is on the level `0`. -/
  level : z 0 = 0
  /-- The first coordinate increases before `0` and decreases after it. -/
  fold : ∀ s ∈ Ioo (-ρ) ρ, s ≠ 0 → s * deriv γ s 0 < 0
  /-- Near the middle the strand is inside the set. -/
  mem : ∀ s, |s| ≤ R → γ s ∈ interior B
  /-- The set is convex. -/
  convex : Convex ℝ B
  /-- The strand is a graph. -/
  graph : ∃ i, i ≠ 0 ∧ ∀ s ∈ Ioo (-ρ) ρ, deriv γ s i ≠ 0

/-- A strand `P`, `Φ` with the first coordinate of `γ` which, pushed by any small `v` near `0`,
is an embedded strand. -/
structure IsFoldStage (γ φ : ℝ → Coords) (ρ R : ℝ) (B : Set Coords) (z : Coords)
    (P Φ : ℝ → Coords) : Prop where
  /-- The pushed strands. -/
  curve : ∀ᶠ v in 𝓝 (0 : ℝ), IsFoldCurve γ φ ρ R B (foldShift R v P) Φ
  /-- The first coordinate is kept. -/
  zero : ∀ s, P s 0 = γ s 0
  /-- The middle point is kept. -/
  apply_zero : P 0 = z

/-- Of two crossings of the pushed strand the later one is higher, if `σ = 1`. -/
def Separates (γ : ℝ → Coords) (ρ R σ v : ℝ) (P : ℝ → Coords) : Prop :=
  ∀ s ∈ Ioo (-ρ) ρ, ∀ s' ∈ Ioo (-ρ) ρ, s < s' → γ s 0 + v * foldBump R s = 0 →
    γ s' 0 + v * foldBump R s' = 0 → 0 < σ * (P s' 2 - P s 2)

variable {γ φ P Φ Q Ψ : ℝ → Coords} {ρ R σ d : ℝ} {B : Set Coords} {z : Coords}

/-- The strand of a stage is smooth on its interval. -/
theorem IsFoldStage.contDiffOn (h : IsFoldStage γ φ ρ R B z P Φ) :
    ContDiffOn ℝ ∞ P (Ioo (-ρ) ρ) := by
  have := h.curve.self_of_nhds.contDiffOn
  rwa [foldShift_zero] at this

namespace IsFold

variable (h : IsFold γ φ ρ R B z)
include h

/-- The time of the fold lies in the interval. -/
theorem zero_mem : (0 : ℝ) ∈ Ioo (-ρ) ρ :=
  ⟨by linarith [h.radius_pos, h.lt], by linarith [h.radius_pos, h.lt]⟩

/-- The box is a neighbourhood of the fold point. -/
theorem mem_nhds : B ∈ 𝓝 z :=
  mem_interior_iff_mem_nhds.1 (h.apply_zero ▸ h.mem 0 (by simpa using h.radius_pos.le))

/-- The strand is differentiable on the interval. -/
theorem hasDerivAt {s : ℝ} (hs : s ∈ Ioo (-ρ) ρ) : HasDerivAt γ (deriv γ s) s :=
  ((h.contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt

/-- After the fold the first coordinate falls. -/
theorem strictAntiOn_zero : StrictAntiOn (fun s => γ s 0) (Ico 0 ρ) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ fun s hs => ?_
  · exact ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).continuous.comp_continuousOn
      h.contDiffOn.continuousOn).mono fun s hs => ⟨by linarith [hs.1, h.zero_mem.1], hs.2⟩
  · rw [interior_Ico] at hs
    have hsI : s ∈ Ioo (-ρ) ρ := ⟨by linarith [hs.1, h.zero_mem.1], hs.2⟩
    rw [(hasDerivAt_apply (h.hasDerivAt hsI) 0).deriv]
    exact neg_of_mul_neg_right (h.fold s hsI hs.1.ne') hs.1.le

/-- Before the fold the first coordinate rises. -/
theorem strictMonoOn_zero : StrictMonoOn (fun s => γ s 0) (Ioc (-ρ) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ fun s hs => ?_
  · exact ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).continuous.comp_continuousOn
      h.contDiffOn.continuousOn).mono fun s hs => ⟨hs.1, by linarith [hs.2, h.zero_mem.2]⟩
  · rw [interior_Ioc] at hs
    have hsI : s ∈ Ioo (-ρ) ρ := ⟨hs.1, by linarith [hs.2, h.zero_mem.2]⟩
    rw [(hasDerivAt_apply (h.hasDerivAt hsI) 0).deriv]
    nlinarith [h.fold s hsI hs.2.ne, hs.2]

/-- Further out the first coordinate is at most the larger of two values. -/
theorem zero_le_max {δ s : ℝ} (hδ : 0 ≤ δ) (hs : s ∈ Ioo (-ρ) ρ) (hle : δ ≤ |s|) :
    γ s 0 ≤ max (γ δ 0) (γ (-δ) 0) := by
  rcases le_abs.1 hle with h1 | h1
  · exact le_max_of_le_left (h.strictAntiOn_zero.antitoneOn ⟨hδ, by linarith [hs.2]⟩
      ⟨hδ.trans h1, hs.2⟩ h1)
  · exact le_max_of_le_right (h.strictMonoOn_zero.monotoneOn ⟨hs.1, by linarith⟩
      ⟨by linarith [hs.1], by linarith⟩ (by linarith))

/-- Off the fold the first coordinate is negative. -/
theorem zero_neg {s : ℝ} (hs : s ∈ Ioo (-ρ) ρ) (hne : s ≠ 0) : γ s 0 < 0 := by
  have h0 : γ 0 0 = 0 := by rw [h.apply_zero, h.level]
  rcases lt_or_gt_of_ne hne with h1 | h1
  · rw [← h0]
    exact h.strictMonoOn_zero ⟨hs.1, h1.le⟩ ⟨h.zero_mem.1, le_rfl⟩ h1
  · rw [← h0]
    exact h.strictAntiOn_zero ⟨le_rfl, h.zero_mem.2⟩ ⟨h1.le, hs.2⟩ h1

/-- At positive distance on both sides the first coordinate is negative. -/
theorem max_neg {δ : ℝ} (hδ : δ ∈ Ioo 0 ρ) : max (γ δ 0) (γ (-δ) 0) < 0 :=
  max_lt (h.zero_neg ⟨by linarith [hδ.1, hδ.2], hδ.2⟩ hδ.1.ne')
    (h.zero_neg ⟨by linarith [hδ.2], by linarith [hδ.1, hδ.2]⟩ (neg_ne_zero.2 hδ.1.ne'))

/-- Points of a small push with small values of the first coordinate are near the middle. -/
theorem eventually_abs_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ v in 𝓝 (0 : ℝ), ∀ s ∈ Ioo (-ρ) ρ, ∀ k ∈ Icc (-1 : ℝ) 1, γ s 0 + k * v = 0 → |s| < δ := by
  by_cases hδρ : δ < ρ
  swap
  · exact Eventually.of_forall fun v s hs _ _ _ =>
      (abs_lt.2 ⟨hs.1, hs.2⟩).trans_le (not_lt.1 hδρ)
  filter_upwards [(continuous_abs.tendsto (0 : ℝ)).eventually
    (eventually_lt_nhds (b := -max (γ δ 0) (γ (-δ) 0))
      (by simpa using h.max_neg ⟨hδ, hδρ⟩))] with v hv s hs k hk h0
  by_contra hle
  have h1 := h.zero_le_max hδ.le hs (not_lt.1 hle)
  have h2 : |k * v| ≤ |v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg v) (abs_le.2 hk)
  linarith [le_abs_self (k * v)]

/-- The crossings of small pushes are near the middle, at other times than `0`, transversal. -/
theorem eventually_crossing {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ v in 𝓝[≠] (0 : ℝ), ∀ s ∈ Ioo (-ρ) ρ, γ s 0 + v * foldBump R s = 0 →
      |s| < δ ∧ foldBump R =ᶠ[𝓝 s] (fun _ => 1) ∧ deriv γ s 0 ≠ 0 := by
  filter_upwards [(h.eventually_abs_lt (lt_min hδ (half_pos h.radius_pos))).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hv0 s hs h0
  have hm := foldBump_mem R s
  obtain ⟨hsδ, hsR⟩ := lt_min_iff.1 (hv s hs _ ⟨by linarith [hm.1], hm.2⟩ (by linarith [h0]))
  refine ⟨hsδ, eventually_foldBump_eq_one h.radius_pos hsR, fun hd => ?_⟩
  rw [foldBump_eq_one h.radius_pos hsR.le, mul_one] at h0
  by_cases hs0 : s = 0
  · rw [hs0, h.apply_zero, h.level, zero_add] at h0
    exact hv0 h0
  · exact lt_irrefl (0 : ℝ) (by simpa [hd] using h.fold s hs hs0)

end IsFold

namespace IsFoldStage

variable (hP : IsFoldStage γ φ ρ R B z P Φ) (h : IsFold γ φ ρ R B z)
include hP h

/-- Near the fold the height stays near that of the fold. -/
theorem eventually_near (hd : 0 < d) : ∃ δ > 0, ∀ s, |s| < δ → |P s 2 - z 2| < d := by
  have hc : ContinuousAt (fun s => P s 2) 0 :=
    (EuclideanSpace.proj (2 : Fin 3) : Coords →L[ℝ] ℝ).continuous.continuousAt.comp
      (hP.contDiffOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h.zero_mem))
  have := hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hd)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 this
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have := hball (show s ∈ Metric.ball (0 : ℝ) δ by simpa [Real.dist_eq] using hs)
  simpa [Real.dist_eq, hP.apply_zero] using this

/-- Two stages whose combinations are strands and which keep the order of the two heights are
joined by a step, for small pushes. -/
theorem foldStep (hQ : IsFoldStage γ φ ρ R B z Q Ψ) (hd : 0 < d)
    (hseg : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, IsFoldCurve γ φ ρ R B
      (foldShift R v ((1 - τ) • P + τ • Q)) ((1 - τ) • Φ + τ • Ψ)) :
    ∀ᶠ v in 𝓝[≠] (0 : ℝ), Separates γ ρ R σ v P → Separates γ ρ R σ v Q →
      FoldStep γ φ ρ R B z d (0, foldShift R v P, Φ) (0, foldShift R v Q, Ψ) := by
  obtain ⟨δ₁, hδ₁, hnP⟩ := hP.eventually_near h hd
  obtain ⟨δ₂, hδ₂, hnQ⟩ := hQ.eventually_near h hd
  filter_upwards [hseg.filter_mono nhdsWithin_le_nhds,
    h.eventually_crossing (lt_min hδ₁ hδ₂)] with v hv hx hsP hsQ τ hτ
  set W := (1 - τ) • P + τ • Q with hW
  have hfun : (1 - τ) • foldShift R v P + τ • foldShift R v Q = foldShift R v W := by
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, foldShift, hW]
    module
  have hW0 : ∀ s, W s 0 = γ s 0 := fun s => by
    simp only [hW, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hP.zero, hQ.zero]
    ring
  have hcur := hv τ hτ
  refine ⟨?_, ?_, by simpa using hd⟩
  · simpa [hfun] using hcur
  have hcr : ∀ s ∈ Ioo (-ρ) ρ, foldShift R v W s 0 + 0 = 0 → γ s 0 + v * foldBump R s = 0 :=
    fun s _ hs => by rwa [add_zero, foldShift_apply_zero, hW0] at hs
  have hval : ∀ s, foldShift R v W s 2 = (1 - τ) * P s 2 + τ * Q s 2 := fun s => by
    rw [foldShift_apply_of_ne _ _ _ _ (by decide)]
    simp [hW]
  have key : HasFoldCrossings ρ 0 z d (foldShift R v W) := by
    refine ⟨fun s hs h0 => ?_, fun s hs h0 => ?_, fun s hs s' hs' h0 h0' he => ?_⟩
    · obtain ⟨-, hone, hne⟩ := hx s hs (hcr s hs h0)
      have heq : (fun t => foldShift R v W t 0) =ᶠ[𝓝 s] fun t => γ t 0 + v := by
        filter_upwards [hone] with t ht
        rw [foldShift_apply_zero, hW0, ht, mul_one]
      have hd' : HasDerivAt (foldShift R v W) (deriv (foldShift R v W) s) s :=
        ((hcur.contDiffOn.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioo.mem_nhds hs)).hasDerivAt
      rwa [← (hasDerivAt_apply hd' 0).deriv, heq.deriv_eq, deriv_add_const,
        (hasDerivAt_apply (h.hasDerivAt hs) 0).deriv]
    · obtain ⟨hs1, hs2⟩ := lt_min_iff.1 (hx s hs (hcr s hs h0)).1
      rw [hval]
      exact abs_combination_sub_lt hτ (hnP s hs1) (hnQ s hs2)
    · have key : ∀ s ∈ Ioo (-ρ) ρ, ∀ s' ∈ Ioo (-ρ) ρ, s < s' →
          γ s 0 + v * foldBump R s = 0 → γ s' 0 + v * foldBump R s' = 0 →
          0 < σ * (((1 - τ) * P s' 2 + τ * Q s' 2) - ((1 - τ) * P s 2 + τ * Q s 2)) := by
        intro s hs s' hs' hlt a b
        have h1 := hsP s hs s' hs' hlt a b
        have h2 := hsQ s hs s' hs' hlt a b
        rcases hτ.1.eq_or_lt with rfl | hτ0
        · simpa using h1
        · nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) h1.le, mul_pos hτ0 h2]
      rw [hval, hval] at he
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := key s hs s' hs' hlt (hcr s hs h0) (hcr s' hs' h0')
        rw [he, sub_self, mul_zero] at this
        exact lt_irrefl _ this
      · have := key s' hs' s hs hlt (hcr s' hs' h0') (hcr s hs h0)
        rw [he, sub_self, mul_zero] at this
        exact lt_irrefl _ this
  simpa [hfun] using key

end IsFoldStage

namespace IsFold

variable (h : IsFold γ φ ρ R B z)
include h

/-- The strand itself is a stage. -/
theorem isFoldStage : IsFoldStage γ φ ρ R B z γ φ := by
  refine ⟨?_, fun _ => rfl, h.apply_zero⟩
  obtain ⟨i, hi, hgraph⟩ := h.graph
  have hsub : Icc (-R) R ⊆ Ioo (-ρ) ρ := fun s hs =>
    ⟨by linarith [hs.1, h.lt], by linarith [hs.2, h.lt]⟩
  have hdc : ContinuousOn (deriv γ) (Ioo (-ρ) ρ) :=
    h.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  set w : ℝ × ℝ → Coords := fun p =>
    deriv γ p.2 + (p.1 * deriv (foldBump R) p.2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hli : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-R) R, LinearIndependent ℝ ![w (v, s), φ s] := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : ContinuousAt (fun p : ℝ × ℝ => (![w p, φ p.2] : Fin 2 → Coords)) (0, s) := by
      refine continuousAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · show ContinuousAt w (0, s)
        exact (ContinuousAt.comp (x := ((0 : ℝ), s)) (f := Prod.snd)
          (hdc.continuousAt (isOpen_Ioo.mem_nhds (hsub hs))) continuousAt_snd).add
          ((continuousAt_fst.mul (ContinuousAt.comp (x := ((0 : ℝ), s)) (f := Prod.snd)
            ((contDiff_foldBump R).continuous_deriv (by simp)).continuousAt
              continuousAt_snd)).smul continuousAt_const)
      · show ContinuousAt (fun p : ℝ × ℝ => φ p.2) (0, s)
        exact ContinuousAt.comp (x := ((0 : ℝ), s)) (f := Prod.snd)
          (h.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (hsub hs))) continuousAt_snd
    exact hc.preimage_mem_nhds (isOpen_setOfPred_linearIndependent.mem_nhds
      (by simpa [w] using h.indep s (hsub hs)))
  have hmem : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-R) R, foldShift R v γ s ∈ B := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : ContinuousAt (fun p : ℝ × ℝ => foldShift R p.1 γ p.2) (0, s) :=
      (ContinuousAt.comp (x := ((0 : ℝ), s)) (f := Prod.snd)
        (h.contDiffOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (hsub hs)))
        continuousAt_snd).add ((continuousAt_fst.mul
          (ContinuousAt.comp (x := ((0 : ℝ), s)) (f := Prod.snd)
            (contDiff_foldBump R).continuous.continuousAt continuousAt_snd)).smul
            continuousAt_const)
    exact mem_of_superset (hc.preimage_mem_nhds (isOpen_interior.mem_nhds
      (by simpa [foldShift] using h.mem s (abs_le.2 hs)))) fun p hp => interior_subset (s := B) hp
  filter_upwards [hli, hmem] with v hv hm
  refine ⟨h.contDiffOn.add ((contDiff_const.mul (contDiff_foldBump R)).smul
    contDiff_const).contDiffOn, h.continuousOn, fun s hs => ?_,
    fun s _ hR => ⟨by simp [foldShift, foldBump_eq_zero h.radius_pos hR], rfl⟩,
    fun s hs => hm s (abs_le.1 hs.le), ?_⟩
  · rw [(hasDerivAt_foldShift (h.hasDerivAt hs)).deriv]
    by_cases hsR : |s| ≤ R
    · exact hv s (abs_le.1 hsR)
    · have h1 : foldBump R =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 hsR)]
          with t ht
        exact foldBump_eq_zero h.radius_pos (le_of_lt ht)
      simpa [h1.deriv_eq] using h.indep s hs
  · have hcont : ContinuousOn (fun s => γ s i) (Ioo (-ρ) ρ) :=
      (EuclideanSpace.proj i : Coords →L[ℝ] ℝ).continuous.comp_continuousOn
        h.contDiffOn.continuousOn
    intro s hs t ht hst
    by_contra hne
    obtain ⟨a, b, hab, ha, hb, heq⟩ : ∃ a b, a < b ∧ a ∈ Ioo (-ρ) ρ ∧ b ∈ Ioo (-ρ) ρ ∧
        γ a i = γ b i := by
      have he : γ s i = γ t i := by
        simpa [foldShift_apply_of_ne _ _ _ _ hi] using congrArg (fun w : Coords => w i) hst
      rcases lt_or_gt_of_ne hne with hlt | hlt
      exacts [⟨s, t, hlt, hs, ht, he⟩, ⟨t, s, hlt, ht, hs, he.symm⟩]
    have hsub' : Icc a b ⊆ Ioo (-ρ) ρ := fun x hx =>
      ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hab (hcont.mono hsub') heq
    rw [(hasDerivAt_apply (h.hasDerivAt (hsub' (Ioo_subset_Icc_self hc))) i).deriv] at hc0
    exact hgraph c (hsub' (Ioo_subset_Icc_self hc)) hc0

/-- **The first step**: the level moves to the middle and the strand is pushed. -/
theorem foldStep_base (hd : 0 < d) :
    ∀ᶠ v in 𝓝[≠] (0 : ℝ), Separates γ ρ R σ v γ →
      FoldStep γ φ ρ R B z d (v, γ, φ) (0, foldShift R v γ, φ) := by
  have hst := h.isFoldStage
  obtain ⟨ε, hε, hcur⟩ := Metric.eventually_nhds_iff.1 hst.curve
  obtain ⟨δ, hδ, hn⟩ := hst.eventually_near h hd
  filter_upwards [(h.eventually_abs_lt (lt_min hδ (half_pos h.radius_pos))).filter_mono
    nhdsWithin_le_nhds, Metric.ball_mem_nhds (0 : ℝ) hε |> mem_nhdsWithin_of_mem_nhds,
    Metric.ball_mem_nhds (0 : ℝ) hd |> mem_nhdsWithin_of_mem_nhds,
    self_mem_nhdsWithin] with v hv hvε hvd hv0 hsep τ hτ
  rw [Metric.mem_ball] at hvε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hvd
  have hfun : (1 - τ) • γ + τ • foldShift R v γ = foldShift R (τ * v) γ := by
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, foldShift]
    module
  have hcurve : IsFoldCurve γ φ ρ R B (foldShift R (τ * v) γ) φ :=
    hcur (lt_of_le_of_lt (by
      simp only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hτ.1]
      exact mul_le_of_le_one_left (abs_nonneg v) hτ.2) hvε)
  have hloc : ∀ s ∈ Ioo (-ρ) ρ, foldShift R (τ * v) γ s 0 + (1 - τ) * v = 0 →
      (|s| < δ ∧ foldBump R =ᶠ[𝓝 s] fun _ => 1) ∧ γ s 0 + v = 0 := by
    intro s hs h0
    rw [foldShift_apply_zero] at h0
    have hm := foldBump_mem R s
    obtain ⟨h1, h2⟩ := lt_min_iff.1 (hv s hs (τ * foldBump R s + (1 - τ))
      ⟨by nlinarith [hτ.1, hτ.2, hm.1], by nlinarith [hτ.1, hτ.2, hm.2]⟩ (by linarith))
    refine ⟨⟨h1, eventually_foldBump_eq_one h.radius_pos h2⟩, ?_⟩
    rw [foldBump_eq_one h.radius_pos h2.le] at h0
    linarith
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · have : |(1 - τ) * v| ≤ |v| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hτ.2)]
      exact mul_le_of_le_one_left (abs_nonneg v) (by linarith [hτ.1])
    simpa using this.trans_lt hvd
  · have hφ : (1 - τ) • φ + τ • φ = φ := by module
    simpa [hfun, hφ] using hcurve
  have key : HasFoldCrossings ρ ((1 - τ) * v) z d (foldShift R (τ * v) γ) := by
    refine ⟨fun s hs h0 => ?_, fun s hs h0 => ?_, fun s hs s' hs' h0 h0' he => ?_⟩
    · obtain ⟨⟨-, hone⟩, hγ0⟩ := hloc s hs h0
      rw [(hasDerivAt_foldShift (h.hasDerivAt hs)).deriv, hone.deriv_eq]
      intro hd0
      simp only [deriv_const, mul_zero, zero_smul, add_zero] at hd0
      by_cases hs0 : s = 0
      · subst hs0
        rw [h.apply_zero, h.level, zero_add] at hγ0
        exact hv0 hγ0
      · exact lt_irrefl (0 : ℝ) (by simpa [hd0] using h.fold s hs hs0)
    · rw [foldShift_apply_of_ne _ _ _ _ (by decide)]
      exact hn s (hloc s hs h0).1.1
    · obtain ⟨⟨-, hone⟩, hγ0⟩ := hloc s hs h0
      obtain ⟨⟨-, hone'⟩, hγ0'⟩ := hloc s' hs' h0'
      rw [foldShift_apply_of_ne _ _ _ _ (by decide),
        foldShift_apply_of_ne _ _ _ _ (by decide)] at he
      have hc : ∀ {s}, foldBump R =ᶠ[𝓝 s] (fun _ => 1) → γ s 0 + v = 0 →
          γ s 0 + v * foldBump R s = 0 := fun h1 h2 => by rw [h1.self_of_nhds, mul_one, h2]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hsep s hs s' hs' hlt (hc hone hγ0) (hc hone' hγ0')
        rw [he, sub_self, mul_zero] at this
        exact lt_irrefl _ this
      · have := hsep s' hs' s hs hlt (hc hone' hγ0') (hc hone hγ0)
        rw [he, sub_self, mul_zero] at this
        exact lt_irrefl _ this
  simpa [hfun] using key

end IsFold

end Skein.SLnCut
