/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.WellDefined
import Canon.Lemmas.Skein.TwistSurgery
import Canon.Lemmas.Skein.BallSign
import Canon.Lemmas.Skein.CableFraming
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# A twist of the framing in Euclidean 3-space

A positive twist of the framing (`Skein.IsFramingTwist`) of a framed link of `ℝ³` replaces a flat
strip of one band, inside an oriented coordinate ball, by the twisted strip.  Both framed links
are strip surgeries (`Skein.StripSurgery.surgery`) of one family of bands, along the flat and
along the twisted strip; the two strips have the same core, so the two framed links have the same
cores, and the total framing grows by one.

The framing is computed with the Gauss linking integral of an edge of the band and its core.
Between the twisted and the flat strip lies the family of strips `Skein.KauffmanSphere.untwist`
with the same core; the edge of exactly one of them meets the core, at one point and transversely,
and the jump formula for the Gauss linking integral gives the change `4π`.

## Main results

* `Skein.KauffmanSphere.IsFramingTwist.exists_bands`: the two framed links of a twist of the
  framing are swept out by families of bands with the same link of cores.
* `Skein.KauffmanSphere.IsFramingTwist.isCode`: a twist of the framing does not change the codes.
* `Skein.KauffmanSphere.IsFramingTwist.framing_eq`: a positive twist of the framing adds one to
  the total framing.
-/

open Set

open scoped Manifold ContDiff

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking StripSurgery

/-! ### The two surgeries of a twist of the framing -/

/-- The empty family of loops. -/
def noLoops : Fin 0 → ℝ × ℝ → E3 :=
  fun j => j.elim0

/-- The two framed links of a twist of the framing are the surgeries of one family of bands with
a wide flat strip, along the flat strip and along the twisted strip. -/
theorem IsFramingTwist.exists_surgery {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → E3) (φ : E3 → E3) (i₀ : Fin n) (t₀ c e : ℝ),
      IsWide 𝓘(ℝ, E3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e ∧
      (L : Set E3) = bandSet (surgery b φ i₀ t₀ c e flatStrip noLoops) ∧
      (L' : Set E3) = bandSet (surgery b φ i₀ t₀ c e twistedStrip noLoops) := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hL, hstrip⟩, hin, hin', hout⟩ := h
  obtain ⟨b', i₀, t₀, c, e, hw, hset⟩ := exists_isWide hb hφ hstrip (hL ▸ hin)
  refine ⟨n, b', φ, i₀, t₀, c, e, hw, ?_, ?_⟩
  · rw [show bandSet (surgery b' φ i₀ t₀ c e flatStrip noLoops) =
        (bandSet b' \ φ '' standardBall) ∪ φ '' stripSet flatStrip noLoops from
        bandSet_surgery hw (isStripOn_flat noLoops),
      stripSet, iUnion_of_empty, union_empty]
    have h1 := hw.inter
    rw [hset, ← hL] at h1
    rw [hset, ← hL]
    exact ((congrArg (fun s => ((L : Set E3) \ φ '' standardBall) ∪ s) h1).symm.trans
      (sdiff_union_inter _ _)).symm
  · rw [bandSet_surgery hw (isStripOn_twistedStrip noLoops), stripSet, iUnion_of_empty,
      union_empty, ← twistedStrip_image_inter, ← hin', hset, ← hL, hout]
    exact (sdiff_union_inter _ _).symm

/-- The core of a replaced band is the core of the old band, for every strip with the core of the
flat strip. -/
theorem strip_apply_zero {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {φ : E3 → E3} {i₀ : Fin n}
    {t₀ c e : ℝ} (h : IsWide 𝓘(ℝ, E3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e)
    {S : ℝ × ℝ → E3} (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0])
    (hcore : ∀ t, S (t, 0) = !₂[t, 0, 0]) (i : Fin n) (τ : ℝ) :
    StripSurgery.strip b φ i₀ t₀ c e S i (τ, 0) = b i (τ, 0) := by
  rcases strip_cases h hend i τ (s := 0) (by simp) with ⟨rfl, hτ, heq⟩ | ⟨heq, -, -⟩
  · rw [heq, mul_zero, hcore, h.apply_eq hτ (by simp), mul_zero, zero_div]
  · exact heq

/-- The core of the twisted strip is the core of the flat strip. -/
theorem twistedStrip_apply_zero (t : ℝ) : twistedStrip (t, 0) = !₂[t, 0, 0] := by
  simp [twistedStrip]

/-- **A twist of the framing does not change the cores.**  The two framed links of a twist of the
framing are swept out by families of bands with the same link of cores. -/
theorem IsFramingTwist.exists_bands {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') :
    ∃ (n : ℕ) (b b' : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b)
      (hb' : IsBandFamily 𝓘(ℝ, E3) b'), (L : Set E3) = bandSet b ∧ (L' : Set E3) = bandSet b' ∧
      coreLink b' hb' = coreLink b hb := by
  obtain ⟨n, b, φ, i₀, t₀, c, e, hw, hL, hL'⟩ := IsFramingTwist.exists_surgery h
  refine ⟨n + 0, _, _, isBandFamily_surgery hw (isStripOn_flat noLoops),
    isBandFamily_surgery hw (isStripOn_twistedStrip noLoops), hL, hL', ?_⟩
  refine Knot.Link.ext fun i θ => ?_
  induction i using Fin.addCases with
  | left i =>
    change surgery b φ i₀ t₀ c e twistedStrip noLoops (Fin.castAdd 0 i) (θ / (2 * Real.pi), 0) =
      surgery b φ i₀ t₀ c e flatStrip noLoops (Fin.castAdd 0 i) (θ / (2 * Real.pi), 0)
    rw [surgery_castAdd, surgery_castAdd,
      strip_apply_zero hw (isStripOn_twistedStrip noLoops).flat twistedStrip_apply_zero,
      strip_apply_zero hw (isStripOn_flat noLoops).flat (fun t => by simp [flatStrip])]
  | right j => exact j.elim0

/-- (LT1) **A twist of the framing does not change the codes.**  Every code of a framed link of
`ℝ³` is a code of the framed link with one more twist of the framing. -/
theorem IsFramingTwist.isCode {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') {P : PD} (hP : IsCode L P) :
    IsCode L' P := by
  obtain ⟨n, b, b', hb, hb', hL, hL', hcore⟩ := IsFramingTwist.exists_bands h
  obtain ⟨o, ho⟩ := hP.of_bands hb hL
  exact ⟨n, b', hb', o, hL', hcore ▸ ho⟩

/-! ### The angle of the twisted strip -/

/-- Outside the twist the angle of the twisted strip is `0` or a full turn. -/
theorem cos_sin_twistAngle_of_one_le {t : ℝ} (h : 1 ≤ |t|) :
    Real.cos (twistAngle t) = 1 ∧ Real.sin (twistAngle t) = 0 := by
  rcases le_abs'.1 h with h | h
  · have h0 : twistAngle t = 0 := by
      unfold twistAngle
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    rw [h0, Real.cos_zero, Real.sin_zero]
    exact ⟨rfl, rfl⟩
  · have h1 : twistAngle t = 2 * Real.pi := by
      unfold twistAngle
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    rw [h1, Real.cos_two_pi, Real.sin_two_pi]
    exact ⟨rfl, rfl⟩

/-- In the middle of the twist the angle of the twisted strip is a half turn. -/
theorem twistAngle_zero : twistAngle 0 = Real.pi := by
  unfold twistAngle
  rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, Real.smoothTransition_half]
  ring

/-- The angle of the twisted strip grows at the rate `2π` in the middle of the twist. -/
theorem hasDerivAt_twistAngle_zero : HasDerivAt twistAngle (2 * Real.pi) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).add_const 1).div_const 2
  have h2 : HasDerivAt Real.smoothTransition 2 (((0 : ℝ) + 1) / 2) := by
    rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num]
    exact Real.smoothTransition_hasDerivAt_half
  have h3 := (h2.comp 0 h1).const_mul (2 * Real.pi)
  have e : 2 * Real.pi * (2 * (1 / 2)) = 2 * Real.pi := by ring
  rw [e] at h3
  exact h3

/-- The twisted strip is upside down in the middle of the twist only. -/
theorem eq_zero_of_cos_twistAngle {t : ℝ} (h : Real.cos (twistAngle t) = -1) : t = 0 := by
  have h1 : Real.cos (twistAngle t - Real.pi) = 1 := by rw [Real.cos_sub_pi, h, neg_neg]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h1
  have h0 := Real.smoothTransition.nonneg ((t + 1) / 2)
  have h1' := Real.smoothTransition.le_one ((t + 1) / 2)
  have hpi := Real.pi_pos
  unfold twistAngle at hk
  have hS : Real.smoothTransition ((t + 1) / 2) = 1 / 2 + k := by
    have h2 : Real.pi * (2 * Real.smoothTransition ((t + 1) / 2) - 1 - 2 * k) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hpi.ne'
    · linarith
  have hk0 : k = 0 := by
    have h2 : (-1 : ℝ) < k := by linarith
    have h3 : (k : ℝ) < 1 := by linarith
    have h2' : (-1 : ℤ) < k := by exact_mod_cast h2
    have h3' : k < 1 := by exact_mod_cast h3
    omega
  rw [hk0, Int.cast_zero, add_zero] at hS
  have h4 := Real.smoothTransition_eq_half_iff.1 hS
  linarith

/-! ### The strips between the twisted and the flat strip -/

/-- The strips between the twisted strip (`u = -1/2`) and the flat strip (`u = 1/2`), all with
the core of the flat strip: in the cross-section of the strip at the point `t` of the axis, the
end `(cos (twistAngle t), sin (twistAngle t)) / 4` of the twisted strip moves along a straight
line to the end `(1, 0) / 4` of the flat strip. -/
def untwist (u : ℝ) (q : ℝ × ℝ) : E3 :=
  !₂[q.1, q.2 / 4 * ((1 / 2 - u) * Real.cos (twistAngle q.1) + (1 / 2 + u)),
    q.2 / 4 * ((1 / 2 - u) * Real.sin (twistAngle q.1))]

/-- The first of the strips is the twisted strip. -/
theorem untwist_neg_half : untwist (-(1 / 2)) = twistedStrip := by
  funext q
  have e1 : q.2 / 4 * ((1 / 2 - -(1 / 2)) * Real.cos (twistAngle q.1) + (1 / 2 + -(1 / 2))) =
      q.2 / 4 * Real.cos (twistAngle q.1) := by ring
  have e2 : q.2 / 4 * ((1 / 2 - -(1 / 2)) * Real.sin (twistAngle q.1)) =
      q.2 / 4 * Real.sin (twistAngle q.1) := by ring
  rw [untwist, twistedStrip, e1, e2]

/-- The last of the strips is the flat strip. -/
theorem untwist_half : untwist (1 / 2) = flatStrip := by
  funext q
  have e1 : q.2 / 4 * ((1 / 2 - 1 / 2) * Real.cos (twistAngle q.1) + (1 / 2 + 1 / 2)) =
      q.2 / 4 := by ring
  have e2 : q.2 / 4 * ((1 / 2 - 1 / 2) * Real.sin (twistAngle q.1)) = 0 := by ring
  rw [untwist, flatStrip, e1, e2]

/-- Outside the twist the strips are the flat strip. -/
theorem untwist_of_one_le (u : ℝ) {t : ℝ} (ht : 1 ≤ |t|) (s : ℝ) :
    untwist u (t, s) = !₂[t, s / 4, 0] := by
  obtain ⟨hc, hs⟩ := cos_sin_twistAngle_of_one_le ht
  have e1 : s / 4 * ((1 / 2 - u) * 1 + (1 / 2 + u)) = s / 4 := by ring
  have e2 : s / 4 * ((1 / 2 - u) * 0) = 0 := by ring
  simp only [untwist]
  rw [hc, hs, e1, e2]

/-- The strips depend smoothly on all variables. -/
theorem contDiff_untwist : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => untwist p.1 p.2 := by
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => twistAngle p.2.1 :=
    StripSurgery.contDiff_twistAngle.comp (contDiff_fst.comp contDiff_snd)
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 / 4 :=
    (contDiff_snd.comp contDiff_snd).div_const 4
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_fst.comp contDiff_snd : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1)
  · exact (hs.mul (((contDiff_const.sub hu).mul hθ.cos).add (contDiff_const.add hu)) :
      ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        p.2.2 / 4 * ((1 / 2 - p.1) * Real.cos (twistAngle p.2.1) + (1 / 2 + p.1)))
  · exact (hs.mul ((contDiff_const.sub hu).mul hθ.sin) :
      ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        p.2.2 / 4 * ((1 / 2 - p.1) * Real.sin (twistAngle p.2.1)))

/-- The strips lie in the standard ball. -/
theorem untwist_mem_standardBall {u t s : ℝ} (hu : |u| ≤ 1 / 2) (ht : |t| ≤ 3) (hs : |s| ≤ 1) :
    untwist u (t, s) ∈ standardBall := by
  have hc := abs_le.1 (Real.abs_cos_le_one (twistAngle t))
  have hsn := abs_le.1 (Real.abs_sin_le_one (twistAngle t))
  have hu' := abs_le.1 hu
  have h4 : |s / 4| ≤ 1 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  have hx : |(1 / 2 - u) * Real.cos (twistAngle t) + (1 / 2 + u)| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [hc.1, hc.2, hu'.1, hu'.2]
  have hy : |(1 / 2 - u) * Real.sin (twistAngle t)| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [hsn.1, hsn.2, hu'.1, hu'.2]
  have hx' : |s / 4 * ((1 / 2 - u) * Real.cos (twistAngle t) + (1 / 2 + u))| ≤ 3 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (s / 4),
      abs_nonneg ((1 / 2 - u) * Real.cos (twistAngle t) + (1 / 2 + u))]
  have hy' : |s / 4 * ((1 / 2 - u) * Real.sin (twistAngle t))| ≤ 3 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (s / 4), abs_nonneg ((1 / 2 - u) * Real.sin (twistAngle t))]
  intro k
  fin_cases k
  · exact ht
  · exact hx'
  · exact hy'

/-! ### The edge of the strips and the core -/

section

variable {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {φ : E3 → E3} {i₀ : Fin n} {t₀ c e : ℝ}

/-- The window coordinate of the base point of the window is `0`. -/
theorem coord_self : coord t₀ c t₀ = 0 := by
  simp [coord]

/-- The triple product of the velocities of the edge and the core at their common point and of
the velocity of the edge in the family, in terms of the partial derivatives `X`, `Y`, `Z` of the
coordinate ball. -/
theorem det3_untwist (X Y Z : ℝ × ℝ × ℝ) (c e : ℝ) :
    det3 (c⁻¹ • (X - (e * Real.pi / 4) • Z)) (c⁻¹ • X) ((e / 2) • Y - 0) =
      -(Real.pi / 8 * (c⁻¹ * c⁻¹) * (e * e) * det3 X Y Z) := by
  simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero]
  ring

/-- The edge `s = 1` of the strips at the base point of the window, in coordinates. -/
theorem coords3_strip_untwist_base
    (h : IsWide 𝓘(ℝ, E3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e) (v : ℝ) :
    coords3 (StripSurgery.strip b φ i₀ t₀ c e (untwist v) i₀ (t₀, 1)) =
      cubeMap φ (0, e * v / 2, 0) := by
  have hend : ∀ t s, 2 ≤ |t| → untwist v (t, s) = !₂[t, s / 4, 0] :=
    fun t s ht => untwist_of_one_le v (by linarith) s
  have e1 : e * 1 / 4 * ((1 / 2 - v) * -1 + (1 / 2 + v)) = e * v / 2 := by ring
  have e2 : e * 1 / 4 * ((1 / 2 - v) * 0) = 0 := by ring
  rw [strip_eq_of_le h hend (by rw [coord_self, abs_zero]; norm_num) (by norm_num), coord_self,
    ← cubeMap_coords3]
  simp only [untwist, twistAngle_zero, Real.cos_pi, Real.sin_pi]
  rw [e1, e2]
  rfl

/-- The edge `s = 1` of the middle strip near the base point of the window, in coordinates. -/
theorem coords3_strip_untwist_eventuallyEq
    (h : IsWide 𝓘(ℝ, E3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e) :
    (fun τ => coords3 (StripSurgery.strip b φ i₀ t₀ c e (untwist 0) i₀ (τ, 1))) =ᶠ[nhds t₀]
      fun τ => cubeMap φ ((τ - t₀) / c,
        e / 4 * ((1 / 2) * Real.cos (twistAngle ((τ - t₀) / c)) + 1 / 2),
        e / 4 * ((1 / 2) * Real.sin (twistAngle ((τ - t₀) / c)))) := by
  have hend : ∀ t s, 2 ≤ |t| → untwist 0 (t, s) = !₂[t, s / 4, 0] :=
    fun t s ht => untwist_of_one_le 0 (by linarith) s
  have hev1 : ∀ᶠ τ in nhds t₀, |coord t₀ c τ| < 5 / 2 :=
    (continuous_abs_coord t₀).continuousAt.eventually
      (gt_mem_nhds (show |coord t₀ c t₀| < 5 / 2 by rw [coord_self, abs_zero]; norm_num))
  have hev2 := eventually_coord_eq h (τ₀ := t₀) (by rw [coord_self, abs_zero]; norm_num)
  filter_upwards [hev1, hev2] with τ h1 h2
  rw [strip_eq_of_lt h hend h1, h2, clamp_of_abs_le (by norm_num), sub_self, round_zero,
    Int.cast_zero, sub_zero, ← cubeMap_coords3]
  simp only [untwist, sub_zero, add_zero, mul_one]
  rfl

/-- The core near the base point of the window, in coordinates. -/
theorem coords3_core_eventuallyEq
    (h : IsWide 𝓘(ℝ, E3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e) :
    (fun τ => coords3 (b i₀ (τ, 0))) =ᶠ[nhds t₀] fun τ => cubeMap φ ((τ - t₀) / c, 0, 0) := by
  have hev1 : ∀ᶠ τ in nhds t₀, |coord t₀ c τ| < 5 / 2 :=
    (continuous_abs_coord t₀).continuousAt.eventually
      (gt_mem_nhds (show |coord t₀ c t₀| < 5 / 2 by rw [coord_self, abs_zero]; norm_num))
  have hev2 := eventually_coord_eq h (τ₀ := t₀) (by rw [coord_self, abs_zero]; norm_num)
  filter_upwards [hev1, hev2] with τ h1 h2
  rw [h.apply_eq (by linarith) (by norm_num), h2, sub_self, round_zero, Int.cast_zero, sub_zero,
    mul_zero, zero_div, ← cubeMap_coords3]
  rfl

/-- The velocity of the edge `s = 1` of the middle strip at the base point of the window. -/
theorem hasDerivAt_strip_untwist
    (h : IsWide 𝓘(ℝ, E3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e) :
    HasDerivAt (fun τ => coords3 (StripSurgery.strip b φ i₀ t₀ c e (untwist 0) i₀ (τ, 1)))
      (c⁻¹ • (fderiv ℝ (cubeMap φ) (0, 0, 0) (1, 0, 0) -
        (e * Real.pi / 4) • fderiv ℝ (cubeMap φ) (0, 0, 0) (0, 0, 1))) t₀ := by
  have hΦ : Differentiable ℝ (cubeMap φ) :=
    (contDiff_cubeMap h.isOrientedBall.contDiff).differentiable (by simp)
  have hτ : HasDerivAt (fun τ : ℝ => (τ - t₀) / c) c⁻¹ t₀ := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t₀).sub_const t₀).div_const c
  have hA : HasDerivAt (fun τ : ℝ => twistAngle ((τ - t₀) / c)) (c⁻¹ • (2 * Real.pi)) t₀ :=
    HasDerivAt.scomp_of_eq (g₁ := twistAngle) (h := fun τ : ℝ => (τ - t₀) / c) t₀
      hasDerivAt_twistAngle_zero hτ (by simp)
  have hA0 : twistAngle ((t₀ - t₀) / c) = Real.pi := by
    rw [sub_self, zero_div, twistAngle_zero]
  have hP := hτ.prodMk ((((hA.cos.const_mul (1 / 2)).add_const (1 / 2)).const_mul (e / 4)).prodMk
    ((hA.sin.const_mul (1 / 2)).const_mul (e / 4)))
  rw [hA0, Real.sin_pi, Real.cos_pi] at hP
  have hpt : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = ((t₀ - t₀) / c,
      e / 4 * (1 / 2 * Real.cos (twistAngle ((t₀ - t₀) / c)) + 1 / 2),
      e / 4 * (1 / 2 * Real.sin (twistAngle ((t₀ - t₀) / c)))) := by
    rw [hA0, Real.sin_pi, Real.cos_pi]
    simp
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq t₀ (hΦ (0, 0, 0)).hasFDerivAt hP hpt
  have hval : (c⁻¹, e / 4 * (1 / 2 * (-(0 : ℝ) * c⁻¹ • (2 * Real.pi))),
      e / 4 * (1 / 2 * (-1 * c⁻¹ • (2 * Real.pi)))) =
      c⁻¹ • (((1 : ℝ), (0 : ℝ), (0 : ℝ)) - (e * Real.pi / 4) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := by
    simp only [Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  rw [hval, map_smul, map_sub, map_smul] at hcomp
  exact hcomp.congr_of_eventuallyEq (coords3_strip_untwist_eventuallyEq h)

/-- The velocity of the core at the base point of the window. -/
theorem hasDerivAt_coords3_core
    (h : IsWide 𝓘(ℝ, E3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e) :
    HasDerivAt (fun τ => coords3 (b i₀ (τ, 0)))
      (c⁻¹ • fderiv ℝ (cubeMap φ) (0, 0, 0) (1, 0, 0)) t₀ := by
  have hΦ : Differentiable ℝ (cubeMap φ) :=
    (contDiff_cubeMap h.isOrientedBall.contDiff).differentiable (by simp)
  have hτ : HasDerivAt (fun τ : ℝ => (τ - t₀) / c) c⁻¹ t₀ := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t₀).sub_const t₀).div_const c
  have hP := hτ.prodMk ((hasDerivAt_const t₀ (0 : ℝ)).prodMk (hasDerivAt_const t₀ (0 : ℝ)))
  have hpt : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = ((t₀ - t₀) / c, 0, 0) := by simp
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq t₀ (hΦ (0, 0, 0)).hasFDerivAt hP hpt
  have hval : (c⁻¹, (0 : ℝ), (0 : ℝ)) = c⁻¹ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    simp
  rw [hval, map_smul] at hcomp
  exact hcomp.congr_of_eventuallyEq (coords3_core_eventuallyEq h)

/-- The velocity, in the family of strips, of the point of the edge `s = 1` over the base point
of the window. -/
theorem hasDerivAt_strip_untwist_param
    (h : IsWide 𝓘(ℝ, E3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e) :
    HasDerivAt (fun v => coords3 (StripSurgery.strip b φ i₀ t₀ c e (untwist v) i₀ (t₀, 1)))
      ((e / 2) • fderiv ℝ (cubeMap φ) (0, 0, 0) (0, 1, 0)) 0 := by
  have hΦ : Differentiable ℝ (cubeMap φ) :=
    (contDiff_cubeMap h.isOrientedBall.contDiff).differentiable (by simp)
  have hv : HasDerivAt (fun v : ℝ => e * v / 2) (e / 2) 0 := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id (0 : ℝ)).const_mul e).div_const 2
  have hP := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
    (hv.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have hpt : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0, e * 0 / 2, 0) := by simp
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hΦ (0, 0, 0)).hasFDerivAt hP hpt
  have hval : ((0 : ℝ), e / 2, (0 : ℝ)) = (e / 2) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    simp
  rw [hval, map_smul] at hcomp
  have hfun : (fun v => coords3 (StripSurgery.strip b φ i₀ t₀ c e (untwist v) i₀ (t₀, 1))) =
      (cubeMap φ) ∘ fun v : ℝ => ((0 : ℝ), e * v / 2, (0 : ℝ)) :=
    funext fun v => coords3_strip_untwist_base h v
  rw [hfun]
  exact hcomp

end

/-! ### The framing of the two surgeries -/

section

variable {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {φ : E3 → E3} {i₀ : Fin n} {t₀ c e : ℝ}

/-- **The edge of the twisted strip links the core once more than the edge of the flat strip.**
In the family of strips between the two, the edge `s = 1` meets the core for the middle strip
only, at the base point of the window, and crosses it there from the positive to the negative
side. -/
theorem gaussLinking_strip_twistedStrip
    (h : IsWide 𝓘(ℝ, E3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e) :
    gaussLinking 1 (fun τ => coords3 (StripSurgery.strip b φ i₀ t₀ c e twistedStrip i₀ (τ, 1)))
        (fun τ => coords3 (b i₀ (τ, 0))) =
      gaussLinking 1 (fun τ => coords3 (StripSurgery.strip b φ i₀ t₀ c e flatStrip i₀ (τ, 1)))
        (fun τ => coords3 (b i₀ (τ, 0))) + 4 * Real.pi := by
  have hend : ∀ u t s, 2 ≤ |t| → untwist u (t, s) = !₂[t, s / 4, 0] :=
    fun u t s ht => untwist_of_one_le u (by linarith) s
  have hsm₁ : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      coords3 (StripSurgery.strip b φ i₀ t₀ c e (untwist p.1) i₀ (p.2, 1)) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        StripSurgery.strip b φ i₀ t₀ c e (untwist p.1) i₀ p.2 :=
      contMDiff_iff_contDiff.1 (contMDiff_strip h contDiff_untwist hend i₀)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1, p.2, 1) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    exact (coords3.contDiff.comp (h1.comp h2)).of_le ENat.LEInfty.out
  have hsm₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => coords3 (b i₀ (p.2, 0)) :=
    (coords3.contDiff.comp ((h.isBandFamily.contDiff i₀).comp
      (contDiff_snd.prodMk contDiff_const))).of_le ENat.LEInfty.out
  have h0 : coords3 (StripSurgery.strip b φ i₀ t₀ c e (untwist 0) i₀ (t₀, 1)) =
      coords3 (b i₀ (t₀, 0)) := by
    rw [coords3_strip_untwist_base h 0,
      h.apply_eq (by rw [coord_self, abs_zero]; norm_num) (by norm_num), coord_self,
      ← cubeMap_coords3]
    simp only [mul_zero, zero_div]
    rfl
  have honly : ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ τ₁ τ₂ : ℝ,
      coords3 (StripSurgery.strip b φ i₀ t₀ c e (untwist u) i₀ (τ₁, 1)) =
        coords3 (b i₀ (τ₂, 0)) →
      u = 0 ∧ (∃ m : ℤ, τ₁ = t₀ + m * 1) ∧ ∃ k : ℤ, τ₂ = t₀ + k * 1 := by
    intro u hu τ₁ τ₂ heq
    have heq' := coords3_injective heq
    rcases strip_cases h (hend u) i₀ τ₁ (s := 1) (by norm_num) with ⟨-, hτ₁, hs⟩ | ⟨hs, -, -⟩
    · have hmem : untwist u (coord t₀ c τ₁, e * 1) ∈ standardBall :=
        untwist_mem_standardBall (abs_le.2 hu) hτ₁ (by rw [mul_one, h.abs_e])
      have hτ₂ : |coord t₀ c τ₂| ≤ 3 :=
        (h.of_mem_image (s := 0) (by norm_num) ⟨_, hmem, hs.symm.trans heq'⟩).2
      have h2 := h.apply_eq hτ₂ (s := 0) (by norm_num)
      have h3 : untwist u (coord t₀ c τ₁, e * 1) = !₂[coord t₀ c τ₂, e * 0 / 4, 0] :=
        h.isOrientedBall.2.2 hmem
          (StripSurgery.flat_mem_standardBall hτ₂ (by rw [mul_zero]; norm_num))
          (hs.symm.trans (heq'.trans h2))
      have h30 := congrArg (fun v : E3 => v 0) h3
      have h31 := congrArg (fun v : E3 => v 1) h3
      have h32 := congrArg (fun v : E3 => v 2) h3
      simp only [untwist, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h30 h31 h32
      have he : e ≠ 0 := by
        intro he
        have := h.abs_e
        rw [he, abs_zero] at this
        exact zero_ne_one this
      have hX : (1 / 2 - u) * Real.cos (twistAngle (coord t₀ c τ₁)) + (1 / 2 + u) = 0 := by
        have h4 : e * ((1 / 2 - u) * Real.cos (twistAngle (coord t₀ c τ₁)) + (1 / 2 + u)) = 0 := by
          linear_combination 4 * h31
        exact (mul_eq_zero.1 h4).resolve_left he
      have hY : (1 / 2 - u) * Real.sin (twistAngle (coord t₀ c τ₁)) = 0 := by
        have h4 : e * ((1 / 2 - u) * Real.sin (twistAngle (coord t₀ c τ₁))) = 0 := by
          linear_combination 4 * h32
        exact (mul_eq_zero.1 h4).resolve_left he
      have hcs := Real.cos_sq_add_sin_sq (twistAngle (coord t₀ c τ₁))
      have hu0 : u = 0 := by
        linear_combination (1 / 2) * (1 / 2 - u) ^ 2 * hcs -
          (1 / 2) * ((1 / 2 - u) * Real.cos (twistAngle (coord t₀ c τ₁)) - (1 / 2 + u)) * hX -
          (1 / 2) * ((1 / 2 - u) * Real.sin (twistAngle (coord t₀ c τ₁))) * hY
      have hcos : Real.cos (twistAngle (coord t₀ c τ₁)) = -1 := by
        rw [hu0] at hX
        linarith
      have hco₁ : coord t₀ c τ₁ = 0 := eq_zero_of_cos_twistAngle hcos
      have hco₂ : coord t₀ c τ₂ = 0 := by rw [← h30, hco₁]
      have hm₁ := mul_coord h.c_ne t₀ τ₁
      have hm₂ := mul_coord h.c_ne t₀ τ₂
      rw [hco₁, mul_zero, add_zero] at hm₁
      rw [hco₂, mul_zero, add_zero] at hm₂
      exact ⟨hu0, ⟨round (τ₁ - t₀), by rw [mul_one]; exact hm₁.symm⟩,
        ⟨round (τ₂ - t₀), by rw [mul_one]; exact hm₂.symm⟩⟩
    · have h2 := h.isBandFamily.2.2.2.1 i₀ i₀ τ₁ 1 τ₂ 0 (by norm_num) (by norm_num)
        (hs.symm.trans heq')
      exact absurd h2.2.1 one_ne_zero
  have hd₁ := (hasDerivAt_strip_untwist h).deriv
  have hd₂ := (hasDerivAt_coords3_core h).deriv
  have hd₃ := (hasDerivAt_strip_untwist_param h).deriv
  have hd₄ : deriv (fun _ : ℝ => coords3 (b i₀ (t₀, 0))) 0 = 0 := deriv_const _ _
  have hdet : det3
      (deriv (fun τ => coords3 (StripSurgery.strip b φ i₀ t₀ c e (untwist 0) i₀ (τ, 1))) t₀)
      (deriv (fun τ => coords3 (b i₀ (τ, 0))) t₀)
      (deriv (fun v => coords3 (StripSurgery.strip b φ i₀ t₀ c e (untwist v) i₀ (t₀, 1))) 0 -
        deriv (fun _ : ℝ => coords3 (b i₀ (t₀, 0))) 0) < 0 := by
    rw [hd₁, hd₂, hd₃, hd₄, det3_untwist, h.e_mul_e, mul_one]
    have hpos := h.isOrientedBall.det3_pos (0, 0, 0)
    have hc2 : 0 < c⁻¹ * c⁻¹ := mul_self_pos.2 (inv_ne_zero h.c_ne)
    have hpi := Real.pi_pos
    have := mul_pos (mul_pos (by positivity : 0 < Real.pi / 8) hc2) hpos
    linarith
  have key := gaussLinking_jump (T := 1) (a := -(1 / 2)) (b := 1 / 2) (s₀ := t₀) (t₀ := t₀)
    (c₁ := fun u τ => coords3 (StripSurgery.strip b φ i₀ t₀ c e (untwist u) i₀ (τ, 1)))
    (c₂ := fun _ τ => coords3 (b i₀ (τ, 0))) one_pos (by norm_num) (by norm_num) hsm₁ hsm₂
    (fun u τ => by rw [strip_add_one h])
    (fun _ τ => by rw [h.isBandFamily.2.1 i₀ τ 0]) h0 honly hdet.ne
  rw [Real.sign_of_neg hdet, untwist_half, untwist_neg_half] at key
  linarith

end

/-- The framing integral of the surgery along the twisted strip is that of the surgery along the
flat strip plus `4π`. -/
theorem framingIntegral_surgery_twistedStrip {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {φ : E3 → E3}
    {i₀ : Fin n} {t₀ c e : ℝ}
    (h : IsWide 𝓘(ℝ, E3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e) :
    framingIntegral (surgery b φ i₀ t₀ c e twistedStrip noLoops) =
      framingIntegral (surgery b φ i₀ t₀ c e flatStrip noLoops) + 4 * Real.pi := by
  have hb₁ : IsBandFamily 𝓘(ℝ, E3) (surgery b φ i₀ t₀ c e flatStrip noLoops) :=
    isBandFamily_surgery h (isStripOn_flat noLoops)
  have hb₂ : IsBandFamily 𝓘(ℝ, E3) (surgery b φ i₀ t₀ c e twistedStrip noLoops) :=
    isBandFamily_surgery h (isStripOn_twistedStrip noLoops)
  have hflat : ∀ t s, 2 ≤ |t| → flatStrip (t, s) = !₂[t, s / 4, 0] := fun _ _ _ => rfl
  have hterm : ∀ i : Fin (n + 0),
      gaussLinking 1 (edgeCurve (surgery b φ i₀ t₀ c e twistedStrip noLoops) i 1)
          (edgeCurve (surgery b φ i₀ t₀ c e twistedStrip noLoops) i (-1)) =
        gaussLinking 1 (edgeCurve (surgery b φ i₀ t₀ c e flatStrip noLoops) i 1)
          (edgeCurve (surgery b φ i₀ t₀ c e flatStrip noLoops) i (-1)) +
          if i = Fin.castAdd 0 i₀ then 4 * Real.pi else 0 := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [if_pos rfl,
          ← hb₂.gaussLinking_edgeCurve_of_ne (Fin.castAdd 0 i) (t := 1) (t' := 0) (by norm_num)
            (by norm_num) one_ne_zero,
          ← hb₁.gaussLinking_edgeCurve_of_ne (Fin.castAdd 0 i) (t := 1) (t' := 0) (by norm_num)
            (by norm_num) one_ne_zero]
        have e1 : ∀ S : ℝ × ℝ → E3, edgeCurve (surgery b φ i t₀ c e S noLoops) (Fin.castAdd 0 i) 1 =
            fun τ => coords3 (StripSurgery.strip b φ i t₀ c e S i (τ, 1)) := fun S => by
          funext τ
          rw [edgeCurve, surgery_castAdd]
        have e0 : ∀ S : ℝ × ℝ → E3, (∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) →
            (∀ t, S (t, 0) = !₂[t, 0, 0]) →
            edgeCurve (surgery b φ i t₀ c e S noLoops) (Fin.castAdd 0 i) 0 =
              fun τ => coords3 (b i (τ, 0)) := fun S hS hS0 => by
          funext τ
          rw [edgeCurve, surgery_castAdd, strip_apply_zero h hS hS0]
        rw [e1, e1, e0 _ (isStripOn_twistedStrip noLoops).flat twistedStrip_apply_zero,
          e0 _ hflat (fun t => by simp [flatStrip])]
        exact gaussLinking_strip_twistedStrip h
      · rw [if_neg (fun hh => hi (Fin.castAdd_injective n 0 hh))]
        have e1 : ∀ t, edgeCurve (surgery b φ i₀ t₀ c e twistedStrip noLoops) (Fin.castAdd 0 i) t =
            edgeCurve (surgery b φ i₀ t₀ c e flatStrip noLoops) (Fin.castAdd 0 i) t := by
          intro t
          funext τ
          rw [edgeCurve, edgeCurve, surgery_castAdd, surgery_castAdd, strip_eq_of_ne hi,
            strip_eq_of_ne hi]
        rw [e1, e1]
        exact (add_zero _).symm
    | right j => exact j.elim0
  unfold framingIntegral
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- (LT2) **A positive twist of the framing adds one to the framing.** -/
theorem IsFramingTwist.framing_eq {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') :
    L'.framing = L.framing + 1 := by
  obtain ⟨n, b, φ, i₀, t₀, c, e, hw, hL, hL'⟩ := IsFramingTwist.exists_surgery h
  have hb₁ : IsBandFamily 𝓘(ℝ, E3) (surgery b φ i₀ t₀ c e flatStrip noLoops) :=
    isBandFamily_surgery hw (isStripOn_flat noLoops)
  have hb₂ : IsBandFamily 𝓘(ℝ, E3) (surgery b φ i₀ t₀ c e twistedStrip noLoops) :=
    isBandFamily_surgery hw (isStripOn_twistedStrip noLoops)
  refine FramedLink.framing_eq_of_framingIntegral_eq L' hb₂ hL' ?_
  rw [framingIntegral_surgery_twistedStrip hw, L.framingIntegral_eq hb₁ hL]
  push_cast
  ring

end KauffmanSphere

end Skein
