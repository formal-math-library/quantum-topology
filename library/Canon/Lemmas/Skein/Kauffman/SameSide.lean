/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Skein.Kauffman.Code
import Canon.Lemmas.Skein.Kauffman.StandardCrossing
import Canon.Lemmas.Skein.SameSideManifold
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# The same side of the band is up on both strands of a crossing

When the two strands of a crossing of a family of bands lie on the same band, the two smoothings
of the crossing are swept out by families of bands only if the same side of the band is up on
both strands; otherwise one of the smoothings consists of two Möbius bands.  This file names the
condition and gives the three ways in which it is obtained and carried along.  It also names the
stronger condition that the bands lie face up on both strands of the crossing, under which a
smoothing keeps the same side of every band up.

## Main definitions

* `Skein.KauffmanSphere.SameSideUp`: whenever the upper and the lower band of the standard
  crossing, seen through a chart, are lengthwise pieces of the same band, the same side of that
  band is up on both.
* `Skein.KauffmanSphere.FaceDown`: a band passes the crossing with its face down.
* `Skein.KauffmanSphere.FaceUp`: the bands lie face up on both strands of the crossing.

## Main results

* `Skein.KauffmanSphere.sameSideUp_of_framedLinks`: the condition holds when the two smoothings
  are framed links.
* `Skein.KauffmanSphere.SameSideUp.comp`: it is carried along by an injective map.
* `Skein.KauffmanSphere.sameSideUp_of_witness`: it is enough to check it on one way of reading
  the two strands as pieces of bands.
* `Skein.KauffmanSphere.faceUp_of_witness`: so for the bands lying face up.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- The same side of the band is up on both strands of the crossing of the family of bands `b`
seen through the chart `φ`: whenever the upper band and the lower band of the standard crossing
are lengthwise pieces of the same band `b i`, run through with speeds `c₁`, `c₂` and transverse
signs `e₁`, `e₂`, the number `c₁ e₁ c₂ e₂` is negative.  Nothing is asked when the two strands
lie on different bands. -/
def SameSideUp {V : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → V) (φ : E3 → V) : Prop :=
  ∀ (i : Fin n) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ), c₁ ≠ 0 → c₂ ≠ 0 → |e₁| = 1 → |e₂| = 1 →
    (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s))) →
    (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s))) →
    c₁ * e₁ * (c₂ * e₂) < 0

/-- The band `b i` passes the crossing of the family of bands `b`, seen through the chart `φ`,
with its face down: it carries the upper band of the standard crossing as a lengthwise piece with
speed `c` and transverse sign `e` such that `c e < 0`, or the lower band with `0 < c e`.  (The
upper band of the standard crossing is parametrised along the orientation of the plane of the
chart and the lower band against it.) -/
def FaceDown {V : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → V) (φ : E3 → V) (i : Fin n) : Prop :=
  ∃ t c e : ℝ, c ≠ 0 ∧ |e| = 1 ∧
    ((∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b i (t + c * x, e * s) = φ (overStrip (x, s))) ∧ c * e < 0 ∨
      (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b i (t + c * y, e * s) = φ (underStrip (y, s))) ∧ 0 < c * e)

/-- The bands of the family `b` lie face up on both strands of the crossing seen through the
chart `φ`: whenever the upper band of the standard crossing is a lengthwise piece of a band, run
through with speed `c` and transverse sign `e`, the number `c e` is positive, and whenever the
lower band is, it is negative. -/
def FaceUp {V : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → V) (φ : E3 → V) : Prop :=
  (∀ (i : Fin n) (t c e : ℝ), c ≠ 0 → |e| = 1 →
    (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t + c * x, e * s) = φ (overStrip (x, s))) → 0 < c * e) ∧
  ∀ (i : Fin n) (t c e : ℝ), c ≠ 0 → |e| = 1 →
    (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t + c * y, e * s) = φ (underStrip (y, s))) → c * e < 0

/-- If the bands lie face up on both strands of a crossing, the same side is up on both. -/
theorem FaceUp.sameSideUp {V : Type*} {n : ℕ} {b : Fin n → ℝ × ℝ → V} {φ : E3 → V}
    (h : FaceUp b φ) : SameSideUp b φ :=
  fun i t₁ c₁ e₁ t₂ c₂ e₂ hc₁ hc₂ he₁ he₂ ho hu =>
    mul_neg_of_pos_of_neg (h.1 i t₁ c₁ e₁ hc₁ he₁ ho) (h.2 i t₂ c₂ e₂ hc₂ he₂ hu)

/-- If the bands lie face up on both strands of a crossing, no band passes it face down. -/
theorem FaceUp.not_faceDown {V : Type*} {n : ℕ} {b : Fin n → ℝ × ℝ → V} {φ : E3 → V}
    (h : FaceUp b φ) (i : Fin n) : ¬ FaceDown b φ i := by
  rintro ⟨t, c, e, hc, he, ⟨ho, hlt⟩ | ⟨hu, hgt⟩⟩
  · exact absurd (h.1 i t c e hc he ho) (not_lt.2 hlt.le)
  · exact absurd (h.2 i t c e hc he hu) (not_lt.2 hgt.le)

/-- The same side is up on both strands of a crossing whose two smoothings are framed links. -/
theorem sameSideUp_of_framedLinks {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ)
    (hinj : InjOn φ standardBall)
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {L0 Li : FramedLink 𝓘(ℝ, E3) E3}
    (h0 : (L0 : Set E3) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hi : (Li : Set E3) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (hout0 : bandSet b \ φ '' standardBall = (L0 : Set E3) \ φ '' standardBall)
    (houti : bandSet b \ φ '' standardBall = (Li : Set E3) \ φ '' standardBall) :
    SameSideUp b φ := by
  obtain ⟨n₀, b₀, hb₀, hL0⟩ := L0.exists_bands
  obtain ⟨n₁, b₁, hb₁, hLi⟩ := Li.exists_bands
  have e0 : (L0 : Set E3) = bandSet b₀ := hL0
  have ei : (Li : Set E3) = bandSet b₁ := hLi
  rw [e0] at h0 hout0
  rw [ei] at hi houti
  intro i t₁ c₁ e₁ t₂ c₂ e₂ hc₁ hc₂ he₁ he₂ hover hunder
  exact mul_mul_mul_neg_of_crossing_of_eq hb hφ.contMDiff hinj hc₁ hc₂ he₁ he₂ hover hunder hP hb₀
    hb₁ h0 hi hout0 houti

/-- The condition is carried along by an injective map `J` which carries the two bands of the
crossing in the chart `φ` to the two bands of the crossing in the chart `A`. -/
theorem SameSideUp.comp {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {φ A J : E3 → E3}
    (h : SameSideUp b φ) (hJ : Function.Injective J)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      J (φ (overStrip (x, s))) = A (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      J (φ (underStrip (y, s))) = A (underStrip (y, s))) :
    SameSideUp (fun i p => J (b i p)) A := by
  intro i t₁ c₁ e₁ t₂ c₂ e₂ hc₁ hc₂ he₁ he₂ ho hu
  exact h i t₁ c₁ e₁ t₂ c₂ e₂ hc₁ hc₂ he₁ he₂
    (fun x hx s hs => hJ ((ho x hx s hs).trans (hover x hx s hs).symm))
    (fun y hy s hs => hJ ((hu y hy s hs).trans (hunder y hy s hs).symm))

/-- Two ways of reading one strip as a lengthwise piece of a band of a family of bands use the
same band, the same speed and the same transverse sign. -/
theorem eq_of_strip_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamily 𝓘(ℝ, V) b)
    {i i' : Fin n} {t c e t' c' e' : ℝ} (he : |e| = 1) (he' : |e'| = 1)
    (h : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t + c * x, e * s) = b i' (t' + c' * x, e' * s)) :
    i = i' ∧ c = c' ∧ e = e' := by
  have hinj := hb.2.2.2.1
  have h3 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hi, hee, -⟩ := hinj i i' _ _ _ _ (by rw [mul_one, he]) (by rw [mul_one, he'])
    (h 0 h3 1 h1)
  rw [mul_one, mul_one] at hee
  refine ⟨hi, ?_, hee⟩
  obtain ⟨-, -, k₀, hk₀⟩ := hinj i i' _ _ _ _ (by simp) (by simp) (h 0 h3 0 h0)
  by_contra hcc
  have hd : c' - c ≠ 0 := sub_ne_zero.2 (Ne.symm hcc)
  have hdpos : 0 < |c' - c| := abs_pos.2 hd
  set x : ℝ := min 3 (1 / (2 * |c' - c|)) with hx
  have hx0 : 0 < x := lt_min (by norm_num) (by positivity)
  have hx3 : x ∈ Icc (-3 : ℝ) 3 := ⟨by linarith, min_le_left _ _⟩
  obtain ⟨-, -, k, hk⟩ := hinj i i' _ _ _ _ (by simp) (by simp) (h x hx3 0 h0)
  have hint : (c' - c) * x = ((k - k₀ : ℤ) : ℝ) := by
    push_cast
    linarith
  have hlt : |(c' - c) * x| < 1 := by
    rw [abs_mul, abs_of_pos hx0]
    have hxle : x ≤ 1 / (2 * |c' - c|) := min_le_right _ _
    calc |c' - c| * x ≤ |c' - c| * (1 / (2 * |c' - c|)) :=
          mul_le_mul_of_nonneg_left hxle hdpos.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  rw [hint, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hlt
  rw [hlt, Int.cast_zero] at hint
  exact (mul_ne_zero hd hx0.ne') hint

/-- The condition need only be checked on one way of reading the two bands of the crossing as
lengthwise pieces of bands of the family. -/
theorem sameSideUp_of_witness {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamily 𝓘(ℝ, V) b)
    {φ : E3 → V} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (h : i₁ = i₂ → c₁ * e₁ * (c₂ * e₂) < 0) : SameSideUp b φ := by
  intro i t₁' c₁' e₁' t₂' c₂' e₂' _ _ he₁' he₂' ho hu
  obtain ⟨hi₁, hc₁, hee₁⟩ := eq_of_strip_eq hb he₁' he₁
    fun x hx s hs => (ho x hx s hs).trans (hover x hx s hs).symm
  obtain ⟨hi₂, hc₂, hee₂⟩ := eq_of_strip_eq hb he₂' he₂
    fun y hy s hs => (hu y hy s hs).trans (hunder y hy s hs).symm
  rw [hc₁, hee₁, hc₂, hee₂]
  exact h (hi₁.symm.trans hi₂)

/-- The bands lie face up on both strands of a crossing as soon as they do for one way of reading
the two bands of the crossing as lengthwise pieces of bands of the family. -/
theorem faceUp_of_witness {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamily 𝓘(ℝ, V) b)
    {φ : E3 → V} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (h₁ : 0 < c₁ * e₁) (h₂ : c₂ * e₂ < 0) : FaceUp b φ := by
  refine ⟨fun i t c e _ he ho => ?_, fun i t c e _ he hu => ?_⟩
  · obtain ⟨-, hc, hee⟩ := eq_of_strip_eq hb he he₁
      fun x hx s hs => (ho x hx s hs).trans (hover x hx s hs).symm
    rw [hc, hee]
    exact h₁
  · obtain ⟨-, hc, hee⟩ := eq_of_strip_eq hb he he₂
      fun y hy s hs => (hu y hy s hs).trans (hunder y hy s hs).symm
    rw [hc, hee]
    exact h₂

end KauffmanSphere

end Skein
