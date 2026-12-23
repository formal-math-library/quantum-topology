/-
A crossing of a family of bands of Euclidean 3-space and the family of curves changing it.
-/
import Canon.Lemmas.Skein.Kauffman.CrossingChangeBands
import Canon.Lemmas.Skein.BallSign
import Canon.Lemmas.Skein.EdgeLinking

/-!
# Pushing the strands of a crossing through each other

Let a family of bands `b` of `ℝ³` run through an oriented coordinate ball `φ` as the standard
crossing: a window of the band `i₁` is the upper band of the crossing and a window of the band
`i₂` the lower one (`Skein.CrossingJump.IsCrossing`).  The crossing is changed by scaling the
heights of the two strands by a factor `1 - 2v`, for `v` from `0` to `1`: at `v = 1/2` both
strands lie in the plane of the crossing, and at `v = 1` they have exchanged their heights.

This file describes the curves `s ↦ b i (s, τ)` along this change
(`Skein.CrossingJump.push`): they are smooth in `(v, s)`, of period `1`, are given in the two
windows by the pushed strands in the chart, and elsewhere they are the curves of `b` and lie
outside the ball.

## Main definitions and results

* `Skein.CrossingJump.contDiff_window`: a function of the window coordinate which vanishes for
  window coordinates of absolute value at least `1` is smooth in the parameter of the band.
* `Skein.CrossingJump.IsCrossing`: the hypotheses on the family of bands.
* `Skein.CrossingJump.push`: the curves of the bands along the change of the crossing.
* `Skein.CrossingJump.IsCrossing.push_over`, `push_under`, `push_outside`: their values.
-/

open Set

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace CrossingJump

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

open StripSurgery (coord)

open KauffmanSphere (E3)

/-! ### Functions of the window coordinate -/

/-- A function of a family parameter `v` and of the window coordinate which vanishes where the
window coordinate is at least `1` in absolute value is smooth in `v` and the parameter of the
band, for a short window. -/
theorem contDiff_window {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : ℝ → ℝ → F}
    (hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.1 p.2) (h0 : ∀ v x, 1 ≤ |x| → D v x = 0)
    {t₀ c : ℝ} (hc0 : c ≠ 0) (hc : |c| < 1 / 6) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.1 (coord t₀ c p.2) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hs : |coord t₀ c p.2| ≤ 3
  · have h1 : (fun q : ℝ × ℝ => D q.1 (coord t₀ c q.2)) =ᶠ[𝓝 p]
        fun q => D q.1 ((q.2 - t₀ - round (p.2 - t₀)) / c) := by
      filter_upwards [(continuous_snd.tendsto p).eventually
        (KauffmanSphere.eventually_coord_eq hc0 hc hs)] with q hq
      rw [hq]
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => D q.1 ((q.2 - t₀ - round (p.2 - t₀)) / c) :=
      hD.comp (contDiff_fst.prodMk
        (((contDiff_snd.sub contDiff_const).sub contDiff_const).div_const c))
    exact h2.contDiffAt.congr_of_eventuallyEq h1
  · have h1 : (fun q : ℝ × ℝ => D q.1 (coord t₀ c q.2)) =ᶠ[𝓝 p] fun _ => (0 : F) := by
      have hev : ∀ᶠ s' in 𝓝 p.2, 1 < |coord t₀ c s'| :=
        (StripSurgery.continuous_abs_coord t₀).continuousAt.eventually
          (lt_mem_nhds (by linarith [not_le.1 hs]))
      filter_upwards [(continuous_snd.tendsto p).eventually hev] with q hq
      exact h0 _ _ hq.le
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- A window of a band which is embedded on the window is short: `6 |c| < 1`. -/
theorem abs_lt_of_window_injOn {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) {i : Fin n} {t₀ c : ℝ} (hc0 : c ≠ 0)
    {g : ℝ → E3} (hg : InjOn g (Icc (-3 : ℝ) 3))
    (h : ∀ t ∈ Icc (-3 : ℝ) 3, b i (t₀ + c * t, 0) = g t) : |c| < 1 / 6 := by
  by_contra hlt
  have hlt : 1 / 6 ≤ |c| := not_lt.1 hlt
  have hcpos : 0 < |c| := abs_pos.2 hc0
  have ht : |1 / (2 * c)| ≤ 3 := by
    rw [abs_div, abs_one, abs_mul, abs_two, div_le_iff₀ (by positivity)]
    linarith
  have hm : (1 / (2 * c) : ℝ) ∈ Icc (-3 : ℝ) 3 := abs_le.1 ht
  have hm' : (-(1 / (2 * c)) : ℝ) ∈ Icc (-3 : ℝ) 3 := by
    constructor <;> linarith [hm.1, hm.2]
  have e1 := h _ hm
  have e2 := h _ hm'
  have e3 : t₀ + c * (1 / (2 * c)) = t₀ + c * -(1 / (2 * c)) + 1 := by
    field_simp
    ring
  rw [e3, hper, e2] at e1
  have e4 : (1 / (2 * c) : ℝ) = -(1 / (2 * c)) := (hg hm' hm e1).symm
  have h6 : (1 / (2 * c) : ℝ) ≠ 0 := by positivity
  exact h6 (by linarith)

/-! ### The pushed strands in coordinates -/

/-- The point of the strand along the first axis at the place `x`, across the band at `σ`, with
its height scaled by `lam`, in coordinates: `(x, σ / 4, lam * hill x)`. -/
def ovPt (σ lam x : ℝ) : ℝ × ℝ × ℝ :=
  (x, σ / 4, lam * hill x)

/-- The point of the strand along the second axis at the place `x`, across the band at `σ`,
with its depth scaled by `lam`, in coordinates: `(σ / 4, x, -(lam * hill x))`. -/
def unPt (σ lam x : ℝ) : ℝ × ℝ × ℝ :=
  (σ / 4, x, -(lam * hill x))

/-- The coordinates of a point of the upper band of the standard crossing. -/
theorem coords3_overStrip (x σ : ℝ) : coords3 (overStrip (x, σ)) = ovPt σ 1 x := by
  rw [coords3_apply, overStrip_apply_zero, overStrip_apply_one, overStrip_apply_two, ovPt,
    one_mul]

/-- The coordinates of a point of the lower band of the standard crossing. -/
theorem coords3_underStrip (x σ : ℝ) : coords3 (underStrip (x, σ)) = unPt σ 1 x := by
  rw [coords3_apply, underStrip_apply_zero, underStrip_apply_one, underStrip_apply_two, unPt,
    one_mul]

/-- The pushed strand along the first axis stays in the coordinate cube. -/
theorem ovPt_mem_cube {σ lam x : ℝ} (hσ : |σ| ≤ 1) (hl : |lam| ≤ 1) (hx : |x| ≤ 3) :
    ovPt σ lam x ∈ cube := by
  have h1 : |lam * hill x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (hill_nonneg x)]
    nlinarith [hill_nonneg x, hill_le_one x, abs_nonneg lam]
  refine ⟨hx, ?_, ?_⟩
  · show |σ / 4| ≤ 3
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  · show |lam * hill x| ≤ 3
    linarith

/-- The pushed strand along the second axis stays in the coordinate cube. -/
theorem unPt_mem_cube {σ lam x : ℝ} (hσ : |σ| ≤ 1) (hl : |lam| ≤ 1) (hx : |x| ≤ 3) :
    unPt σ lam x ∈ cube := by
  have h1 : |lam * hill x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (hill_nonneg x)]
    nlinarith [hill_nonneg x, hill_le_one x, abs_nonneg lam]
  refine ⟨?_, hx, ?_⟩
  · show |σ / 4| ≤ 3
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  · show |-(lam * hill x)| ≤ 3
    rw [abs_neg]
    linarith

/-- The displacement, in the chart `φ`, of the point of the strand along the first axis when its
height is scaled by `1 - 2v`. -/
def ovShift (φ : E3 → E3) (σ v x : ℝ) : ℝ × ℝ × ℝ :=
  cubeMap φ (ovPt σ (1 - 2 * v) x) - cubeMap φ (ovPt σ 1 x)

/-- The displacement, in the chart `φ`, of the point of the strand along the second axis when
its depth is scaled by `1 - 2v`. -/
def unShift (φ : E3 → E3) (σ v x : ℝ) : ℝ × ℝ × ℝ :=
  cubeMap φ (unPt σ (1 - 2 * v) x) - cubeMap φ (unPt σ 1 x)

/-- Where `1 ≤ |x|` the point of the strand along the first axis is not displaced, at any stage `v`.
-/
theorem ovShift_eq_zero (φ : E3 → E3) (σ v : ℝ) {x : ℝ} (hx : 1 ≤ |x|) :
    ovShift φ σ v x = 0 := by
  simp [ovShift, ovPt, hill_of_one_le hx]

/-- Where `1 ≤ |x|` the point of the strand along the second axis is not displaced, at any stage
`v`. -/
theorem unShift_eq_zero (φ : E3 → E3) (σ v : ℝ) {x : ℝ} (hx : 1 ≤ |x|) :
    unShift φ σ v x = 0 := by
  simp [unShift, unPt, hill_of_one_le hx]

/-- At the stage `0` the strand along the first axis is not displaced. -/
theorem ovShift_zero (φ : E3 → E3) (σ x : ℝ) : ovShift φ σ 0 x = 0 := by
  simp [ovShift]

/-- At the stage `0` the strand along the second axis is not displaced. -/
theorem unShift_zero (φ : E3 → E3) (σ x : ℝ) : unShift φ σ 0 x = 0 := by
  simp [unShift]

/-- For a smooth chart `φ` the displacement of the strand along the first axis is smooth in the
stage and the place. -/
theorem contDiff_ovShift {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (σ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => ovShift φ σ p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ovPt σ (1 - 2 * p.1) p.2 :=
    contDiff_snd.prodMk (contDiff_const.prodMk
      ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul
        (contDiff_hill.comp contDiff_snd)))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ovPt σ 1 p.2 :=
    contDiff_snd.prodMk (contDiff_const.prodMk
      (contDiff_const.mul (contDiff_hill.comp contDiff_snd)))
  exact ((contDiff_cubeMap hφ).comp h1).sub ((contDiff_cubeMap hφ).comp h2)

/-- For a smooth chart `φ` the displacement of the strand along the second axis is smooth in the
stage and the place. -/
theorem contDiff_unShift {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) (σ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => unShift φ σ p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => unPt σ (1 - 2 * p.1) p.2 :=
    contDiff_const.prodMk (contDiff_snd.prodMk
      ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul
        (contDiff_hill.comp contDiff_snd)).neg)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => unPt σ 1 p.2 :=
    contDiff_const.prodMk (contDiff_snd.prodMk
      (contDiff_const.mul (contDiff_hill.comp contDiff_snd)).neg)
  exact ((contDiff_cubeMap hφ).comp h1).sub ((contDiff_cubeMap hφ).comp h2)

/-! ### A crossing of a family of bands -/

/-- The family of bands `b` of `ℝ³` runs through the oriented coordinate ball `φ` as the standard
crossing: the family meets the image of the standard ball in the image of the standard crossing,
a window of the band `i₁` about the parameter `t₁` is the upper band of the crossing, run with
the speed `c₁`, and a window of the band `i₂` about the parameter `t₂` is the lower band, run
with the speed `c₂`.  The signs `e₁`, `e₂` say which edge of the band is which edge of the band
of the crossing. -/
structure IsCrossing (φ : E3 → E3) {n : ℕ} (b : Fin n → ℝ × ℝ → E3) (i₁ i₂ : Fin n)
    (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ) : Prop where
  /-- The chart is an oriented coordinate ball. -/
  ball : IsOrientedBall (Manifold.Orientation.euclidean 3) φ
  /-- The bands form a family of bands. -/
  bands : IsBandFamily 𝓘(ℝ, E3) b
  /-- The speed in the first window is not zero. -/
  c₁_ne : c₁ ≠ 0
  /-- The speed in the second window is not zero. -/
  c₂_ne : c₂ ≠ 0
  /-- The transverse sign of the first window. -/
  abs_e₁ : |e₁| = 1
  /-- The transverse sign of the second window. -/
  abs_e₂ : |e₂| = 1
  /-- The first window is the upper band of the crossing. -/
  upper : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b i₁ (t₁ + c₁ * t, e₁ * s) = φ (overStrip (t, s))
  /-- The second window is the lower band of the crossing. -/
  lower : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b i₂ (t₂ + c₂ * t, e₂ * s) = φ (underStrip (t, s))
  /-- Inside the ball the family is the standard crossing. -/
  inter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)

/-- The curve `s ↦ b i (s, τ)` of the `i`-th band at the stage `v` of the change of the
crossing, in coordinates: in the window of the upper band the height over the plane of the
crossing is scaled by `1 - 2v`, and so is the depth in the window of the lower band. -/
def push (φ : E3 → E3) {n : ℕ} (b : Fin n → ℝ × ℝ → E3) (i₁ i₂ : Fin n)
    (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ) (i : Fin n) (τ v s : ℝ) : ℝ × ℝ × ℝ :=
  coords3 (b i (s, τ)) + (if i = i₁ then ovShift φ (e₁ * τ) v (coord t₁ c₁ s) else 0) +
    if i = i₂ then unShift φ (e₂ * τ) v (coord t₂ c₂ s) else 0

variable {φ : E3 → E3} {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-- At the stage `0` the curves are the curves of the family. -/
theorem push_zero (i : Fin n) (τ s : ℝ) :
    push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i τ 0 s = coords3 (b i (s, τ)) := by
  simp [push, ovShift_zero, unShift_zero]

/-- Outside the two windows the curves are the curves of the family at every stage. -/
theorem push_outside (v τ : ℝ) {i : Fin n} {s : ℝ} (h₁ : i = i₁ → 3 < |coord t₁ c₁ s|)
    (h₂ : i = i₂ → 3 < |coord t₂ c₂ s|) :
    push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i τ v s = coords3 (b i (s, τ)) := by
  have e1 : (if i = i₁ then ovShift φ (e₁ * τ) v (coord t₁ c₁ s) else 0) = 0 := by
    split_ifs with hi
    · exact ovShift_eq_zero φ _ v (by linarith [h₁ hi])
    · rfl
  have e2 : (if i = i₂ then unShift φ (e₂ * τ) v (coord t₂ c₂ s) else 0) = 0 := by
    split_ifs with hi
    · exact unShift_eq_zero φ _ v (by linarith [h₂ hi])
    · rfl
  rw [push, e1, e2, add_zero, add_zero]

namespace IsCrossing

/-- The window of the upper band is short. -/
theorem abs_c₁_lt (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) : |c₁| < 1 / 6 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  refine abs_lt_of_window_injOn h.bands.2.1 (i := i₁) (t₀ := t₁) h.c₁_ne
    (g := fun t => φ (overStrip (t, 0))) ?_ ?_
  · intro t ht t' ht' heq
    have h1 := h.ball.2.2 (overStrip_mem_standardBall (p := (t, 0)) ⟨ht, h0⟩)
      (overStrip_mem_standardBall (p := (t', 0)) ⟨ht', h0⟩) heq
    have h2 := congrArg (fun v : E3 => v 0) h1
    simpa only [overStrip_apply_zero] using h2
  · intro t ht
    have h1 := h.upper t ht 0 h0
    rwa [mul_zero] at h1

/-- The window of the lower band is short. -/
theorem abs_c₂_lt (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) : |c₂| < 1 / 6 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  refine abs_lt_of_window_injOn h.bands.2.1 (i := i₂) (t₀ := t₂) h.c₂_ne
    (g := fun t => φ (underStrip (t, 0))) ?_ ?_
  · intro t ht t' ht' heq
    have h1 := h.ball.2.2 (underStrip_mem_standardBall (p := (t, 0)) ⟨ht, h0⟩)
      (underStrip_mem_standardBall (p := (t', 0)) ⟨ht', h0⟩) heq
    have h2 := congrArg (fun v : E3 => v 1) h1
    simpa only [underStrip_apply_one] using h2
  · intro t ht
    have h1 := h.lower t ht 0 h0
    rwa [mul_zero] at h1

/-- The band `i₁` in its window, in coordinates. -/
theorem apply_over (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {s τ : ℝ}
    (hs : |coord t₁ c₁ s| ≤ 3) (hτ : |τ| ≤ 1) :
    coords3 (b i₁ (s, τ)) = cubeMap φ (ovPt (e₁ * τ) 1 (coord t₁ c₁ s)) := by
  rw [KauffmanSphere.apply_eq_of_window h.bands.2.1 h.c₁_ne h.abs_e₁
    (g := fun p => φ (overStrip p)) h.upper hs hτ, ← coords3_overStrip, cubeMap_coords3]

/-- The band `i₂` in its window, in coordinates. -/
theorem apply_under (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {s τ : ℝ}
    (hs : |coord t₂ c₂ s| ≤ 3) (hτ : |τ| ≤ 1) :
    coords3 (b i₂ (s, τ)) = cubeMap φ (unPt (e₂ * τ) 1 (coord t₂ c₂ s)) := by
  rw [KauffmanSphere.apply_eq_of_window h.bands.2.1 h.c₂_ne h.abs_e₂
    (g := fun p => φ (underStrip p)) h.lower hs hτ, ← coords3_underStrip, cubeMap_coords3]

/-- A point of the family inside the ball lies in one of the two windows. -/
theorem window_of_mem (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {i : Fin n} {s τ : ℝ}
    (hτ : |τ| ≤ 1) (hmem : b i (s, τ) ∈ φ '' standardBall) :
    (i = i₁ ∧ |coord t₁ c₁ s| ≤ 3) ∨ (i = i₂ ∧ |coord t₂ c₂ s| ≤ 3) := by
  have h1 : b i (s, τ) ∈ bandSet b ∩ φ '' standardBall := ⟨⟨i, s, τ, hτ, rfl⟩, hmem⟩
  rw [h.inter, crossingTangle_inter_standardBall, image_union] at h1
  have hsm : ∀ {c : ℝ}, |c| < 1 / 6 → ∀ {t : ℝ}, t ∈ Icc (-3 : ℝ) 3 → |c * t| < 1 / 2 := by
    intro c hc t ht
    rw [abs_mul]
    have h3 : |t| ≤ 3 := abs_le.2 ht
    nlinarith [abs_nonneg c, abs_nonneg t]
  rcases h1 with ⟨q, ⟨⟨t, σ⟩, ⟨ht, hσ⟩, rfl⟩, hq⟩ | ⟨q, ⟨⟨t, σ⟩, ⟨ht, hσ⟩, rfl⟩, hq⟩
  · left
    have e1 := h.upper t ht σ hσ
    obtain ⟨hi, -, k, hk⟩ := h.bands.2.2.2.1 i i₁ s τ (t₁ + c₁ * t) (e₁ * σ) hτ
      (by rw [abs_mul, h.abs_e₁, one_mul]; exact abs_le.2 hσ) (hq.symm.trans e1.symm)
    refine ⟨hi, ?_⟩
    have hs : s = t₁ + c₁ * t + ((-k : ℤ) : ℝ) := by push_cast; linarith
    rw [hs, StripSurgery.coord_apply h.c₁_ne t₁ (hsm h.abs_c₁_lt ht)]
    exact abs_le.2 ht
  · right
    have e1 := h.lower t ht σ hσ
    obtain ⟨hi, -, k, hk⟩ := h.bands.2.2.2.1 i i₂ s τ (t₂ + c₂ * t) (e₂ * σ) hτ
      (by rw [abs_mul, h.abs_e₂, one_mul]; exact abs_le.2 hσ) (hq.symm.trans e1.symm)
    refine ⟨hi, ?_⟩
    have hs : s = t₂ + c₂ * t + ((-k : ℤ) : ℝ) := by push_cast; linarith
    rw [hs, StripSurgery.coord_apply h.c₂_ne t₂ (hsm h.abs_c₂_lt ht)]
    exact abs_le.2 ht

/-- A point of the family outside the two windows lies outside the ball. -/
theorem notMem_of_outside (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {i : Fin n} {s τ : ℝ}
    (hτ : |τ| ≤ 1) (h₁ : i = i₁ → 3 < |coord t₁ c₁ s|) (h₂ : i = i₂ → 3 < |coord t₂ c₂ s|) :
    b i (s, τ) ∉ φ '' standardBall := by
  intro hmem
  rcases h.window_of_mem hτ hmem with ⟨hi, hs⟩ | ⟨hi, hs⟩
  · linarith [h₁ hi]
  · linarith [h₂ hi]

/-- The two windows of one band do not overlap. -/
theorem windows_disjoint (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (hi : i₁ = i₂) {s : ℝ}
    (hs₁ : |coord t₁ c₁ s| ≤ 3) (hs₂ : |coord t₂ c₂ s| ≤ 3) : False := by
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have h0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have e1 := KauffmanSphere.apply_eq_of_window h.bands.2.1 h.c₁_ne h.abs_e₁
    (g := fun p => φ (overStrip p)) h.upper hs₁ h0
  have e2 := KauffmanSphere.apply_eq_of_window h.bands.2.1 h.c₂_ne h.abs_e₂
    (g := fun p => φ (underStrip p)) h.lower hs₂ h0
  rw [hi] at e1
  rw [mul_zero] at e1 e2
  have h3 := h.ball.2.2
    (overStrip_mem_standardBall (p := (coord t₁ c₁ s, 0)) ⟨abs_le.1 hs₁, h0'⟩)
    (underStrip_mem_standardBall (p := (coord t₂ c₂ s, 0)) ⟨abs_le.1 hs₂, h0'⟩)
    (e1.symm.trans e2)
  exact overStrip_ne_underStrip (p := (coord t₁ c₁ s, 0)) h0' h3

/-- In the window of the upper band the curve is the pushed upper strand in the chart. -/
theorem push_over (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (v : ℝ) {s τ : ℝ}
    (hs : |coord t₁ c₁ s| ≤ 3) (hτ : |τ| ≤ 1) :
    push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ τ v s =
      cubeMap φ (ovPt (e₁ * τ) (1 - 2 * v) (coord t₁ c₁ s)) := by
  have h2 : (if i₁ = i₂ then unShift φ (e₂ * τ) v (coord t₂ c₂ s) else 0) = 0 := by
    split_ifs with hi
    · refine unShift_eq_zero φ _ v ?_
      by_contra hlt
      exact h.windows_disjoint hi hs (by linarith [not_le.1 hlt])
    · rfl
  rw [push, if_pos rfl, h2, add_zero, h.apply_over hs hτ, ovShift]
  abel

/-- In the window of the lower band the curve is the pushed lower strand in the chart. -/
theorem push_under (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (v : ℝ) {s τ : ℝ}
    (hs : |coord t₂ c₂ s| ≤ 3) (hτ : |τ| ≤ 1) :
    push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ τ v s =
      cubeMap φ (unPt (e₂ * τ) (1 - 2 * v) (coord t₂ c₂ s)) := by
  have h2 : (if i₂ = i₁ then ovShift φ (e₁ * τ) v (coord t₁ c₁ s) else 0) = 0 := by
    split_ifs with hi
    · refine ovShift_eq_zero φ _ v ?_
      by_contra hlt
      exact h.windows_disjoint hi.symm (by linarith [not_le.1 hlt]) hs
    · rfl
  rw [push, if_pos rfl, h2, add_zero, h.apply_under hs hτ, unShift]
  abel

/-- The curves have period `1`. -/
theorem push_add_one (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (i : Fin n) (τ v s : ℝ) :
    push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i τ v (s + 1) =
      push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i τ v s := by
  rw [push, push, StripSurgery.coord_add_one, StripSurgery.coord_add_one, h.bands.2.1]

/-- The curves are smooth in the stage and the parameter. -/
theorem contDiff_push (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (i : Fin n) (τ : ℝ) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i τ p.1 p.2 := by
  have hφ := h.ball.contDiff
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => coords3 (b i (p.2, τ)) :=
    coords3.contDiff.comp ((h.bands.contDiff i).comp (contDiff_snd.prodMk contDiff_const))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ovShift φ (e₁ * τ) p.1 (coord t₁ c₁ p.2) :=
    contDiff_window (contDiff_ovShift hφ _) (fun v x hx => ovShift_eq_zero φ _ v hx) h.c₁_ne
      h.abs_c₁_lt
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => unShift φ (e₂ * τ) p.1 (coord t₂ c₂ p.2) :=
    contDiff_window (contDiff_unShift hφ _) (fun v x hx => unShift_eq_zero φ _ v hx) h.c₂_ne
      h.abs_c₂_lt
  have h2' : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      if i = i₁ then ovShift φ (e₁ * τ) p.1 (coord t₁ c₁ p.2) else 0 := by
    split_ifs
    · exact h2
    · exact contDiff_const
  have h3' : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      if i = i₂ then unShift φ (e₂ * τ) p.1 (coord t₂ c₂ p.2) else 0 := by
    split_ifs
    · exact h3
    · exact contDiff_const
  exact ((h1.add h2').add h3').of_le ENat.LEInfty.out

end IsCrossing

end CrossingJump

end Skein
