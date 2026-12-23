/-
Closing up an arc below its box: the closed curves, and their smoothness in families.
-/
import Canon.Lemmas.Tangle.CollaredCurves
import Canon.Lemmas.Diagram.CornerChart

/-!
# Closed-up arcs

An arc that starts and ends on the bottom face of a box, on vertical segments, is closed up to a
closed curve of period `2`: during the times `[0, 1]` the curve runs along the arc, except that
the low points of the arc are moved down so that the arc starts and ends at the height `-1` with
unit vertical speed, and during `[1, 2]` it returns below the box, in the plane `y = 0`.  No
change of parameter is involved, so a smooth family of arcs gives a jointly smooth family of
closed curves.

## Main definitions

* `TangleB.cupLoop`: a smooth closed plane curve of period `2` which is `(smoothStep, smoothHump)`
  during `[0, 1]` and returns during `[1, 2]`.
* `TangleB.cupPath`, `TangleB.cupLift`, `TangleB.cupCurve`: the returning path, the lowering of the
  heights, and the closed-up arc.
* `TangleB.IsCupArc`: the hypotheses on a family of arcs.

## Main results

* `TangleB.IsCupArc.cupCurve_contDiff`: the closed-up arcs of a smooth family are jointly smooth.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

open Curve (smoothStep smoothHump)

/-- One period of the closing loop, before it is made periodic. -/
noncomputable def cupLoopAux (t : ℝ) : ℝ × ℝ :=
  (smoothStep t - smoothStep (t - 1), smoothHump t + (2 * t - 3) * smoothStep (t - 1))

/-- The one-period curve is smooth. -/
theorem cupLoopAux_contDiff : ContDiff ℝ ∞ cupLoopAux := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => smoothStep (t - 1) :=
    Curve.smoothStep_contDiff.comp (contDiff_id.sub contDiff_const)
  exact (Curve.smoothStep_contDiff.sub h1).prodMk
    (Curve.smoothHump_contDiff.add
      (((contDiff_const.mul contDiff_id).sub contDiff_const).mul h1))

/-- Up to the time `4 / 3` the one-period curve is `(smoothStep, smoothHump)`. -/
theorem cupLoopAux_of_le {t : ℝ} (h : t ≤ 4 / 3) : cupLoopAux t = (smoothStep t, smoothHump t) := by
  have h1 : smoothStep (t - 1) = 0 := Curve.smoothStep_of_le (by linarith)
  simp [cupLoopAux, h1]

/-- From the time `2 / 3` on the one-period curve is the returning path. -/
theorem cupLoopAux_of_ge {t : ℝ} (h : 2 / 3 ≤ t) :
    cupLoopAux t = (1 - smoothStep (t - 1), -smoothHump (t - 1)) := by
  have h1 : smoothStep t = 1 := Curve.smoothStep_of_ge h
  have h2 : smoothHump t = 1 - t := Curve.smoothHump_of_ge h
  simp only [cupLoopAux, h1, Curve.smoothHump, Prod.mk.injEq, true_and]
  ring

/-- The one-period curve repeats after the time `2` near the time `0`, so it can be made
periodic. -/
theorem exists_cupLoop : ∃ κ : ℝ → ℝ × ℝ, ContDiff ℝ ∞ κ ∧ Function.Periodic κ 2 ∧
    ∀ t ∈ Icc (-(1 / 3) : ℝ) (2 + 1 / 3), κ t = cupLoopAux t := by
  refine Function.exists_contDiff_periodic_eqOn cupLoopAux_contDiff (T := 2) (η := 1 / 3)
    (by norm_num) (by norm_num) fun t ht => ?_
  have h1 := abs_le.1 ht
  rw [cupLoopAux_of_le (t := t) (by linarith [h1.2]),
    cupLoopAux_of_ge (t := t + 2) (by linarith [h1.1])]
  have e1 : t + 2 - 1 = t + 1 := by ring
  rw [e1, Curve.smoothStep_of_le h1.2, Curve.smoothHump_of_le h1.2,
    Curve.smoothStep_of_ge (by linarith [h1.1]), Curve.smoothHump_of_ge (by linarith [h1.1])]
  simp

/-- The closing loop: a smooth closed plane curve of period `2`. -/
noncomputable def cupLoop : ℝ → ℝ × ℝ := exists_cupLoop.choose

/-- The closing loop is smooth. -/
theorem cupLoop_contDiff : ContDiff ℝ ∞ cupLoop := exists_cupLoop.choose_spec.1

/-- The closing loop has period `2`. -/
theorem cupLoop_periodic : Function.Periodic cupLoop 2 := exists_cupLoop.choose_spec.2.1

/-- On a neighbourhood of the period `[0, 2]` the closing loop is the one-period curve. -/
theorem cupLoop_eq_aux {t : ℝ} (h0 : -(1 / 3) ≤ t) (h1 : t ≤ 2 + 1 / 3) :
    cupLoop t = cupLoopAux t := exists_cupLoop.choose_spec.2.2 t ⟨h0, h1⟩

/-- During the times `[-1/3, 4/3]` the closing loop is `(smoothStep, smoothHump)`. -/
theorem cupLoop_of_le {t : ℝ} (h0 : -(1 / 3) ≤ t) (h1 : t ≤ 4 / 3) :
    cupLoop t = (smoothStep t, smoothHump t) := by
  rw [cupLoop_eq_aux h0 (by linarith), cupLoopAux_of_le h1]

/-- During the times `[2/3, 7/3]` the closing loop runs back: it is
`(1 - smoothStep (t - 1), -smoothHump (t - 1))`. -/
theorem cupLoop_of_ge {t : ℝ} (h0 : 2 / 3 ≤ t) (h1 : t ≤ 2 + 1 / 3) :
    cupLoop t = (1 - smoothStep (t - 1), -smoothHump (t - 1)) := by
  rw [cupLoop_eq_aux (by linarith) h1, cupLoopAux_of_ge h0]


/-- The representative in `[0, 2)` of a real number modulo `2`. -/
noncomputable def wrapTwo (t : ℝ) : ℝ := t - 2 * ⌊t / 2⌋

/-- The representative of a number between `2 k` and `2 k + 2`. -/
theorem wrapTwo_eq {t : ℝ} (k : ℤ) (h0 : 2 * (k : ℝ) ≤ t) (h1 : t < 2 * k + 2) :
    wrapTwo t = t - 2 * k := by
  have hfl : ⌊t / 2⌋ = k := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  rw [wrapTwo, hfl]

/-- A number in `[0, 2)` is its own representative. -/
theorem wrapTwo_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 2) : wrapTwo t = t := by
  have := wrapTwo_eq (t := t) 0 (by simpa using h0) (by simpa using h1)
  simpa using this

/-- The representative is not negative. -/
theorem wrapTwo_nonneg (t : ℝ) : 0 ≤ wrapTwo t := by
  have h := Int.floor_le (t / 2)
  unfold wrapTwo
  linarith

/-- The representative is less than `2`. -/
theorem wrapTwo_lt (t : ℝ) : wrapTwo t < 2 := by
  have h := Int.lt_floor_add_one (t / 2)
  unfold wrapTwo
  linarith

/-- Numbers that differ by `2` have the same representative. -/
theorem wrapTwo_add_two (t : ℝ) : wrapTwo (t + 2) = wrapTwo t := by
  have h : (t + 2) / 2 = t / 2 + 1 := by ring
  unfold wrapTwo
  rw [h, Int.floor_add_one]
  push_cast
  ring

/-- A number differs from its representative by an even integer. -/
theorem exists_int_wrapTwo (t : ℝ) : ∃ k : ℤ, wrapTwo t = t - 2 * k := ⟨⌊t / 2⌋, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth function of a parameter and a time that vanishes near the times `0` and `1`, on the
side of the interval `[0, 1]`, gives a smooth function of period `2` in the time: its values on
`[0, 1]` are repeated, and it is zero elsewhere. -/
theorem contDiff_wrap {G : ℝ × ℝ → E} (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ u₀ : ℝ, ∀ᶠ p in 𝓝 (u₀, (0 : ℝ)), 0 ≤ p.2 → G p = 0)
    (h1 : ∀ u₀ : ℝ, ∀ᶠ p in 𝓝 (u₀, (1 : ℝ)), p.2 ≤ 1 → G p = 0) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => if wrapTwo p.2 ≤ 1 then G (p.1, wrapTwo p.2) else 0 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u₀, t₀⟩
  obtain ⟨k, hk⟩ := exists_int_wrapTwo t₀
  have hr0 := wrapTwo_nonneg t₀
  have hr2 := wrapTwo_lt t₀
  -- the shift by `2 k` in the time
  have hshift : Continuous fun p : ℝ × ℝ => (p.1, p.2 - 2 * (k : ℝ)) :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hsm : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => G (p.1, p.2 - 2 * (k : ℝ))) (u₀, t₀) :=
    (hG.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).contDiffAt
  have hsnd : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 (u₀, t₀)) (𝓝 t₀) := continuous_snd.continuousAt
  rcases lt_trichotomy (wrapTwo t₀) 1 with hlt | heq | hgt
  · rcases eq_or_lt_of_le hr0 with hz | hpos
    · -- the time is an even integer
      have ht₀ : t₀ = 2 * k := by linarith
      have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, t₀), 0 ≤ p.2 - 2 * (k : ℝ) → G (p.1, p.2 - 2 * k) = 0 := by
        have hT : Tendsto (fun p : ℝ × ℝ => (p.1, p.2 - 2 * (k : ℝ))) (𝓝 (u₀, t₀))
            (𝓝 (u₀, (0 : ℝ))) := by
          have := hshift.tendsto (u₀, t₀)
          simpa [ht₀] using this
        exact hT.eventually (h0 u₀)
      have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, t₀), p.2 ∈ Ioo (t₀ - 1) (t₀ + 1) :=
        hsnd.eventually (Ioo_mem_nhds (by linarith) (by linarith))
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [hev, hnear] with p hp hpn
      rcases lt_or_ge p.2 t₀ with hc | hc
      · have hw : wrapTwo p.2 = p.2 - 2 * ((k - 1 : ℤ) : ℝ) :=
          wrapTwo_eq (k - 1) (by push_cast; linarith [hpn.1]) (by push_cast; linarith)
        have : ¬ wrapTwo p.2 ≤ 1 := by
          rw [hw]; push_cast; linarith [hpn.1]
        simp [this]
      · have hw : wrapTwo p.2 = p.2 - 2 * (k : ℝ) :=
          wrapTwo_eq k (by linarith) (by linarith [hpn.2])
        simp only [hw]
        split_ifs
        · exact hp (by linarith)
        · rfl
    · -- the time lies inside the interval of the curve
      have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, t₀),
          p.2 ∈ Ioo (t₀ - wrapTwo t₀) (t₀ + (1 - wrapTwo t₀)) :=
        hsnd.eventually (Ioo_mem_nhds (by linarith) (by linarith))
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [hnear] with p hpn
      have hw : wrapTwo p.2 = p.2 - 2 * (k : ℝ) :=
        wrapTwo_eq k (by linarith [hpn.1]) (by linarith [hpn.2])
      have hle : wrapTwo p.2 ≤ 1 := by rw [hw]; linarith [hpn.2]
      show (if wrapTwo p.2 ≤ 1 then G (p.1, wrapTwo p.2) else 0) = _
      rw [if_pos hle, hw]
  · -- the time is an odd integer
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, t₀), p.2 - 2 * (k : ℝ) ≤ 1 → G (p.1, p.2 - 2 * k) = 0 := by
      have hT : Tendsto (fun p : ℝ × ℝ => (p.1, p.2 - 2 * (k : ℝ))) (𝓝 (u₀, t₀))
          (𝓝 (u₀, (1 : ℝ))) := by
        have := hshift.tendsto (u₀, t₀)
        have e : t₀ - 2 * (k : ℝ) = 1 := by linarith
        simpa [e] using this
      exact hT.eventually (h1 u₀)
    have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, t₀), p.2 ∈ Ioo (t₀ - 1) (t₀ + 1) :=
      hsnd.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [hev, hnear] with p hp hpn
    have hw : wrapTwo p.2 = p.2 - 2 * (k : ℝ) :=
      wrapTwo_eq k (by linarith [hpn.1]) (by linarith [hpn.2])
    simp only [hw]
    split_ifs with hle
    · exact hp hle
    · rfl
  · -- the time lies strictly between the curve and its next copy
    have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, t₀),
        p.2 ∈ Ioo (t₀ - (wrapTwo t₀ - 1)) (t₀ + (2 - wrapTwo t₀)) :=
      hsnd.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with p hpn
    have hw : wrapTwo p.2 = p.2 - 2 * (k : ℝ) :=
      wrapTwo_eq k (by linarith [hpn.1]) (by linarith [hpn.2])
    have : ¬ wrapTwo p.2 ≤ 1 := by rw [hw]; linarith [hpn.1]
    simp [this]


/-! ### Closing up a collared arc -/

/-- The closing path from the end `(b, 0, -1)` of the lowered arc back to its start `(a, 0, -1)`:
a closed curve of period `2` in the plane `y = 0`, of which only the second half of each period
is used. -/
noncomputable def cupPath (a b : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (a + (b - a) * (cupLoop t).1, 0, -1 + (cupLoop t).2)

/-- The closing path is smooth. -/
theorem cupPath_contDiff (a b : ℝ) : ContDiff ℝ ∞ (cupPath a b) :=
  (contDiff_const.add (contDiff_const.mul cupLoop_contDiff.fst)).prodMk
    (contDiff_const.prodMk (contDiff_const.add cupLoop_contDiff.snd))

/-- The closing path has period `2`. -/
theorem cupPath_periodic (a b : ℝ) : Function.Periodic (cupPath a b) 2 := fun t => by
  simp only [cupPath, cupLoop_periodic t]

/-- The height to which a point of height `h` at time `t` of an arc is moved: heights above
`2 ζ / 3` are kept, heights below `ζ / 3` are replaced by the height `-1 + smoothHump t` of a
standard profile, and the heights in between are interpolated. -/
noncomputable def cupLift (ζ h t : ℝ) : ℝ :=
  -1 + smoothHump t + smoothStep (h / ζ) * (h + 1 - smoothHump t)

/-- The difference between the closed-up arc and the closing path during the time `[0, 1]`. -/
noncomputable def cupCurveAux (α : ℝ × ℝ → ℝ × ℝ × ℝ) (a b ζ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((α p).1 - a - (b - a) * (cupLoop p.2).1, (α p).2.1,
    smoothStep ((α p).2.2 / ζ) * ((α p).2.2 + 1 - (cupLoop p.2).2))

/-- The closed-up arc: during the time `[0, 1]` the arc `α (u, ·)` with its low points moved
down, during `[1, 2]` the closing path, and so on with period `2`. -/
noncomputable def cupCurve (α : ℝ × ℝ → ℝ × ℝ × ℝ) (a b ζ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cupPath a b p.2 + if wrapTwo p.2 ≤ 1 then cupCurveAux α a b ζ (p.1, wrapTwo p.2) else 0

/-- The difference between the closed-up arcs of a smooth family and the closing path is
smooth. -/
theorem cupCurveAux_contDiff {α : ℝ × ℝ → ℝ × ℝ × ℝ} (hα : ContDiff ℝ ∞ α) (a b ζ : ℝ) :
    ContDiff ℝ ∞ (cupCurveAux α a b ζ) := by
  have hκ : ContDiff ℝ ∞ fun p : ℝ × ℝ => cupLoop p.2 := cupLoop_contDiff.comp contDiff_snd
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => (α p).2.2 := hα.snd.snd
  have hμ : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothStep ((α p).2.2 / ζ) :=
    Curve.smoothStep_contDiff.comp (hz.div_const ζ)
  exact ((hα.fst.sub contDiff_const).sub (contDiff_const.mul hκ.fst)).prodMk
    (hα.snd.fst.prodMk (hμ.mul ((hz.add contDiff_const).sub hκ.snd)))

/-- The closed-up arc has period `2`. -/
theorem cupCurve_periodic (α : ℝ × ℝ → ℝ × ℝ × ℝ) (a b ζ u t : ℝ) :
    cupCurve α a b ζ (u, t + 2) = cupCurve α a b ζ (u, t) := by
  simp only [cupCurve, cupPath_periodic a b t, wrapTwo_add_two]

/-- During the time `[0, 1]` the closed-up arc is the arc with lowered heights. -/
theorem cupCurve_of_mem_Icc (α : ℝ × ℝ → ℝ × ℝ × ℝ) (a b ζ u : ℝ) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) :
    cupCurve α a b ζ (u, t) = ((α (u, t)).1, (α (u, t)).2.1, cupLift ζ (α (u, t)).2.2 t) := by
  have hw : wrapTwo t = t := wrapTwo_of_mem h0 (by linarith)
  have hκ : cupLoop t = (smoothStep t, smoothHump t) := cupLoop_of_le (by linarith) (by linarith)
  simp only [cupCurve, hw, if_pos h1, cupCurveAux, cupPath, hκ, cupLift, Prod.mk_add_mk,
    Prod.mk.injEq]
  exact ⟨by ring, zero_add _, trivial⟩

/-- During the time `(1, 2)` the closed-up arc is the closing path. -/
theorem cupCurve_of_mem_Ioc (α : ℝ × ℝ → ℝ × ℝ × ℝ) (a b ζ u : ℝ) {t : ℝ} (h1 : 1 < t)
    (h2 : t < 2) : cupCurve α a b ζ (u, t) = cupPath a b t := by
  have hw : wrapTwo t = t := wrapTwo_of_mem (by linarith) h2
  simp only [cupCurve, hw, if_neg (not_le.2 h1), add_zero]


/-- The family `α (u, t)`, `0 ≤ t ≤ 1`, consists of embedded arcs from `(a, 0, 0)` to `(b, 0, 0)`
that lie above the height `0`, stay above the height `ζ` for the times between `η` and `1 - η`,
and whose points below the height `ζ` lie on the vertical lines through the end points, in the
plane `y = 0`, with increasing height at the start of the arc and decreasing height at its
end. -/
structure IsCupArc (α : ℝ × ℝ → ℝ × ℝ × ℝ) (a b η ζ : ℝ) : Prop where
  /-- The family is jointly smooth. -/
  contDiff : ContDiff ℝ ∞ α
  /-- The collars have positive length. -/
  eta_pos : 0 < η
  /-- The two collars do not meet. -/
  eta_lt : η < 1 / 2
  /-- The height of the collars is positive. -/
  zeta_pos : 0 < ζ
  /-- The two end points are distinct. -/
  ne : a ≠ b
  /-- The low points at the start of an arc lie on the line through its first end point, and the
  height increases there. -/
  left : ∀ u, ∀ t ∈ Icc (0 : ℝ) η, (α (u, t)).2.2 ≤ ζ →
    (α (u, t)).1 = a ∧ (α (u, t)).2.1 = 0 ∧ 0 < (deriv (fun s => α (u, s)) t).2.2
  /-- The low points at the end of an arc lie on the line through its last end point, and the
  height decreases there. -/
  right : ∀ u, ∀ t ∈ Icc (1 - η) (1 : ℝ), (α (u, t)).2.2 ≤ ζ →
    (α (u, t)).1 = b ∧ (α (u, t)).2.1 = 0 ∧ (deriv (fun s => α (u, s)) t).2.2 < 0
  /-- The arcs start at the height `0`. -/
  zero : ∀ u, (α (u, 0)).2.2 = 0
  /-- The arcs end at the height `0`. -/
  one : ∀ u, (α (u, 1)).2.2 = 0
  /-- The other points of the arcs have positive height. -/
  pos : ∀ u, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (α (u, t)).2.2
  /-- Between the collars the arcs stay above the height `ζ`. -/
  mid : ∀ u, ∀ t ∈ Icc η (1 - η), ζ ≤ (α (u, t)).2.2
  /-- The velocity of the arcs vanishes nowhere. -/
  deriv_ne : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun s => α (u, s)) t ≠ 0
  /-- The arcs have no double points. -/
  injOn : ∀ u, InjOn (fun t => α (u, t)) (Icc (0 : ℝ) 1)

namespace IsCupArc

variable {α : ℝ × ℝ → ℝ × ℝ × ℝ} {a b η ζ : ℝ}

/-- Near a point of height `0` the heights of the arcs of the family are small. -/
theorem eventually_height_lt (h : IsCupArc α a b η ζ) (u₀ : ℝ) {t₀ : ℝ}
    (ht₀ : (α (u₀, t₀)).2.2 = 0) : ∀ᶠ p in 𝓝 (u₀, t₀), (α p).2.2 / ζ ≤ 1 / 3 := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => (α p).2.2) (u₀, t₀) :=
    h.contDiff.continuous.continuousAt.snd.snd
  have hζ := h.zeta_pos
  have hlt : (α (u₀, t₀)).2.2 < ζ / 3 := by rw [ht₀]; positivity
  filter_upwards [hc.eventually (gt_mem_nhds hlt)] with p hp
  rw [div_le_iff₀ hζ]
  linarith

/-- Near the start of the arcs, on the side of the arcs, the closed-up arc is the closing
path. -/
theorem eventually_cupCurveAux_zero (h : IsCupArc α a b η ζ) (u₀ : ℝ) :
    ∀ᶠ p in 𝓝 (u₀, (0 : ℝ)), 0 ≤ p.2 → cupCurveAux α a b ζ p = 0 := by
  have hη := h.eta_pos
  have hζ := h.zeta_pos
  have hsnd : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 (u₀, (0 : ℝ))) (𝓝 0) :=
    continuous_snd.continuousAt
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, (0 : ℝ)), p.2 ∈ Ioo (-(1 / 3) : ℝ) (min η (1 / 3)) :=
    hsnd.eventually (Ioo_mem_nhds (by norm_num) (lt_min hη (by norm_num)))
  filter_upwards [hnear, h.eventually_height_lt u₀ (h.zero u₀)] with p hp hz hp0
  have hpη : p.2 ≤ η := (hp.2.trans_le (min_le_left _ _)).le
  have hp3 : p.2 ≤ 1 / 3 := (hp.2.trans_le (min_le_right _ _)).le
  have hzζ : (α p).2.2 ≤ ζ := by
    rw [div_le_iff₀ hζ] at hz
    linarith
  have hl := h.left p.1 p.2 ⟨hp0, hpη⟩ hzζ
  have hκ : cupLoop p.2 = (smoothStep p.2, smoothHump p.2) :=
    cupLoop_of_le hp.1.le (by linarith)
  simp only [cupCurveAux, hκ, Curve.smoothStep_of_le hp3, Curve.smoothStep_of_le hz, hl.1,
    hl.2.1]
  simp

/-- Near the end of the arcs, on the side of the arcs, the closed-up arc is the closing path. -/
theorem eventually_cupCurveAux_one (h : IsCupArc α a b η ζ) (u₀ : ℝ) :
    ∀ᶠ p in 𝓝 (u₀, (1 : ℝ)), p.2 ≤ 1 → cupCurveAux α a b ζ p = 0 := by
  have hη := h.eta_pos
  have hζ := h.zeta_pos
  have hsnd : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 (u₀, (1 : ℝ))) (𝓝 1) :=
    continuous_snd.continuousAt
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, (1 : ℝ)), p.2 ∈ Ioo (max (1 - η) (2 / 3)) (4 / 3 : ℝ) :=
    hsnd.eventually (Ioo_mem_nhds (max_lt (by linarith) (by norm_num)) (by norm_num))
  filter_upwards [hnear, h.eventually_height_lt u₀ (h.one u₀)] with p hp hz hp1
  have hpη : 1 - η ≤ p.2 := ((le_max_left _ _).trans_lt hp.1).le
  have hp3 : 2 / 3 ≤ p.2 := ((le_max_right _ _).trans_lt hp.1).le
  have hzζ : (α p).2.2 ≤ ζ := by
    rw [div_le_iff₀ hζ] at hz
    linarith
  have hr := h.right p.1 p.2 ⟨hpη, hp1⟩ hzζ
  have hκ : cupLoop p.2 = (smoothStep p.2, smoothHump p.2) :=
    cupLoop_of_le (by linarith) hp.2.le
  simp only [cupCurveAux, hκ, Curve.smoothStep_of_ge hp3, Curve.smoothStep_of_le hz, hr.1,
    hr.2.1]
  simp

/-- The closed-up arcs of a family of arcs are jointly smooth in the parameter of the family and
the time. -/
theorem cupCurve_contDiff (h : IsCupArc α a b η ζ) : ContDiff ℝ ∞ (cupCurve α a b ζ) :=
  ((cupPath_contDiff a b).comp contDiff_snd).add
    (contDiff_wrap (cupCurveAux_contDiff h.contDiff a b ζ) h.eventually_cupCurveAux_zero
      h.eventually_cupCurveAux_one)

end IsCupArc

end TangleB
