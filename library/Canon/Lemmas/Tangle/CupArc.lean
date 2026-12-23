/-
Closing up an arc below its box: the closed curve is an embedded circle.
-/
import Canon.Lemmas.Tangle.CupCurves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The closed-up arc is an embedded circle

For a family of arcs as in `TangleB.IsCupArc`, every closed-up arc `TangleB.cupCurve` is a closed
curve of period `2` with nowhere vanishing velocity and without double points in a period.  Its
points above two thirds of the collar height are points of the arc; the others lie in the plane
`y = 0`, over the interval between the two end points of the arc.

## Main results

* `TangleB.IsCupArc.deriv_cupCurve_ne_zero`: the velocity vanishes nowhere.
* `TangleB.IsCupArc.cupCurve_eq_imp`: two times with the same point differ by an even integer.
* `TangleB.IsCupArc.cupCurve_high_or_low`: the points of the closed-up arc.
* `TangleB.IsCupArc.cupCurve_ne`: the closed-up arcs of two disjoint arcs with disjoint intervals
  between their end points are disjoint.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

open Curve (smoothStep smoothHump)

/-! ### Functions with a sign of the derivative below a level -/

/-- A function with positive derivative at `m` takes smaller values at points just before
`m`. -/
theorem exists_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' m t : ℝ} (h : HasDerivAt f f' m)
    (hf' : 0 < f') (ht : t < m) : ∃ y ∈ Ioo t m, f y < f m := by
  have h1 : ∀ᶠ y in 𝓝[≠] m, 0 < slope f m y :=
    (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hf')
  have h2 : ∀ᶠ y in 𝓝[<] m, 0 < slope f m y :=
    h1.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
  have h3 : ∀ᶠ y in 𝓝[<] m, y ∈ Ioo t m := Ioo_mem_nhdsLT ht
  obtain ⟨y, hy, hy'⟩ := (h2.and h3).exists
  refine ⟨y, hy', ?_⟩
  rw [slope_def_field] at hy
  by_contra hc
  have h4 : (f y - f m) / (y - m) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hy'.2])
  linarith

/-- If the derivative of `f` is positive wherever `f ≤ c` on the interval `[s, t]`, and
`f t ≤ c`, then `f ≤ f t` on `[s, t]`: once above the level `c`, the function cannot come back
to it. -/
theorem le_of_deriv_pos_of_le {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c s t : ℝ}
    (h : ∀ x ∈ Icc s t, f x ≤ c → 0 < deriv f x) (ht : f t ≤ c) {x : ℝ} (hx : x ∈ Icc s t) :
    f x ≤ f t := by
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hx.2)
    (hf.continuous.continuousOn (s := Icc x t))
  have hmin' : ∀ y ∈ Icc x t, f m ≤ f y := fun y hy => isMinOn_iff.1 hmin y hy
  have hmt : f m ≤ f t := hmin' t (right_mem_Icc.2 hx.2)
  rcases eq_or_lt_of_le hm.1 with hxm | hxm
  · rw [hxm]; exact hmt
  · have hpos := h m ⟨hx.1.trans hm.1, hm.2⟩ (hmt.trans ht)
    obtain ⟨y, hy, hlt⟩ := exists_lt_of_hasDerivAt_pos (hf m).hasDerivAt hpos hxm
    exact absurd (hmin' y ⟨hy.1.le, hy.2.le.trans hm.2⟩) (not_le.2 hlt)

/-- If the derivative of `f` is negative wherever `f ≤ c` on the interval `[s, t]`, and
`f s ≤ c`, then `f ≤ f s` on `[s, t]`. -/
theorem le_of_deriv_neg_of_le {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c s t : ℝ}
    (h : ∀ x ∈ Icc s t, f x ≤ c → deriv f x < 0) (hs : f s ≤ c) {x : ℝ} (hx : x ∈ Icc s t) :
    f x ≤ f s := by
  have hg : Differentiable ℝ fun y : ℝ => f (-y) := hf.comp differentiable_neg
  have key := le_of_deriv_pos_of_le (f := fun y => f (-y)) hg (c := c) (s := -t) (t := -s)
    (fun y hy hle => by
      rw [deriv_comp_neg]
      have := h (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ hle
      linarith)
    (by simpa using hs) (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa using key

/-! ### The hump and the lowered heights -/

/-- On `[0, 1]` the hump takes values between `0` and `1 / 2`. -/
theorem smoothHump_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    smoothHump t ∈ Icc (0 : ℝ) (1 / 2) := by
  constructor
  · rw [Curve.smoothHump_eq]
    exact add_nonneg (mul_nonneg h0 (by linarith [Curve.smoothStep_le_one t]))
      (mul_nonneg (by linarith) (Curve.smoothStep_nonneg t))
  · rcases eq_or_ne t (1 / 2) with rfl | h
    · exact Curve.smoothHump_half.le
    · exact (Curve.smoothHump_lt_half h).le

/-- The hump rises before the time `1 / 2`. -/
theorem deriv_smoothHump_pos {t : ℝ} (h : t < 1 / 2) : 0 < deriv smoothHump t := by
  rw [(Curve.smoothHump_hasDerivAt t).deriv]
  have hd := Curve.deriv_smoothStep_nonneg t
  have := Curve.smoothStep_lt_half h
  have : 0 ≤ (1 - 2 * t) * deriv smoothStep t := mul_nonneg (by linarith) hd
  linarith

/-- The hump falls after the time `1 / 2`. -/
theorem deriv_smoothHump_neg {t : ℝ} (h : 1 / 2 < t) : deriv smoothHump t < 0 := by
  rw [(Curve.smoothHump_hasDerivAt t).deriv]
  have hd := Curve.deriv_smoothStep_nonneg t
  have := Curve.half_lt_smoothStep h
  have : (1 - 2 * t) * deriv smoothStep t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hd
  linarith

/-- Heights from two thirds of the collar height on are kept. -/
theorem cupLift_of_ge {ζ z : ℝ} (hζ : 0 < ζ) (h : 2 * ζ / 3 ≤ z) (t : ℝ) :
    cupLift ζ z t = z := by
  have h1 : smoothStep (z / ζ) = 1 :=
    Curve.smoothStep_of_ge (by rw [le_div_iff₀ hζ]; linarith)
  simp [cupLift, h1]

/-- A height that is not negative is not raised. -/
theorem cupLift_le (ζ : ℝ) {z t : ℝ} (hz : 0 ≤ z) (ht : smoothHump t ≤ 1 / 2) :
    cupLift ζ z t ≤ z := by
  have a := Curve.smoothStep_le_one (z / ζ)
  unfold cupLift
  nlinarith [mul_nonneg (sub_nonneg.2 a) (by linarith : (0 : ℝ) ≤ z + 1 - smoothHump t)]

/-- During the time `[0, 1]` a height that is not negative is not moved below `-1`. -/
theorem neg_one_le_cupLift (ζ : ℝ) {z t : ℝ} (hz : 0 ≤ z) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    -1 ≤ cupLift ζ z t := by
  have a := Curve.smoothStep_nonneg (z / ζ)
  have b := smoothHump_mem_Icc h0 h1
  unfold cupLift
  nlinarith [mul_nonneg a (by linarith [b.2] : (0 : ℝ) ≤ z + 1 - smoothHump t), b.1]

/-- The derivative of the lowered height along a curve with height `z`. -/
theorem hasDerivAt_cupLift (ζ : ℝ) {z : ℝ → ℝ} {z' t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => cupLift ζ (z s) s)
      ((1 - smoothStep (z t / ζ)) * deriv smoothHump t + smoothStep (z t / ζ) * z' +
        deriv smoothStep (z t / ζ) * (z' / ζ) * (z t + 1 - smoothHump t)) t := by
  have hH : HasDerivAt smoothHump (deriv smoothHump t) t :=
    (Curve.smoothHump_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
  have hS : HasDerivAt (fun s => smoothStep (z s / ζ))
      (deriv smoothStep (z t / ζ) * (z' / ζ)) t :=
    (Curve.smoothStep_differentiableAt _).hasDerivAt.comp t (hz.div_const ζ)
  have h := ((hasDerivAt_const t (-1 : ℝ)).add hH).add (hS.mul ((hz.add_const 1).sub hH))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

/-- The slope of the lowered height is positive where the height and the hump both rise. -/
theorem cupLift_slope_pos {S S' H' z' ζ K : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hS' : 0 ≤ S')
    (hH' : 0 < H') (hz' : 0 < z') (hζ : 0 < ζ) (hK : 0 ≤ K) :
    0 < (1 - S) * H' + S * z' + S' * (z' / ζ) * K := by
  have h1 : 0 ≤ S' * (z' / ζ) * K := mul_nonneg (mul_nonneg hS' (div_nonneg hz'.le hζ.le)) hK
  have h2 : 0 < (1 - S) * H' + S * z' := by
    rcases le_or_gt S (1 / 2) with h | h
    · nlinarith [mul_nonneg hS0 hz'.le]
    · nlinarith [mul_nonneg (sub_nonneg.2 hS1) hH'.le]
  linarith

/-- The slope of the lowered height is negative where the height and the hump both fall. -/
theorem cupLift_slope_neg {S S' H' z' ζ K : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hS' : 0 ≤ S')
    (hH' : H' < 0) (hz' : z' < 0) (hζ : 0 < ζ) (hK : 0 ≤ K) :
    (1 - S) * H' + S * z' + S' * (z' / ζ) * K < 0 := by
  have h := cupLift_slope_pos hS0 hS1 hS' (neg_pos.2 hH') (neg_pos.2 hz') hζ hK
  have e : (1 - S) * -H' + S * -z' + S' * (-z' / ζ) * K =
      -((1 - S) * H' + S * z' + S' * (z' / ζ) * K) := by ring
  linarith

/-! ### The closing path -/

/-- During the time `(1, 2)` the closed-up arc is the returning path, in coordinates. -/
theorem cupCurve_of_mem_Ioo (α : ℝ × ℝ → ℝ × ℝ × ℝ) (a b ζ u : ℝ) {t : ℝ} (h1 : 1 < t)
    (h2 : t < 2) : cupCurve α a b ζ (u, t) =
      (a + (b - a) * (1 - smoothStep (t - 1)), 0, -1 - smoothHump (t - 1)) := by
  rw [cupCurve_of_mem_Ioc α a b ζ u h1 h2, cupPath, cupLoop_of_ge (by linarith) (by linarith)]
  simp [sub_eq_add_neg]

/-- The closed-up arc at a time and at its representative in `[0, 2)`. -/
theorem cupCurve_wrapTwo (α : ℝ × ℝ → ℝ × ℝ × ℝ) (a b ζ u t : ℝ) :
    cupCurve α a b ζ (u, wrapTwo t) = cupCurve α a b ζ (u, t) := by
  have hper : Function.Periodic (fun t => cupCurve α a b ζ (u, t)) 2 :=
    cupCurve_periodic α a b ζ u
  have h := hper.sub_int_mul_eq (x := t) ⌊t / 2⌋
  rw [wrapTwo, mul_comm]
  exact h

/-- The velocity of the closing path does not vanish. -/
theorem deriv_cupPath_ne_zero {a b : ℝ} (hab : a ≠ b) {t : ℝ} (h0 : -(1 / 3) < t)
    (h1 : t < 7 / 3) : deriv (cupPath a b) t ≠ 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have dS : ∀ s : ℝ, DifferentiableAt ℝ smoothStep s := Curve.smoothStep_differentiableAt
  have dH : ∀ s : ℝ, DifferentiableAt ℝ smoothHump s := fun s =>
    (Curve.smoothHump_contDiff.differentiable (by simp)).differentiableAt
  rcases lt_or_ge t (4 / 3) with h | h
  · have hev : cupPath a b =ᶠ[𝓝 t]
        fun s => (a + (b - a) * smoothStep s, (0 : ℝ), -1 + smoothHump s) := by
      filter_upwards [Ioo_mem_nhds h0 h] with s hs
      rw [cupPath, cupLoop_of_le hs.1.le hs.2.le]
    rw [hev.deriv_eq, Curve.deriv_triple (((dS t).const_mul _).const_add _)
      (differentiableAt_const _) ((dH t).const_add _)]
    intro h0
    have e1 := congrArg Prod.fst h0
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
    simp only [Prod.fst_zero, Prod.snd_zero] at e1 e3
    rw [deriv_const_add, deriv_const_mul _ (dS t)] at e1
    rw [deriv_const_add] at e3
    rcases Curve.deriv_smoothStep_or_smoothHump_ne_zero t with hne | hne
    · exact hne ((mul_eq_zero.1 e1).resolve_left hba)
    · exact hne e3
  · have hev : cupPath a b =ᶠ[𝓝 t]
        fun s => (a + (b - a) * (1 - smoothStep (s - 1)), (0 : ℝ), -1 - smoothHump (s - 1)) := by
      filter_upwards [Ioo_mem_nhds (by linarith : (2 / 3 : ℝ) < t) h1] with s hs
      rw [cupPath, cupLoop_of_ge hs.1.le (by linarith [hs.2])]
      simp [sub_eq_add_neg]
    have dsub : DifferentiableAt ℝ (fun s : ℝ => s - 1) t := differentiableAt_id.sub_const 1
    have dS' : DifferentiableAt ℝ (fun s : ℝ => smoothStep (s - 1)) t :=
      DifferentiableAt.comp (g := smoothStep) t (dS (t - 1)) dsub
    have dH' : DifferentiableAt ℝ (fun s : ℝ => smoothHump (s - 1)) t :=
      DifferentiableAt.comp (g := smoothHump) t (dH (t - 1)) dsub
    rw [hev.deriv_eq, Curve.deriv_triple (((dS'.const_sub 1).const_mul _).const_add _)
      (differentiableAt_const _) (dH'.const_sub _)]
    intro h0
    have e1 := congrArg Prod.fst h0
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
    simp only [Prod.fst_zero, Prod.snd_zero] at e1 e3
    rw [deriv_const_add, deriv_const_mul _ (dS'.const_sub 1), deriv_const_sub,
      deriv_comp_sub_const] at e1
    rw [deriv_const_sub, deriv_comp_sub_const] at e3
    rcases Curve.deriv_smoothStep_or_smoothHump_ne_zero (t - 1) with hne | hne
    · exact hne (neg_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hba))
    · exact hne (neg_eq_zero.1 e3)

namespace IsCupArc

variable {α : ℝ × ℝ → ℝ × ℝ × ℝ} {a b η ζ : ℝ}

/-! ### The heights along an arc -/

/-- The arcs of the family are smooth curves. -/
theorem contDiff_arc (h : IsCupArc α a b η ζ) (u : ℝ) : ContDiff ℝ ∞ fun s => α (u, s) :=
  h.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The derivative of the height along an arc is the height of its velocity. -/
theorem hasDerivAt_height (h : IsCupArc α a b η ζ) (u t : ℝ) :
    HasDerivAt (fun s => (α (u, s)).2.2) (deriv (fun s => α (u, s)) t).2.2 t := by
  have h1 : HasDerivAt (fun s => α (u, s)) (deriv (fun s => α (u, s)) t) t :=
    ((h.contDiff_arc u).differentiable (by simp)).differentiableAt.hasDerivAt
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h1

/-- The heights along an arc are not negative. -/
theorem height_nonneg (h : IsCupArc α a b η ζ) (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (α (u, t)).2.2 := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, h.zero]
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1, h.one]
  · exact (h.pos u t ⟨h0, h1⟩).le

/-- A point of an arc below the collar height lies on one of the two collars. -/
theorem lt_or_lt_of_height_lt (h : IsCupArc α a b η ζ) (u : ℝ) {t : ℝ}
    (hz : (α (u, t)).2.2 < ζ) : t < η ∨ 1 - η < t := by
  rcases lt_or_ge t η with hl | hl
  · exact Or.inl hl
  · rcases lt_or_ge (1 - η) t with hr | hr
    · exact Or.inr hr
    · exact absurd (h.mid u t ⟨hl, hr⟩) (not_le.2 hz)

/-- On the first collar, before a point below the collar height the arc is lower still. -/
theorem height_le_left (h : IsCupArc α a b η ζ) (u : ℝ) {t₂ : ℝ} (ht₂ : t₂ ∈ Icc (0 : ℝ) η)
    (hz : (α (u, t₂)).2.2 ≤ ζ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) t₂) :
    (α (u, t)).2.2 ≤ (α (u, t₂)).2.2 := by
  refine le_of_deriv_pos_of_le (f := fun s => (α (u, s)).2.2)
    (fun s => (h.hasDerivAt_height u s).differentiableAt) (c := ζ) (s := 0) (t := t₂)
    (fun x hx hle => ?_) hz ht
  rw [(h.hasDerivAt_height u x).deriv]
  exact (h.left u x ⟨hx.1, hx.2.trans ht₂.2⟩ hle).2.2

/-- On the last collar, after a point below the collar height the arc is lower still. -/
theorem height_le_right (h : IsCupArc α a b η ζ) (u : ℝ) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Icc (1 - η) (1 : ℝ)) (hz : (α (u, t₁)).2.2 ≤ ζ) {t : ℝ}
    (ht : t ∈ Icc t₁ (1 : ℝ)) : (α (u, t)).2.2 ≤ (α (u, t₁)).2.2 := by
  refine le_of_deriv_neg_of_le (f := fun s => (α (u, s)).2.2)
    (fun s => (h.hasDerivAt_height u s).differentiableAt) (c := ζ) (s := t₁) (t := 1)
    (fun x hx hle => ?_) hz ht
  rw [(h.hasDerivAt_height u x).deriv]
  exact (h.right u x ⟨ht₁.1.trans hx.1, hx.2⟩ hle).2.2

/-- The lowered height along an arc is a continuous function of the time. -/
theorem continuous_lift (h : IsCupArc α a b η ζ) (u : ℝ) :
    Continuous fun s => cupLift ζ (α (u, s)).2.2 s :=
  continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_cupLift ζ (h.hasDerivAt_height u t)).continuousAt

/-- The lowered height rises at the points of the first collar below the collar height. -/
theorem deriv_lift_pos (h : IsCupArc α a b η ζ) (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) η)
    (hz : (α (u, t)).2.2 ≤ ζ) : 0 < deriv (fun s => cupLift ζ (α (u, s)).2.2 s) t := by
  have hη := h.eta_lt
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  rw [(hasDerivAt_cupLift ζ (h.hasDerivAt_height u t)).deriv]
  exact cupLift_slope_pos (Curve.smoothStep_nonneg _) (Curve.smoothStep_le_one _)
    (Curve.deriv_smoothStep_nonneg _) (deriv_smoothHump_pos (by linarith [ht.2]))
    (h.left u t ht hz).2.2 h.zeta_pos
    (by linarith [h.height_nonneg u ht1, (smoothHump_mem_Icc ht1.1 ht1.2).2])

/-- The lowered height falls at the points of the last collar below the collar height. -/
theorem deriv_lift_neg (h : IsCupArc α a b η ζ) (u : ℝ) {t : ℝ}
    (ht : t ∈ Icc (1 - η) (1 : ℝ)) (hz : (α (u, t)).2.2 ≤ ζ) :
    deriv (fun s => cupLift ζ (α (u, s)).2.2 s) t < 0 := by
  have hη := h.eta_lt
  have hη' := h.eta_pos
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  rw [(hasDerivAt_cupLift ζ (h.hasDerivAt_height u t)).deriv]
  exact cupLift_slope_neg (Curve.smoothStep_nonneg _) (Curve.smoothStep_le_one _)
    (Curve.deriv_smoothStep_nonneg _) (deriv_smoothHump_neg (by linarith [ht.1]))
    (h.right u t ht hz).2.2 h.zeta_pos
    (by linarith [h.height_nonneg u ht1, (smoothHump_mem_Icc ht1.1 ht1.2).2])

/-- The lowered height is strictly increasing on the first collar up to a point below the
collar height. -/
theorem lift_strictMonoOn (h : IsCupArc α a b η ζ) (u : ℝ) {t₂ : ℝ} (ht₂ : t₂ ∈ Icc (0 : ℝ) η)
    (hz : (α (u, t₂)).2.2 ≤ ζ) :
    StrictMonoOn (fun s => cupLift ζ (α (u, s)).2.2 s) (Icc 0 t₂) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 t₂) (h.continuous_lift u).continuousOn
    fun x hx => ?_
  rw [interior_Icc] at hx
  have hx' : x ∈ Icc (0 : ℝ) t₂ := ⟨hx.1.le, hx.2.le⟩
  exact h.deriv_lift_pos u ⟨hx'.1, hx'.2.trans ht₂.2⟩ ((h.height_le_left u ht₂ hz hx').trans hz)

/-- The lowered height is strictly decreasing on the last collar from a point below the collar
height on. -/
theorem lift_strictAntiOn (h : IsCupArc α a b η ζ) (u : ℝ) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Icc (1 - η) (1 : ℝ)) (hz : (α (u, t₁)).2.2 ≤ ζ) :
    StrictAntiOn (fun s => cupLift ζ (α (u, s)).2.2 s) (Icc t₁ 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc t₁ 1) (h.continuous_lift u).continuousOn
    fun x hx => ?_
  rw [interior_Icc] at hx
  have hx' : x ∈ Icc t₁ (1 : ℝ) := ⟨hx.1.le, hx.2.le⟩
  exact h.deriv_lift_neg u ⟨ht₁.1.trans hx'.1, hx'.2⟩ ((h.height_le_right u ht₁ hz hx').trans hz)

/-! ### The points of the closed-up arc -/

/-- A point of the arc from two thirds of the collar height on is a point of the closed-up
arc. -/
theorem cupCurve_of_high (h : IsCupArc α a b η ζ) (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : 2 * ζ / 3 ≤ (α (u, t)).2.2) : cupCurve α a b ζ (u, t) = α (u, t) := by
  rw [cupCurve_of_mem_Icc α a b ζ u ht.1 ht.2, cupLift_of_ge h.zeta_pos hz]

/-- A point of the first collar below the collar height is moved along its vertical line. -/
theorem cupCurve_of_low_left (h : IsCupArc α a b η ζ) (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) η)
    (hz : (α (u, t)).2.2 ≤ ζ) :
    cupCurve α a b ζ (u, t) = (a, 0, cupLift ζ (α (u, t)).2.2 t) := by
  have hl := h.left u t ht hz
  rw [cupCurve_of_mem_Icc α a b ζ u ht.1 (by linarith [ht.2, h.eta_lt]), hl.1, hl.2.1]

/-- A point of the last collar below the collar height is moved along its vertical line. -/
theorem cupCurve_of_low_right (h : IsCupArc α a b η ζ) (u : ℝ) {t : ℝ}
    (ht : t ∈ Icc (1 - η) (1 : ℝ)) (hz : (α (u, t)).2.2 ≤ ζ) :
    cupCurve α a b ζ (u, t) = (b, 0, cupLift ζ (α (u, t)).2.2 t) := by
  have hr := h.right u t ht hz
  rw [cupCurve_of_mem_Icc α a b ζ u (by linarith [ht.1, h.eta_lt]) ht.2, hr.1, hr.2.1]

/-- The three kinds of points of the closed-up arc during the time `[0, 1]`: points of the arc
from two thirds of the collar height on, and lower points on the two vertical lines. -/
theorem cupCurve_cases (h : IsCupArc α a b η ζ) (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (2 * ζ / 3 ≤ (α (u, t)).2.2 ∧ cupCurve α a b ζ (u, t) = α (u, t)) ∨
      ((α (u, t)).2.2 < 2 * ζ / 3 ∧ t ∈ Icc (0 : ℝ) η ∧
        cupCurve α a b ζ (u, t) = (a, 0, cupLift ζ (α (u, t)).2.2 t)) ∨
      ((α (u, t)).2.2 < 2 * ζ / 3 ∧ t ∈ Icc (1 - η) (1 : ℝ) ∧
        cupCurve α a b ζ (u, t) = (b, 0, cupLift ζ (α (u, t)).2.2 t)) := by
  have hζ := h.zeta_pos
  rcases le_or_gt (2 * ζ / 3) (α (u, t)).2.2 with hz | hz
  · exact Or.inl ⟨hz, h.cupCurve_of_high u ht hz⟩
  · have hz' : (α (u, t)).2.2 < ζ := by linarith
    rcases h.lt_or_lt_of_height_lt u hz' with hl | hr
    · exact Or.inr (Or.inl ⟨hz, ⟨ht.1, hl.le⟩, h.cupCurve_of_low_left u ⟨ht.1, hl.le⟩ hz'.le⟩)
    · exact Or.inr (Or.inr ⟨hz, ⟨hr.le, ht.2⟩, h.cupCurve_of_low_right u ⟨hr.le, ht.2⟩ hz'.le⟩)

/-- During the time `[0, 1]` the closed-up arc is not higher than the arc. -/
theorem height_cupCurve_le (h : IsCupArc α a b η ζ) (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (cupCurve α a b ζ (u, t)).2.2 ≤ (α (u, t)).2.2 := by
  rw [cupCurve_of_mem_Icc α a b ζ u ht.1 ht.2]
  exact cupLift_le ζ (h.height_nonneg u ht) (smoothHump_mem_Icc ht.1 ht.2).2

/-- During the time `[0, 1]` the closed-up arc stays above the height `-1`. -/
theorem neg_one_le_height_cupCurve (h : IsCupArc α a b η ζ) (u : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : -1 ≤ (cupCurve α a b ζ (u, t)).2.2 := by
  rw [cupCurve_of_mem_Icc α a b ζ u ht.1 ht.2]
  exact neg_one_le_cupLift ζ (h.height_nonneg u ht) ht.1 ht.2

/-! ### The closed-up arc has no double points -/

/-- The closed-up arc has no double points during the time `[0, 1]`. -/
theorem cupCurve_injOn_Icc (h : IsCupArc α a b η ζ) (u : ℝ) :
    InjOn (fun t => cupCurve α a b ζ (u, t)) (Icc 0 1) := by
  have hζ := h.zeta_pos
  -- the heights of a high and of a low point differ
  have hHL : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, 2 * ζ / 3 ≤ (α (u, t₁)).2.2 →
      (α (u, t₂)).2.2 < 2 * ζ / 3 → cupCurve α a b ζ (u, t₁) ≠ cupCurve α a b ζ (u, t₂) := by
    intro t₁ ht₁ t₂ ht₂ hz₁ hz₂ heq
    have e1 := h.cupCurve_of_high u ht₁ hz₁
    have e2 := h.height_cupCurve_le u ht₂
    rw [← heq, e1] at e2
    linarith
  -- two low points of the first collar
  have hLL : ∀ t₁ ∈ Icc (0 : ℝ) η, ∀ t₂ ∈ Icc (0 : ℝ) η, (α (u, t₂)).2.2 ≤ ζ → t₁ < t₂ →
      cupLift ζ (α (u, t₁)).2.2 t₁ ≠ cupLift ζ (α (u, t₂)).2.2 t₂ := by
    intro t₁ ht₁ t₂ ht₂ hz₂ hlt
    exact (h.lift_strictMonoOn u ht₂ hz₂ ⟨ht₁.1, hlt.le⟩ ⟨ht₂.1, le_rfl⟩ hlt).ne
  -- two low points of the last collar
  have hRR : ∀ t₁ ∈ Icc (1 - η) (1 : ℝ), ∀ t₂ ∈ Icc (1 - η) (1 : ℝ), (α (u, t₁)).2.2 ≤ ζ →
      t₁ < t₂ → cupLift ζ (α (u, t₁)).2.2 t₁ ≠ cupLift ζ (α (u, t₂)).2.2 t₂ := by
    intro t₁ ht₁ t₂ ht₂ hz₁ hlt
    exact (h.lift_strictAntiOn u ht₁ hz₁ ⟨le_rfl, ht₁.2⟩ ⟨hlt.le, ht₂.2⟩ hlt).ne'
  intro t₁ ht₁ t₂ ht₂ heq
  have heq' : cupCurve α a b ζ (u, t₁) = cupCurve α a b ζ (u, t₂) := heq
  rcases h.cupCurve_cases u ht₁ with ⟨hz₁, e₁⟩ | ⟨hz₁, hc₁, e₁⟩ | ⟨hz₁, hc₁, e₁⟩ <;>
    rcases h.cupCurve_cases u ht₂ with ⟨hz₂, e₂⟩ | ⟨hz₂, hc₂, e₂⟩ | ⟨hz₂, hc₂, e₂⟩
  · exact h.injOn u ht₁ ht₂ (e₁.symm.trans (heq'.trans e₂))
  · exact absurd heq' (hHL t₁ ht₁ t₂ ht₂ hz₁ hz₂)
  · exact absurd heq' (hHL t₁ ht₁ t₂ ht₂ hz₁ hz₂)
  · exact absurd heq'.symm (hHL t₂ ht₂ t₁ ht₁ hz₂ hz₁)
  · rw [e₁, e₂] at heq'
    have e3 : cupLift ζ (α (u, t₁)).2.2 t₁ = cupLift ζ (α (u, t₂)).2.2 t₂ :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq'
    rcases lt_trichotomy t₁ t₂ with hlt | heq₂ | hgt
    · exact absurd e3 (hLL t₁ hc₁ t₂ hc₂ (by linarith) hlt)
    · exact heq₂
    · exact absurd e3.symm (hLL t₂ hc₂ t₁ hc₁ (by linarith) hgt)
  · rw [e₁, e₂] at heq'
    exact absurd (congrArg Prod.fst heq') h.ne
  · exact absurd heq'.symm (hHL t₂ ht₂ t₁ ht₁ hz₂ hz₁)
  · rw [e₁, e₂] at heq'
    exact absurd (congrArg Prod.fst heq').symm h.ne
  · rw [e₁, e₂] at heq'
    have e3 : cupLift ζ (α (u, t₁)).2.2 t₁ = cupLift ζ (α (u, t₂)).2.2 t₂ :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq'
    rcases lt_trichotomy t₁ t₂ with hlt | heq₂ | hgt
    · exact absurd e3 (hRR t₁ hc₁ t₂ hc₂ (by linarith) hlt)
    · exact heq₂
    · exact absurd e3.symm (hRR t₂ hc₂ t₁ hc₁ (by linarith) hgt)

/-- During the time `(1, 2)` the closed-up arc lies below the height `-1`. -/
theorem height_cupCurve_lt (α : ℝ × ℝ → ℝ × ℝ × ℝ) (a b ζ u : ℝ) {t : ℝ} (h1 : 1 < t)
    (h2 : t < 2) : (cupCurve α a b ζ (u, t)).2.2 < -1 := by
  rw [cupCurve_of_mem_Ioo α a b ζ u h1 h2]
  have := Curve.smoothHump_pos (t := t - 1) (by linarith) (by linarith)
  show -1 - smoothHump (t - 1) < -1
  linarith

/-- The closed-up arc has no double points in a period. -/
theorem cupCurve_injOn (h : IsCupArc α a b η ζ) (u : ℝ) :
    InjOn (fun t => cupCurve α a b ζ (u, t)) (Ico 0 2) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have heq' : cupCurve α a b ζ (u, t₁) = cupCurve α a b ζ (u, t₂) := heq
  rcases le_or_gt t₁ 1 with h₁ | h₁ <;> rcases le_or_gt t₂ 1 with h₂ | h₂
  · exact h.cupCurve_injOn_Icc u ⟨ht₁.1, h₁⟩ ⟨ht₂.1, h₂⟩ heq
  · have e1 := h.neg_one_le_height_cupCurve u ⟨ht₁.1, h₁⟩
    have e2 := height_cupCurve_lt α a b ζ u h₂ ht₂.2
    rw [heq'] at e1
    linarith
  · have e1 := h.neg_one_le_height_cupCurve u ⟨ht₂.1, h₂⟩
    have e2 := height_cupCurve_lt α a b ζ u h₁ ht₁.2
    rw [heq'] at e2
    linarith
  · rw [cupCurve_of_mem_Ioo α a b ζ u h₁ ht₁.2, cupCurve_of_mem_Ioo α a b ζ u h₂ ht₂.2] at heq'
    have e1 : a + (b - a) * (1 - smoothStep (t₁ - 1)) = a + (b - a) * (1 - smoothStep (t₂ - 1)) :=
      congrArg Prod.fst heq'
    have e3 : -1 - smoothHump (t₁ - 1) = -1 - smoothHump (t₂ - 1) :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq'
    have hba : b - a ≠ 0 := sub_ne_zero.2 h.ne.symm
    have e1' : smoothStep (t₁ - 1) = smoothStep (t₂ - 1) := by
      have := mul_left_cancel₀ hba (add_left_cancel e1)
      linarith
    have := Curve.smoothStep_smoothHump_injective e1' (by linarith)
    linarith

/-- Two times at which the closed-up arc passes through the same point differ by an even
integer. -/
theorem cupCurve_eq_imp (h : IsCupArc α a b η ζ) (u : ℝ) {s t : ℝ}
    (heq : cupCurve α a b ζ (u, s) = cupCurve α a b ζ (u, t)) : ∃ k : ℤ, s - t = k * 2 := by
  have e : wrapTwo s = wrapTwo t := by
    refine h.cupCurve_injOn u ⟨wrapTwo_nonneg s, wrapTwo_lt s⟩ ⟨wrapTwo_nonneg t, wrapTwo_lt t⟩ ?_
    show cupCurve α a b ζ (u, wrapTwo s) = cupCurve α a b ζ (u, wrapTwo t)
    rw [cupCurve_wrapTwo, cupCurve_wrapTwo, heq]
  obtain ⟨k, hk⟩ := exists_int_wrapTwo s
  obtain ⟨l, hl⟩ := exists_int_wrapTwo t
  refine ⟨k - l, ?_⟩
  push_cast
  linarith

/-- Every point of the closed-up arc is a point of the arc at least two thirds of the collar
height high, or a lower point of the plane `y = 0` over the interval between the two end
points. -/
theorem cupCurve_high_or_low (h : IsCupArc α a b η ζ) (u t : ℝ) :
    (∃ w ∈ Icc (0 : ℝ) 1, 2 * ζ / 3 ≤ (α (u, w)).2.2 ∧ cupCurve α a b ζ (u, t) = α (u, w)) ∨
      ((cupCurve α a b ζ (u, t)).2.1 = 0 ∧ (cupCurve α a b ζ (u, t)).2.2 < 2 * ζ / 3 ∧
        (cupCurve α a b ζ (u, t)).1 ∈ uIcc a b) := by
  have hζ := h.zeta_pos
  rw [← cupCurve_wrapTwo α a b ζ u t]
  have h0 := wrapTwo_nonneg t
  have h2 := wrapTwo_lt t
  rcases le_or_gt (wrapTwo t) 1 with h1 | h1
  · have hw : wrapTwo t ∈ Icc (0 : ℝ) 1 := ⟨h0, h1⟩
    have hle := h.height_cupCurve_le u hw
    rcases h.cupCurve_cases u hw with ⟨hz, e⟩ | ⟨hz, -, e⟩ | ⟨hz, -, e⟩
    · exact Or.inl ⟨wrapTwo t, hw, hz, e⟩
    · refine Or.inr ⟨by rw [e], by linarith, ?_⟩
      rw [e]
      exact left_mem_uIcc
    · refine Or.inr ⟨by rw [e], by linarith, ?_⟩
      rw [e]
      exact right_mem_uIcc
  · have hlt := height_cupCurve_lt α a b ζ u h1 h2
    refine Or.inr ⟨?_, by linarith, ?_⟩
    · rw [cupCurve_of_mem_Ioo α a b ζ u h1 h2]
    · rw [cupCurve_of_mem_Ioo α a b ζ u h1 h2]
      have s0 := Curve.smoothStep_nonneg (wrapTwo t - 1)
      have s1 := Curve.smoothStep_le_one (wrapTwo t - 1)
      rw [mem_uIcc]
      rcases le_total a b with hab | hab
      · left
        constructor <;> nlinarith
      · right
        constructor <;> nlinarith

/-- A point of the closed-up arc in the first period that is at least two thirds of the collar
height high is the point of the arc at the same time. -/
theorem cupCurve_of_height_ge (h : IsCupArc α a b η ζ) (u : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 2)
    (hz : 2 * ζ / 3 ≤ (cupCurve α a b ζ (u, t)).2.2) :
    t ≤ 1 ∧ cupCurve α a b ζ (u, t) = α (u, t) := by
  have hζ := h.zeta_pos
  rcases le_or_gt t 1 with h1 | h1
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, h1⟩
    exact ⟨h1, h.cupCurve_of_high u ht' (hz.trans (h.height_cupCurve_le u ht'))⟩
  · have := height_cupCurve_lt α a b ζ u h1 ht.2
    linarith

/-- The points of the closed-up arc below two thirds of the collar height lie in the plane
`y = 0`. -/
theorem cupCurve_planar (h : IsCupArc α a b η ζ) (u t : ℝ)
    (hz : (cupCurve α a b ζ (u, t)).2.2 < 2 * ζ / 3) : (cupCurve α a b ζ (u, t)).2.1 = 0 := by
  rcases h.cupCurve_high_or_low u t with ⟨w, hw, hzw, e⟩ | ⟨hy, -, -⟩
  · rw [e] at hz
    linarith
  · exact hy

/-- The closed-up arcs of two disjoint arcs are disjoint when the intervals between their end
points are disjoint. -/
theorem cupCurve_ne (h : IsCupArc α a b η ζ) {α' : ℝ × ℝ → ℝ × ℝ × ℝ} {a' b' η' : ℝ}
    (h' : IsCupArc α' a' b' η' ζ) (u : ℝ) (hd : Disjoint (uIcc a b) (uIcc a' b'))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, α (u, t) ≠ α' (u, t')) (s t : ℝ) :
    cupCurve α a b ζ (u, s) ≠ cupCurve α' a' b' ζ (u, t) := by
  intro heq
  rcases h.cupCurve_high_or_low u s with ⟨w, hw, hz, e⟩ | ⟨hy, hlow, hx⟩
  · rcases h'.cupCurve_high_or_low u t with ⟨w', hw', hz', e'⟩ | ⟨hy', hlow', hx'⟩
    · exact hne w hw w' hw' (by rw [← e, ← e', heq])
    · rw [← heq, e] at hlow'
      linarith
  · rcases h'.cupCurve_high_or_low u t with ⟨w', hw', hz', e'⟩ | ⟨hy', hlow', hx'⟩
    · rw [heq, e'] at hlow
      linarith
    · rw [heq] at hx
      exact Set.disjoint_left.1 hd hx hx'

/-- The closed-up arc does not pass through a point, not on the arc, that is at least two thirds
of the collar height high. -/
theorem cupCurve_ne_of_high (h : IsCupArc α a b η ζ) (u : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : 2 * ζ / 3 ≤ p.2.2) (hne : ∀ t ∈ Icc (0 : ℝ) 1, α (u, t) ≠ p) (s : ℝ) :
    cupCurve α a b ζ (u, s) ≠ p := by
  intro heq
  rcases h.cupCurve_high_or_low u s with ⟨w, hw, hz, e⟩ | ⟨hy, hlow, hx⟩
  · exact hne w hw (by rw [← e, heq])
  · rw [heq] at hlow
    linarith

/-! ### The velocity of the closed-up arc -/

/-- Near the time `0` the closed-up arc is the closing path. -/
theorem eventually_cupCurve_zero (h : IsCupArc α a b η ζ) (u : ℝ) :
    (fun s => cupCurve α a b ζ (u, s)) =ᶠ[𝓝 0] cupPath a b := by
  have hT : Tendsto (fun s : ℝ => (u, s)) (𝓝 0) (𝓝 (u, (0 : ℝ))) :=
    (Continuous.prodMk continuous_const continuous_id).continuousAt
  have h1 := hT.eventually (h.eventually_cupCurveAux_zero u)
  filter_upwards [h1, Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with s hs hs'
  show cupCurve α a b ζ (u, s) = cupPath a b s
  rcases lt_or_ge s 0 with hneg | hpos
  · have hw : wrapTwo s = s - 2 * ((-1 : ℤ) : ℝ) :=
      wrapTwo_eq (-1) (by push_cast; linarith [hs'.1]) (by push_cast; linarith)
    have hnot : ¬ wrapTwo s ≤ 1 := by
      rw [hw]; push_cast; linarith [hs'.1]
    simp only [cupCurve, if_neg hnot, add_zero]
  · have hw : wrapTwo s = s := wrapTwo_of_mem hpos (by linarith [hs'.2])
    simp only [cupCurve, hw]
    rw [if_pos (by linarith [hs'.2]), hs hpos, add_zero]

/-- Near the time `1` the closed-up arc is the closing path. -/
theorem eventually_cupCurve_one (h : IsCupArc α a b η ζ) (u : ℝ) :
    (fun s => cupCurve α a b ζ (u, s)) =ᶠ[𝓝 1] cupPath a b := by
  have hT : Tendsto (fun s : ℝ => (u, s)) (𝓝 1) (𝓝 (u, (1 : ℝ))) :=
    (Continuous.prodMk continuous_const continuous_id).continuousAt
  have h1 := hT.eventually (h.eventually_cupCurveAux_one u)
  filter_upwards [h1, Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
    with s hs hs'
  have hw : wrapTwo s = s := wrapTwo_of_mem hs'.1.le hs'.2
  show cupCurve α a b ζ (u, s) = cupPath a b s
  simp only [cupCurve, hw]
  split_ifs with hle
  · rw [hs hle, add_zero]
  · rw [add_zero]

/-- Near a time in `(1, 2)` the closed-up arc is the closing path. -/
theorem eventually_cupCurve_of_mem_Ioo (α : ℝ × ℝ → ℝ × ℝ × ℝ) (a b ζ u : ℝ) {t : ℝ}
    (h1 : 1 < t) (h2 : t < 2) : (fun s => cupCurve α a b ζ (u, s)) =ᶠ[𝓝 t] cupPath a b := by
  filter_upwards [Ioo_mem_nhds h1 h2] with s hs
  exact cupCurve_of_mem_Ioc α a b ζ u hs.1 hs.2

/-- The velocity of the closed-up arc vanishes nowhere. -/
theorem deriv_cupCurve_ne_zero (h : IsCupArc α a b η ζ) (u t : ℝ) :
    deriv (fun s => cupCurve α a b ζ (u, s)) t ≠ 0 := by
  have hζ := h.zeta_pos
  -- reduce to a time in the first period
  obtain ⟨k, hk⟩ := exists_int_wrapTwo t
  have hper : Function.Periodic (fun s => cupCurve α a b ζ (u, s)) 2 :=
    cupCurve_periodic α a b ζ u
  have hshift : (fun s => cupCurve α a b ζ (u, s)) =
      fun s => cupCurve α a b ζ (u, s - 2 * k) := by
    funext s
    have e := hper.sub_int_mul_eq (x := s) k
    rw [mul_comm] at e
    exact e.symm
  have hd : deriv (fun s => cupCurve α a b ζ (u, s)) t =
      deriv (fun s => cupCurve α a b ζ (u, s)) (wrapTwo t) := by
    conv_lhs => rw [hshift]
    rw [deriv_comp_sub_const (f := fun s => cupCurve α a b ζ (u, s)), hk]
  rw [hd]
  have h0 := wrapTwo_nonneg t
  have h2 := wrapTwo_lt t
  generalize wrapTwo t = w at h0 h2
  rcases eq_or_lt_of_le h0 with hw0 | hw0
  · rw [← hw0, (h.eventually_cupCurve_zero u).deriv_eq]
    exact deriv_cupPath_ne_zero h.ne (by norm_num) (by norm_num)
  rcases lt_trichotomy w 1 with hw1 | hw1 | hw1
  · have hc : ContinuousAt (fun s => (α (u, s)).2.2) w :=
      (h.hasDerivAt_height u w).continuousAt
    rcases lt_or_ge (2 * ζ / 3) (α (u, w)).2.2 with hz | hz
    · -- a high point: the closed-up arc is the arc nearby
      have hev : (fun s => cupCurve α a b ζ (u, s)) =ᶠ[𝓝 w] fun s => α (u, s) := by
        filter_upwards [hc.eventually (lt_mem_nhds hz), Ioo_mem_nhds hw0 hw1] with s hs hs'
        exact h.cupCurve_of_high u ⟨hs'.1.le, hs'.2.le⟩ hs.le
      rw [hev.deriv_eq]
      exact h.deriv_ne u w ⟨hw0.le, hw1.le⟩
    · -- a low point: the closed-up arc runs on a vertical line nearby
      have hz' : (α (u, w)).2.2 < ζ := by linarith
      have dL : DifferentiableAt ℝ (fun s => cupLift ζ (α (u, s)).2.2 s) w :=
        (hasDerivAt_cupLift ζ (h.hasDerivAt_height u w)).differentiableAt
      rcases h.lt_or_lt_of_height_lt u hz' with hl | hr
      · have hev : (fun s => cupCurve α a b ζ (u, s)) =ᶠ[𝓝 w]
            fun s => (a, (0 : ℝ), cupLift ζ (α (u, s)).2.2 s) := by
          filter_upwards [hc.eventually (gt_mem_nhds hz'), Ioo_mem_nhds hw0 hl] with s hs hs'
          exact h.cupCurve_of_low_left u ⟨hs'.1.le, hs'.2.le⟩ hs.le
        rw [hev.deriv_eq,
          Curve.deriv_triple (differentiableAt_const _) (differentiableAt_const _) dL]
        intro h0
        have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
        simp only [Prod.snd_zero] at e3
        exact (h.deriv_lift_pos u ⟨hw0.le, hl.le⟩ hz'.le).ne' e3
      · have hev : (fun s => cupCurve α a b ζ (u, s)) =ᶠ[𝓝 w]
            fun s => (b, (0 : ℝ), cupLift ζ (α (u, s)).2.2 s) := by
          filter_upwards [hc.eventually (gt_mem_nhds hz'), Ioo_mem_nhds hr hw1] with s hs hs'
          exact h.cupCurve_of_low_right u ⟨hs'.1.le, hs'.2.le⟩ hs.le
        rw [hev.deriv_eq,
          Curve.deriv_triple (differentiableAt_const _) (differentiableAt_const _) dL]
        intro h0
        have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
        simp only [Prod.snd_zero] at e3
        exact (h.deriv_lift_neg u ⟨hr.le, hw1.le⟩ hz'.le).ne e3
  · rw [hw1, (h.eventually_cupCurve_one u).deriv_eq]
    exact deriv_cupPath_ne_zero h.ne (by norm_num) (by norm_num)
  · rw [(eventually_cupCurve_of_mem_Ioo α a b ζ u hw1 h2).deriv_eq]
    exact deriv_cupPath_ne_zero h.ne (by linarith) (by linarith)

end IsCupArc

end TangleB
