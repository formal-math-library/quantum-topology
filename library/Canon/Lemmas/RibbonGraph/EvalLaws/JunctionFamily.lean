/-
The junction of a chord of a chart with the two legs of its arc: the family of curves.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Bridge
import Canon.Lemmas.RibbonGraph.EvalLaws.Mark
import Canon.Lemmas.RibbonGraph.Tail.Junction

/-!
# The junction of a chord with the two legs of its arc

An arc of a framed curve crosses the square of a chart along a chord. The file sets up, without
any diagram, the family of framed curves that moves the arc, inside the square, to the bridge
between its two legs outside the square: the curve of the chart over a standard path between the
two points of the bases, spliced with the two legs.

* `RibbonGraphB.ArcJunction`: the data: the chart, the arc, its height in the square, the
  lengths of the two legs and the height at which the arc is run in the end.
* `RibbonGraphB.ArcJunction.path`: the curves of the square from the chord to the standard path.
* `RibbonGraphB.ArcJunction.curve`, `RibbonGraphB.ArcJunction.frame`: the family.
* `RibbonGraphB.ArcJunction.bridge`, `RibbonGraphB.ArcJunction.bridgeFrame`: the bridge.
* `RibbonGraphB.ArcJunction.curve_bot`, `RibbonGraphB.ArcJunction.curve_top`,
  `RibbonGraphB.ArcJunction.curve_of_mem`: the curves of the family near the two bases, as
  spliced curves in the times of the legs, and in the middle.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- An arc that crosses the square of a chart along a chord, with the data of the junction of the
chord with the two legs of the arc outside the square: the arc `γ`, framed by `ν` on the front
side of the chart `K`, is the chord from the point `x₀` of the bottom base to the point `x₁` of
the top base, run at the height `Q` for the parameters between `lo` and `hi`. The height `H` has
positive derivative and is affine, with the slopes of `Q` at `lo` and `hi`, on the two ends of
size `room`. -/
structure ArcJunction where
  /-- The chart. -/
  K : ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The point of the bottom base at which the arc enters the square. -/
  x₀ : ℝ
  /-- The point of the top base at which the arc leaves the square. -/
  x₁ : ℝ
  /-- The curve of the arc. -/
  γ : ℝ → ℝ × ℝ × ℝ
  /-- The framing of the arc. -/
  ν : ℝ → ℝ × ℝ × ℝ
  /-- The height of the arc in the square. -/
  Q : ℝ → ℝ
  /-- The height at which the arc is run after the junction. -/
  H : ℝ → ℝ
  /-- The parameter at which the arc enters the square. -/
  lo : ℝ
  /-- The parameter at which the arc leaves the square. -/
  hi : ℝ
  /-- The length of the parameters of the leg below the square. -/
  botLen : ℝ
  /-- The length of the parameters of the leg above the square. -/
  topLen : ℝ
  /-- The size of the two ends of the arc on which the height `H` is prescribed. -/
  room : ℝ
  contDiff_K : ContDiff ℝ ∞ K
  injOn_K : InjOn K unitSquare
  immersion : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ K q)
  mem_openCube : ∀ q ∈ unitSquare, K q ∈ openCube
  x₀_mem : x₀ ∈ Ioo (0 : ℝ) 1
  x₁_mem : x₁ ∈ Ioo (0 : ℝ) 1
  contDiff_γ : ContDiff ℝ ∞ γ
  contDiff_ν : ContDiff ℝ ∞ ν
  contDiff_Q : ContDiff ℝ ∞ Q
  contDiff_H : ContDiff ℝ ∞ H
  lo_lt_hi : lo < hi
  Q_lo : Q lo = 0
  Q_hi : Q hi = 1
  deriv_Q_pos : ∀ v ∈ Icc lo hi, 0 < deriv Q v
  arc : ∀ v ∈ Icc lo hi, γ v = K (chord x₀ x₁ (Q v))
  front : ∀ v ∈ Icc lo hi, 0 < det3 (fderiv ℝ K (chord x₀ x₁ (Q v)) (1, 0))
    (fderiv ℝ K (chord x₀ x₁ (Q v)) (0, 1)) (ν v)
  botLen_pos : 0 < botLen
  topLen_pos : 0 < topLen
  deriv_H_pos : ∀ v, 0 < deriv H v
  room_pos : 0 < room
  H_bot : ∀ v, v ≤ lo + room → H v = deriv Q lo * (v - lo)
  H_top : ∀ v, hi - room ≤ v → H v = 1 - deriv Q hi * (hi - v)
  H_bot_le : deriv Q lo * room ≤ 1 / 3
  H_top_le : deriv Q hi * room ≤ 1 / 3
  room_le : 2 * room ≤ hi - lo

namespace ArcJunction

variable (J : ArcJunction)

/-- The speed at which the arc crosses the bottom base, in the time of the leg below. -/
def botSpeed : ℝ :=
  J.botLen * deriv J.Q J.lo

/-- The speed at which the arc crosses the top base, in the time of the leg above. -/
def topSpeed : ℝ :=
  J.topLen * deriv J.Q J.hi

/-- The arc in the time of the leg below the square. -/
def botArc (t : ℝ) : ℝ × ℝ × ℝ :=
  J.γ (J.lo + t * J.botLen)

/-- The framing of the arc in the time of the leg below the square. -/
def botFrame (t : ℝ) : ℝ × ℝ × ℝ :=
  J.ν (J.lo + t * J.botLen)

/-- The arc in the time of the leg above the square. -/
def topArc (t : ℝ) : ℝ × ℝ × ℝ :=
  J.γ (J.hi - t * J.topLen)

/-- The framing of the arc in the time of the leg above the square. -/
def topFrame (t : ℝ) : ℝ × ℝ × ℝ :=
  J.ν (J.hi - t * J.topLen)

/-- The curves of the square from the chord of the arc (`u = 0`) to the standard path between
the two points of the bases run at the height `H` (`u = 1`). -/
def path (u v : ℝ) : ℝ × ℝ :=
  (1 - u) • chord J.x₀ J.x₁ (J.Q v) + u • (chordCol J.x₀ J.x₁ (J.H v), J.H v)

/-- The weight of the curve of the chart in the junction of width `δ`: `0` up to the time `δ`
of the two legs and `1` from the time `2 * δ` of both on. -/
def blend (δ v : ℝ) : ℝ :=
  smoothStep δ (2 * δ) ((v - J.lo) / J.botLen) * smoothStep δ (2 * δ) ((J.hi - v) / J.topLen)

/-- The family of curves of the junction of width `δ`: the arc, spliced near the two bases with
the curve of the chart over the path number `smoothStep (1 / 2) 1 u`. -/
def curve (δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  J.γ z.2 + J.blend δ z.2 • (J.K (J.path (smoothStep (1 / 2) 1 z.1) z.2) - J.γ z.2)

/-- The framings of the family of curves of the junction: the framing of the arc, turned in the
first half of the time to the framing spliced with the normal vector of the chart. -/
def frame (δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  J.ν z.2 + (smoothStep 0 (1 / 2) z.1 * J.blend δ z.2) •
    (chartNormal J.K (J.path (smoothStep (1 / 2) 1 z.1) z.2) - J.ν z.2)

/-- The bridge of width `δ` between the two legs, in the height of the chart. -/
def bridge (δ η : ℝ) : ℝ × ℝ × ℝ :=
  J.K (chordCol J.x₀ J.x₁ η, η) +
    (1 - smoothStep δ (2 * δ) (η / J.botSpeed)) •
      (J.botArc (η / J.botSpeed) - J.K (J.x₀, η)) +
    (1 - smoothStep δ (2 * δ) ((1 - η) / J.topSpeed)) •
      (J.topArc ((1 - η) / J.topSpeed) - J.K (J.x₁, η))

/-- The framing of the bridge of width `δ` between the two legs. -/
def bridgeFrame (δ η : ℝ) : ℝ × ℝ × ℝ :=
  chartNormal J.K (chordCol J.x₀ J.x₁ η, η) +
    (1 - smoothStep δ (2 * δ) (η / J.botSpeed)) •
      (J.botFrame (η / J.botSpeed) - chartNormal J.K (J.x₀, η)) +
    (1 - smoothStep δ (2 * δ) ((1 - η) / J.topSpeed)) •
      (J.topFrame ((1 - η) / J.topSpeed) - chartNormal J.K (J.x₁, η))

/-! ### The heights -/

/-- The parameter `lo` at which the arc enters the square lies in `[lo, hi]`. -/
theorem lo_mem : J.lo ∈ Icc J.lo J.hi :=
  left_mem_Icc.2 J.lo_lt_hi.le

/-- The parameter `hi` at which the arc leaves the square lies in `[lo, hi]`. -/
theorem hi_mem : J.hi ∈ Icc J.lo J.hi :=
  right_mem_Icc.2 J.lo_lt_hi.le

/-- The height `H` vanishes at the parameter `lo`. -/
theorem H_lo : J.H J.lo = 0 := by
  rw [J.H_bot _ (by linarith [J.room_pos]), sub_self, mul_zero]

/-- The height `H` is `1` at the parameter `hi`. -/
theorem H_hi : J.H J.hi = 1 := by
  rw [J.H_top _ (by linarith [J.room_pos]), sub_self, mul_zero, sub_zero]

/-- The height `H` is strictly increasing. -/
theorem strictMono_H : StrictMono J.H :=
  strictMono_of_deriv_pos J.deriv_H_pos

/-- The height `Q` of the arc in the square is strictly increasing on `[lo, hi]`. -/
theorem strictMonoOn_Q : StrictMonoOn J.Q (Icc J.lo J.hi) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) J.contDiff_Q.continuous.continuousOn
    fun v hv => J.deriv_Q_pos v (interior_subset hv)

/-- The height `Q v` lies in `[0, 1]` for `v` in `[lo, hi]`. -/
theorem Q_mem {v : ℝ} (hv : v ∈ Icc J.lo J.hi) : J.Q v ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← J.Q_lo]
    exact J.strictMonoOn_Q.monotoneOn J.lo_mem hv hv.1
  · rw [← J.Q_hi]
    exact J.strictMonoOn_Q.monotoneOn hv J.hi_mem hv.2

/-- The height `H v` lies in `[0, 1]` for `v` in `[lo, hi]`. -/
theorem H_mem {v : ℝ} (hv : v ∈ Icc J.lo J.hi) : J.H v ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← J.H_lo]
    exact J.strictMono_H.monotone hv.1
  · rw [← J.H_hi]
    exact J.strictMono_H.monotone hv.2

/-! ### The paths of the square -/

/-- At `u = 0` the path `J.path u` is the chord of the arc, run at the height `Q`. -/
theorem path_zero (v : ℝ) : J.path 0 v = chord J.x₀ J.x₁ (J.Q v) := by
  simp [path]

/-- At `u = 1` the path `J.path u` is the standard path between the two points of the bases, run at
the height `H`. -/
theorem path_one (v : ℝ) : J.path 1 v = (chordCol J.x₀ J.x₁ (J.H v), J.H v) := by
  simp [path]

/-- The first coordinate of `J.path u v` is `(1 - u) * (x₀ + Q v * (x₁ - x₀)) + u * chordCol x₀ x₁
(H v)`. -/
theorem path_fst (u v : ℝ) : (J.path u v).1 =
    (1 - u) * (J.x₀ + J.Q v * (J.x₁ - J.x₀)) + u * chordCol J.x₀ J.x₁ (J.H v) := by
  simp [path, chord]

/-- The second coordinate of `J.path u v` is `(1 - u) * Q v + u * H v`. -/
theorem path_snd (u v : ℝ) : (J.path u v).2 = (1 - u) * J.Q v + u * J.H v := by
  simp [path, chord]

/-- Every path `J.path u` is at the point `(x₀, 0)` of the bottom base at the parameter `lo`. -/
theorem path_lo (u : ℝ) : J.path u J.lo = (J.x₀, 0) := by
  ext
  · rw [path_fst, J.Q_lo, J.H_lo, chordCol_of_le (by norm_num)]
    ring
  · rw [path_snd, J.Q_lo, J.H_lo]
    ring

/-- Every path `J.path u` is at the point `(x₁, 1)` of the top base at the parameter `hi`. -/
theorem path_hi (u : ℝ) : J.path u J.hi = (J.x₁, 1) := by
  ext
  · rw [path_fst, J.Q_hi, J.H_hi, chordCol_of_ge (by norm_num)]
    ring
  · rw [path_snd, J.Q_hi, J.H_hi]
    ring

/-- The point `J.path u v` depends smoothly on the pair `(u, v)`. -/
theorem contDiff_path : ContDiff ℝ ∞ fun z : ℝ × ℝ => J.path z.1 z.2 := by
  have hQ : ContDiff ℝ ∞ fun z : ℝ × ℝ => J.Q z.2 := J.contDiff_Q.comp contDiff_snd
  have hH : ContDiff ℝ ∞ fun z : ℝ × ℝ => J.H z.2 := J.contDiff_H.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ => chord J.x₀ J.x₁ (J.Q z.2) :=
    (contDiff_const.add (hQ.mul contDiff_const)).prodMk hQ
  have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((chordCol J.x₀ J.x₁ (J.H z.2), J.H z.2) : ℝ × ℝ) :=
    ((contDiff_chordCol _ _).comp hH).prodMk hH
  exact ((contDiff_const.sub contDiff_fst).smul hc).add (contDiff_fst.smul hs)

/-- Each path `J.path u` is smooth. -/
theorem contDiff_path_right (u : ℝ) : ContDiff ℝ ∞ (J.path u) :=
  J.contDiff_path.comp (contDiff_const.prodMk contDiff_id)

/-- The curve `v ↦ K (J.path u v)` of the chart over each path is smooth. -/
theorem contDiff_K_path (u : ℝ) : ContDiff ℝ ∞ fun v => J.K (J.path u v) :=
  J.contDiff_K.comp (J.contDiff_path_right u)

/-- The chart over every path passes through the point at which the arc enters the square. -/
theorem K_path_lo (u : ℝ) : J.K (J.path u J.lo) = J.γ J.lo := by
  rw [J.arc _ J.lo_mem, ← J.path_zero, path_lo, path_lo]

/-- The chart over every path passes through the point at which the arc leaves the square. -/
theorem K_path_hi (u : ℝ) : J.K (J.path u J.hi) = J.γ J.hi := by
  rw [J.arc _ J.hi_mem, ← J.path_zero, path_hi, path_hi]

/-- The arc in the time of the leg below the square is smooth. -/
theorem contDiff_botArc : ContDiff ℝ ∞ J.botArc :=
  J.contDiff_γ.comp (contDiff_const.add (contDiff_id.mul contDiff_const))

/-- The arc in the time of the leg above the square is smooth. -/
theorem contDiff_topArc : ContDiff ℝ ∞ J.topArc :=
  J.contDiff_γ.comp (contDiff_const.sub (contDiff_id.mul contDiff_const))

/-- The paths at the times `u ∈ [0, 1]` stay in the unit square along the arc. -/
theorem path_mem_unitSquare {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc J.lo J.hi) :
    J.path u v ∈ unitSquare := by
  obtain ⟨hQ0, hQ1⟩ := J.Q_mem hv
  obtain ⟨hH0, hH1⟩ := J.H_mem hv
  obtain ⟨h00, h01⟩ := J.x₀_mem
  obtain ⟨h10, h11⟩ := J.x₁_mem
  have hs0 := smoothStep_nonneg (1 / 3) (2 / 3) (J.H v)
  have hs1 := smoothStep_le_one (1 / 3) (2 / 3) (J.H v)
  have ha0 : 0 ≤ J.x₀ + J.Q v * (J.x₁ - J.x₀) := by nlinarith
  have ha1 : J.x₀ + J.Q v * (J.x₁ - J.x₀) ≤ 1 := by nlinarith
  have hb0 : 0 ≤ chordCol J.x₀ J.x₁ (J.H v) := by
    unfold chordCol
    nlinarith
  have hb1 : chordCol J.x₀ J.x₁ (J.H v) ≤ 1 := by
    unfold chordCol
    nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [path_fst]
    nlinarith [hu.1, hu.2]
  · rw [path_fst]
    nlinarith [hu.1, hu.2]
  · rw [path_snd]
    nlinarith [hu.1, hu.2]
  · rw [path_snd]
    nlinarith [hu.1, hu.2]

/-- The height of the paths at the times `u ∈ [0, 1]` increases along the arc. -/
theorem strictMonoOn_path_snd {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun v => (J.path u v).2) (Icc J.lo J.hi) := by
  intro v hv v' hv' h
  have h1 := J.strictMonoOn_Q hv hv' h
  have h2 := J.strictMono_H h
  have h3 := le_mean hu.1 hu.2 (min_le_left (J.Q v' - J.Q v) (J.H v' - J.H v))
    (min_le_right (J.Q v' - J.Q v) (J.H v' - J.H v))
  have h4 : 0 < min (J.Q v' - J.Q v) (J.H v' - J.H v) := lt_min (by linarith) (by linarith)
  simp only [path_snd]
  linarith

/-- For `u` in `[0, 1]`, the height of the path `J.path u` has positive derivative at the parameters
of `[lo, hi]`. -/
theorem deriv_path_snd_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {v : ℝ} (hv : v ∈ Icc J.lo J.hi) :
    0 < deriv (fun v => (J.path u v).2) v := by
  have e : (fun v => (J.path u v).2) = fun v => (1 - u) * J.Q v + u * J.H v :=
    funext (J.path_snd u)
  have hQ : HasDerivAt J.Q (deriv J.Q v) v :=
    (J.contDiff_Q.differentiable (by simp) v).hasDerivAt
  have hH : HasDerivAt J.H (deriv J.H v) v :=
    (J.contDiff_H.differentiable (by simp) v).hasDerivAt
  have hd : HasDerivAt (fun v => (1 - u) * J.Q v + u * J.H v)
      ((1 - u) * deriv J.Q v + u * deriv J.H v) v := (hQ.const_mul (1 - u)).add (hH.const_mul u)
  rw [e, hd.deriv]
  exact (lt_min (J.deriv_Q_pos v hv) (J.deriv_H_pos v)).trans_le
    (le_mean hu.1 hu.2 (min_le_left _ _) (min_le_right _ _))

/-! ### The weight -/

/-- The weight `J.blend δ v` is nonnegative. -/
theorem blend_nonneg (δ v : ℝ) : 0 ≤ J.blend δ v :=
  mul_nonneg (smoothStep_nonneg _ _ _) (smoothStep_nonneg _ _ _)

/-- The weight `J.blend δ v` is at most `1`. -/
theorem blend_le_one (δ v : ℝ) : J.blend δ v ≤ 1 :=
  mul_le_one₀ (smoothStep_le_one _ _ _) (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _)

/-- For `δ > 0`, the weight `J.blend δ v` vanishes when `v ≤ lo + δ * botLen`. -/
theorem blend_of_le {δ v : ℝ} (hδ : 0 < δ) (h : v ≤ J.lo + δ * J.botLen) : J.blend δ v = 0 := by
  rw [blend, smoothStep_of_le (by linarith) ((div_le_iff₀ J.botLen_pos).2 (by linarith)),
    zero_mul]

/-- For `δ > 0`, the weight `J.blend δ v` vanishes when `hi - δ * topLen ≤ v`. -/
theorem blend_of_ge {δ v : ℝ} (hδ : 0 < δ) (h : J.hi - δ * J.topLen ≤ v) : J.blend δ v = 0 := by
  rw [blend, smoothStep_of_le (a := δ) (by linarith)
    ((div_le_iff₀ J.topLen_pos).2 (by linarith) : (J.hi - v) / J.topLen ≤ δ), mul_zero]

/-- For `δ > 0`, the weight `J.blend δ v` is `1` when `lo + 2 * δ * botLen ≤ v` and `v ≤ hi - 2 * δ
* topLen`. -/
theorem blend_of_mem {δ v : ℝ} (hδ : 0 < δ) (h₁ : J.lo + 2 * δ * J.botLen ≤ v)
    (h₂ : v ≤ J.hi - 2 * δ * J.topLen) : J.blend δ v = 1 := by
  rw [blend, smoothStep_of_ge (by linarith) ((le_div_iff₀ J.botLen_pos).2 (by linarith)),
    smoothStep_of_ge (by linarith) ((le_div_iff₀ J.topLen_pos).2 (by linarith)), one_mul]

/-- For `δ > 0`, at the time `t` of the leg below with `lo + t * botLen ≤ hi - 2 * δ * topLen`, the
weight `J.blend δ` is `smoothStep δ (2 * δ) t`. -/
theorem blend_bot {δ t : ℝ} (hδ : 0 < δ) (h : J.lo + t * J.botLen ≤ J.hi - 2 * δ * J.topLen) :
    J.blend δ (J.lo + t * J.botLen) = smoothStep δ (2 * δ) t := by
  rw [blend, smoothStep_of_ge (b := 2 * δ) (by linarith)
    ((le_div_iff₀ J.topLen_pos).2 (by linarith)), mul_one, add_sub_cancel_left,
    mul_div_cancel_right₀ _ J.botLen_pos.ne']

/-- For `δ > 0`, at the time `t` of the leg above with `lo + 2 * δ * botLen ≤ hi - t * topLen`, the
weight `J.blend δ` is `smoothStep δ (2 * δ) t`. -/
theorem blend_top {δ t : ℝ} (hδ : 0 < δ) (h : J.lo + 2 * δ * J.botLen ≤ J.hi - t * J.topLen) :
    J.blend δ (J.hi - t * J.topLen) = smoothStep δ (2 * δ) t := by
  rw [blend, smoothStep_of_ge (b := 2 * δ) (by linarith)
    ((le_div_iff₀ J.botLen_pos).2 (by linarith)), one_mul, sub_sub_cancel,
    mul_div_cancel_right₀ _ J.topLen_pos.ne']

/-! ### The family -/

/-- The weight `J.blend δ` is smooth. -/
theorem contDiff_blend (δ : ℝ) : ContDiff ℝ ∞ (J.blend δ) :=
  ((contDiff_smoothStep _ _).comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    ((contDiff_smoothStep _ _).comp ((contDiff_const.sub contDiff_id).div_const _))

/-- The point `J.path (smoothStep (1 / 2) 1 u) v` depends smoothly on the pair `(u, v)`. -/
theorem contDiff_path_step :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => J.path (smoothStep (1 / 2) 1 z.1) z.2 :=
  J.contDiff_path.comp (((contDiff_smoothStep _ _).comp contDiff_fst).prodMk contDiff_snd)

/-- The family of curves `J.curve δ` of the junction is smooth. -/
theorem contDiff_curve (δ : ℝ) : ContDiff ℝ ∞ (J.curve δ) :=
  (J.contDiff_γ.comp contDiff_snd).add (((J.contDiff_blend δ).comp contDiff_snd).smul
    ((J.contDiff_K.comp J.contDiff_path_step).sub (J.contDiff_γ.comp contDiff_snd)))

/-- The family of framings `J.frame δ` of the junction is smooth. -/
theorem contDiff_frame (δ : ℝ) : ContDiff ℝ ∞ (J.frame δ) :=
  (J.contDiff_ν.comp contDiff_snd).add
    ((((contDiff_smoothStep _ _).comp contDiff_fst).mul
      ((J.contDiff_blend δ).comp contDiff_snd)).smul
      (((contDiff_chartNormal J.contDiff_K).comp J.contDiff_path_step).sub
        (J.contDiff_ν.comp contDiff_snd)))

/-- At the time `0` the framing `J.frame δ` of the family is the framing `ν` of the arc. -/
theorem frame_zero (δ v : ℝ) : J.frame δ (0, v) = J.ν v := by
  simp only [frame]
  rw [smoothStep_of_le (by norm_num) le_rfl, zero_mul, zero_smul, add_zero]

/-- In the first half of the time the curve is the arc. -/
theorem curve_of_le_half {δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ 1 / 2) (v : ℝ) :
    J.curve δ (u, v) = J.γ v := by
  simp only [curve]
  rw [smoothStep_of_le (by norm_num) hu, path_zero]
  by_cases h₁ : v ≤ J.lo + δ * J.botLen
  · rw [J.blend_of_le hδ h₁, zero_smul, add_zero]
  by_cases h₂ : J.hi - δ * J.topLen ≤ v
  · rw [J.blend_of_ge hδ h₂, zero_smul, add_zero]
  have h3 := mul_pos hδ J.botLen_pos
  have h4 := mul_pos hδ J.topLen_pos
  rw [← J.arc v ⟨by linarith, by linarith⟩, sub_self, smul_zero, add_zero]

/-- Off the window nothing moves. -/
theorem curve_of_notMem {δ : ℝ} (hδ : 0 < δ) (u : ℝ) {v : ℝ}
    (hv : v ∉ Ioo (J.lo + δ * J.botLen) (J.hi - δ * J.topLen)) :
    J.curve δ (u, v) = J.γ v ∧ J.frame δ (u, v) = J.ν v := by
  have hb : J.blend δ v = 0 := by
    by_cases h₁ : v ≤ J.lo + δ * J.botLen
    · exact J.blend_of_le hδ h₁
    · exact J.blend_of_ge hδ (not_lt.1 fun h₂ => hv ⟨not_le.1 h₁, h₂⟩)
  simp only [curve, frame]
  rw [hb, zero_smul, add_zero, mul_zero, zero_smul, add_zero]
  exact ⟨rfl, rfl⟩

/-- In the middle the curve is the curve of the chart over the path. -/
theorem curve_of_mem {δ v : ℝ} (hδ : 0 < δ) (u : ℝ) (h₁ : J.lo + 2 * δ * J.botLen ≤ v)
    (h₂ : v ≤ J.hi - 2 * δ * J.topLen) :
    J.curve δ (u, v) = J.K (J.path (smoothStep (1 / 2) 1 u) v) := by
  simp only [curve]
  rw [J.blend_of_mem hδ h₁ h₂, one_smul, add_sub_cancel]

/-- For `δ > 0` and `u ≥ 1 / 2`, at the parameters `v` with `lo + 2 * δ * botLen ≤ v` and `v ≤ hi -
2 * δ * topLen` the framing `J.frame δ (u, v)` is the normal vector of the chart at the point of the
path number `smoothStep (1 / 2) 1 u`. -/
theorem frame_of_mem {δ u v : ℝ} (hδ : 0 < δ) (hu : 1 / 2 ≤ u)
    (h₁ : J.lo + 2 * δ * J.botLen ≤ v) (h₂ : v ≤ J.hi - 2 * δ * J.topLen) :
    J.frame δ (u, v) = chartNormal J.K (J.path (smoothStep (1 / 2) 1 u) v) := by
  simp only [frame]
  rw [J.blend_of_mem hδ h₁ h₂, smoothStep_of_ge (by norm_num) hu, one_mul, one_smul,
    add_sub_cancel]

/-- Near the bottom base the curve is the arc spliced with the curve of the chart, in the time of
the leg below. -/
theorem curve_bot {δ t : ℝ} (hδ : 0 < δ) (u : ℝ)
    (h : J.lo + t * J.botLen ≤ J.hi - 2 * δ * J.topLen) :
    J.curve δ (u, J.lo + t * J.botLen) = spliced δ J.botArc
      (fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.lo + t * J.botLen))) t := by
  simp only [curve, spliced, botArc]
  rw [J.blend_bot hδ h]

/-- For `δ > 0` and `u ≥ 1 / 2`, at the time `t` of the leg below with `lo + t * botLen ≤ hi - 2 * δ
* topLen`, the framing `J.frame δ` is the framing of the arc spliced, between the times `δ` and `2 *
δ`, with the normal vector of the chart along the path number `smoothStep (1 / 2) 1 u`. -/
theorem frame_bot {δ u t : ℝ} (hδ : 0 < δ) (hu : 1 / 2 ≤ u)
    (h : J.lo + t * J.botLen ≤ J.hi - 2 * δ * J.topLen) :
    J.frame δ (u, J.lo + t * J.botLen) = spliced δ J.botFrame
      (fun t => chartNormal J.K (J.path (smoothStep (1 / 2) 1 u) (J.lo + t * J.botLen))) t := by
  simp only [frame, spliced, botFrame]
  rw [J.blend_bot hδ h, smoothStep_of_ge (by norm_num) hu, one_mul]

/-- Near the top base the curve is the arc spliced with the curve of the chart, in the time of
the leg above. -/
theorem curve_top {δ t : ℝ} (hδ : 0 < δ) (u : ℝ)
    (h : J.lo + 2 * δ * J.botLen ≤ J.hi - t * J.topLen) :
    J.curve δ (u, J.hi - t * J.topLen) = spliced δ J.topArc
      (fun t => J.K (J.path (smoothStep (1 / 2) 1 u) (J.hi - t * J.topLen))) t := by
  simp only [curve, spliced, topArc]
  rw [J.blend_top hδ h]

/-- For `δ > 0` and `u ≥ 1 / 2`, at the time `t` of the leg above with `lo + 2 * δ * botLen ≤ hi - t
* topLen`, the framing `J.frame δ` is the framing of the arc spliced, between the times `δ` and `2 *
δ`, with the normal vector of the chart along the path number `smoothStep (1 / 2) 1 u`. -/
theorem frame_top {δ u t : ℝ} (hδ : 0 < δ) (hu : 1 / 2 ≤ u)
    (h : J.lo + 2 * δ * J.botLen ≤ J.hi - t * J.topLen) :
    J.frame δ (u, J.hi - t * J.topLen) = spliced δ J.topFrame
      (fun t => chartNormal J.K (J.path (smoothStep (1 / 2) 1 u) (J.hi - t * J.topLen))) t := by
  simp only [frame, spliced, topFrame]
  rw [J.blend_top hδ h, smoothStep_of_ge (by norm_num) hu, one_mul]

end ArcJunction

end RibbonGraphB

end
