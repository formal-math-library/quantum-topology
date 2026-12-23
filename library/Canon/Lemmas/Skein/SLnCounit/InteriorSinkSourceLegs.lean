/-
The legs of a source in the bent cube descend.
-/
import Canon.Lemmas.Skein.SLnCounit.DescendingCoupon
import Canon.Lemmas.Skein.SLnCounit.InteriorBends
import Canon.Lemmas.Skein.SLnCounit.InteriorPairPaths
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The legs of a source in the bent cube

Squashed, twisted and bent, the edges out of the source at `(1/2, 0)` are straight rays at the
vertex, under the angles of the legs of a spider, and from there on their height in the cube only
decreases: their slope is small where the twist turns, and the drop of the horseshoe is not flat
where the twist is over. As they do not meet, they are descending legs in the right half of the
cube, in the order of their numbers.

## Main definitions

* `Skein.SLnCounit.legWidth`, `Skein.SLnCounit.legPoint`: the edges in the plane.
* `Skein.SLnCounit.sourceLegs`: the legs and the square in the right half of the cube.

## Main results

* `Skein.SLnCounit.isDescending_sourceLegs`: they descend.
-/

open Set Real RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

variable (n : ℕ)

/-! ### The squashed edges -/

/-- The factor of the height of an edge at the distance `u` behind the source. -/
def legWidth (u : ℝ) : ℝ :=
  stretch n (1 / 2 + u) * WebPicture.fan u

/-- The profile of a fan is between `0` and `1` to the right. -/
theorem fan_mem {u : ℝ} (hu : 0 ≤ u) : WebPicture.fan u ∈ Icc (0 : ℝ) 1 := by
  have h0 := smoothTransition.nonneg (1 - u)
  have h1 := smoothTransition.le_one (1 - u)
  rw [WebPicture.fan]
  rcases le_or_gt u 1 with h | h
  · constructor <;> nlinarith
  · simp [smoothTransition.zero_of_nonpos (show 1 - u ≤ 0 by linarith)]

/-- Only the window of the right vertex is open to the right. -/
theorem window_left_eq_zero {u : ℝ} (hu : -(7 / 10) ≤ u) : window (-(1 / 2 + u) - 1 / 2) = 0 :=
  sub_eq_zero.2 (smoothStep_of_ge (by norm_num) (by nlinarith)).symm

/-- The factor in the windows. -/
theorem legWidth_eq {u : ℝ} (hu : -(7 / 10) ≤ u) : legWidth n u =
    window u * (u * nearScale n u) + (1 - window u) * (farScale * WebPicture.fan u) := by
  have h := (fanQuot_pos u).ne'
  rw [legWidth, stretch, window_left_eq_zero hu, show 1 / 2 + u - 1 / 2 = u by ring,
    ← mul_fanQuot u]
  field_simp
  ring

/-- Near the source the factor is linear. -/
theorem legWidth_near {u : ℝ} (hu : u ^ 2 ≤ squashScale) : legWidth n u = legScale n * u := by
  have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  have hw : window u = 1 := by
    rw [window, smoothStep_of_le (by norm_num) (by linarith), sub_zero]
  rw [legWidth_eq n (by nlinarith), hw, nearScale,
    slowStep_of_le squashScale_pos (sq_nonneg u) hu]
  ring

/-- Far from the source the factor is the scale. -/
theorem legWidth_far {u : ℝ} (hu : 1 ≤ u) : legWidth n u = farScale := by
  have hw : window u = 0 := sub_eq_zero.2 (smoothStep_of_ge (by norm_num) (by nlinarith)).symm
  rw [legWidth_eq n (by linarith), hw, WebPicture.fan,
    smoothTransition.zero_of_nonpos (show 1 - u ≤ 0 by linarith)]
  ring

/-- The factor is smooth. -/
theorem contDiff_legWidth : ContDiff ℝ ∞ (legWidth n) :=
  ((contDiff_stretch n).comp (contDiff_const.add contDiff_id)).mul
    (contDiff_const.sub ((contDiff_const.sub contDiff_id).mul
      ((smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id))))

/-- The factor is not negative and at most `1/4`. -/
theorem legWidth_mem (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) : legWidth n u ∈ Icc (0 : ℝ) (1 / 4) := by
  obtain ⟨h1, h2⟩ := stretch_mem n hn (1 / 2 + u)
  obtain ⟨h3, h4⟩ := fan_mem hu
  exact ⟨mul_nonneg h1.le h3, (mul_le_mul h2 h4 h3 (by norm_num)).trans_eq (mul_one _)⟩

/-- The factor is positive behind the source. -/
theorem legWidth_pos (hn : 0 < n) {u : ℝ} (hu : 0 < u) : 0 < legWidth n u := by
  rw [legWidth, ← mul_fanQuot u]
  exact mul_pos (stretch_mem n hn _).1 (mul_pos hu (fanQuot_pos u))

/-- The profile of a fan has a bounded slope. -/
theorem deriv_fan_mem {u : ℝ} (hu : 0 ≤ u) :
    ∃ d, |d| ≤ 1 + stepBound ∧ HasDerivAt WebPicture.fan d u := by
  have hst : smoothTransition = smoothStep 0 1 := funext fun x => by simp [smoothStep]
  have hS : HasDerivAt smoothTransition (deriv (smoothStep 0 1) (1 - u)) (1 - u) := by
    rw [hst]
    exact ((contDiff_smoothStep 0 1).differentiable (by simp) _).hasDerivAt
  have hd : HasDerivAt WebPicture.fan
      (smoothTransition (1 - u) + (1 - u) * deriv (smoothStep 0 1) (1 - u)) u :=
    ((((hasDerivAt_id u).const_sub 1).mul
      (hS.comp u ((hasDerivAt_id u).const_sub 1))).const_sub 1).congr_deriv (by simp; ring)
  refine ⟨_, ?_, hd⟩
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  · rcases lt_or_ge (1 - u) 0 with h | h
    · simp [deriv_smoothStep_of_lt zero_lt_one h, stepBound_spec.1.le]
    · rw [abs_mul, abs_of_nonneg h]
      refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ?_
      simpa using stepBound_spec.2 0 1 (1 - u) zero_lt_one

/-- The slope near a source is small. -/
theorem deriv_nearScale_mem (u : ℝ) :
    ∃ d, |d| ≤ 9 / 32 ∧ HasDerivAt (fun u => u * nearScale n u) d u := by
  have hS := hasDerivAt_slowStep (ε := squashScale) (x := u ^ 2)
    (by linarith [sq_nonneg u, squashScale_pos])
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have hd : HasDerivAt (fun u => u * nearScale n u) (nearScale n u +
      2 * (farScale - legScale n) * (u ^ 2 * deriv (slowStep squashScale) (u ^ 2))) u := by
    refine ((hasDerivAt_id u).mul ((((hS.comp (h := fun u : ℝ => u ^ 2) u hsq)).const_mul
      (farScale - legScale n)).const_add (legScale n))).congr_deriv ?_
    rw [hS.deriv]
    simp [nearScale]
    ring
  refine ⟨_, ?_, hd⟩
  obtain ⟨hl0, hl1⟩ := legScale_mem n
  obtain ⟨hf0, hf1⟩ := farScale_mem
  have h0 := slowStep_nonneg squashScale (u ^ 2)
  have h1 := slowStep_le_one squashScale (u ^ 2)
  refine (abs_add_le _ _).trans ?_
  have ha : |nearScale n u| ≤ 1 / 4 := by
    rw [nearScale, abs_le]
    constructor <;> nlinarith
  have hb : |2 * (farScale - legScale n) * (u ^ 2 * deriv (slowStep squashScale) (u ^ 2))| ≤
      1 / 32 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans
      (abs_mul_deriv_slowStep_le squashScale_pos (sq_nonneg u))
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- **The factor is flat enough.** -/
theorem deriv_legWidth_mem {u : ℝ} (hu : 0 ≤ u) :
    ∃ d, |d| ≤ 5 / 8 ∧ HasDerivAt (legWidth n) d u := by
  obtain ⟨d₁, hd₁, h₁⟩ := deriv_nearScale_mem n u
  obtain ⟨d₂, hd₂, h₂⟩ := deriv_fan_mem hu
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have hW : HasDerivAt window (-(deriv (smoothStep (1 / 25) (9 / 100)) (u ^ 2) * (2 * u))) u :=
    ((((contDiff_smoothStep _ _).differentiable (by simp) _).hasDerivAt).comp u hsq).const_sub 1
  set w := -(deriv (smoothStep (1 / 25) (9 / 100)) (u ^ 2) * (2 * u))
  have hd : HasDerivAt (legWidth n) (w * (u * nearScale n u - farScale * WebPicture.fan u) +
      (window u * d₁ + (1 - window u) * (farScale * d₂))) u := by
    refine ((((hW.mul h₁).add ((hW.const_sub 1).mul (h₂.const_mul farScale)))).congr_of_eventuallyEq
      ?_).congr_deriv (by ring)
    exact Filter.eventually_of_mem (Ioi_mem_nhds (show -(7 / 10) < u by linarith))
      fun x hx => legWidth_eq n (le_of_lt hx)
  refine ⟨_, ?_, hd⟩
  obtain ⟨hf0, hf1⟩ := farScale_mem
  have hsb := stepBound_spec.1
  have hfar : farScale * (1 + stepBound) ≤ 1 / 100 := by
    rw [farScale]
    field_simp
    linarith
  have hW0 : 0 ≤ window u := by
    rw [window]
    linarith [smoothStep_le_one (1 / 25 : ℝ) (9 / 100) (u ^ 2)]
  have hW1 : window u ≤ 1 := by
    rw [window]
    linarith [smoothStep_nonneg (1 / 25 : ℝ) (9 / 100) (u ^ 2)]
  have h2 : |window u * d₁ + (1 - window u) * (farScale * d₂)| ≤ 9 / 32 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hW0, abs_of_nonneg (sub_nonneg.2 hW1),
      abs_of_pos hf0]
    have h3 : farScale * |d₂| ≤ 9 / 32 := by
      nlinarith [mul_le_mul_of_nonneg_left hd₂ hf0.le]
    nlinarith [mul_le_mul_of_nonneg_left hd₁ hW0,
      mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hW1)]
  have h1 : |w * (u * nearScale n u - farScale * WebPicture.fan u)| ≤ 6 / 25 := by
    rcases lt_or_ge (u ^ 2) (1 / 25) with h | h
    · rw [show w = 0 by simp only [w]; rw [deriv_smoothStep_of_lt (by norm_num) h]; ring]
      norm_num
    rcases lt_or_ge (9 / 100) (u ^ 2) with h' | h'
    · rw [show w = 0 by simp only [w]; rw [deriv_smoothStep_of_gt (by norm_num) h']; ring]
      norm_num
    have hu1 : u ≤ 3 / 10 := by nlinarith
    have hn : nearScale n u = farScale := by
      rw [nearScale, squashScale, slowStep_scaleBelow_of_ge (by norm_num) (by linarith)]
      ring
    obtain ⟨hF0, hF1⟩ := fan_mem hu
    have e : u * nearScale n u - farScale * WebPicture.fan u =
        farScale * (u - WebPicture.fan u) := by rw [hn]; ring
    have hS := stepBound_spec.2 (1 / 25) (9 / 100) (u ^ 2) (by norm_num)
    have hw : |w| ≤ 12 * stepBound := by
      rw [show w = -(deriv (smoothStep (1 / 25) (9 / 100)) (u ^ 2) * (2 * u)) from rfl, abs_neg,
        abs_mul, abs_of_nonneg (show 0 ≤ 2 * u by linarith)]
      refine (mul_le_mul hS (show 2 * u ≤ 3 / 5 by linarith) (by linarith)
        (div_nonneg hsb.le (by norm_num))).trans_eq ?_
      ring
    rw [e, abs_mul, abs_mul, abs_of_pos hf0]
    have hF : |u - WebPicture.fan u| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul hw (mul_le_mul_of_nonneg_left hF hf0.le)
      (mul_nonneg hf0.le (abs_nonneg _)) (by positivity : (0 : ℝ) ≤ 12 * stepBound)]
  exact (abs_add_le _ _).trans (by linarith)

/-! ### The twisted edges -/

/-- The point of the `i`-th squashed and twisted edge at the distance `u` behind the source. -/
def legPoint (i : Fin n) (u : ℝ) : ℝ × ℝ :=
  pairPath n true i (1 / 2 + u)

/-- A squashed and twisted edge in terms of its factor. -/
theorem legPoint_def (i : Fin n) (u : ℝ) :
    legPoint n i u = twistPlane 1 (1 / 2 + u, WebPicture.strandPos n i * legWidth n u) := by
  simp only [legPoint, pairPath, legWidth, if_true, add_sub_cancel_left, mul_left_comm]

/-- The angle of the twist on an edge. -/
def legTurn (i : Fin n) (u : ℝ) : ℝ :=
  π / 2 * (1 - slowStep twistScale (u ^ 2 + (WebPicture.strandPos n i * legWidth n u) ^ 2))

/-- A twisted edge in coordinates. -/
theorem legPoint_eq (i : Fin n) {u : ℝ} (hu : -(1 / 4) < u) :
    legPoint n i u = (1 / 2 + (u * cos (legTurn n i u) +
        WebPicture.strandPos n i * legWidth n u * sin (legTurn n i u)),
      -(u * sin (legTurn n i u)) +
        WebPicture.strandPos n i * legWidth n u * cos (legTurn n i u)) := by
  set t := WebPicture.strandPos n i * legWidth n u
  have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  have e : twistAt (-1 / 2) (1 * (π / 2)) (1 / 2 + u, t) = (1 / 2 + u, t) := by
    refine twistAt_of_ge ?_
    nlinarith [sq_nonneg t]
  rw [legPoint_def, twistPlane, e, twistAt, twistAngle, legTurn]
  rw [show 1 / 2 + u - 1 / 2 = u by ring,
    show -(1 * (π / 2)) * (1 - slowStep twistScale (u ^ 2 + t ^ 2)) =
      -(π / 2 * (1 - slowStep twistScale (u ^ 2 + t ^ 2))) by ring, cos_neg, sin_neg]
  exact Prod.ext (by ring) (by ring)

/-- The twist turns by an angle between `0` and a quarter turn. -/
theorem legTurn_mem (i : Fin n) (u : ℝ) : legTurn n i u ∈ Icc 0 (π / 2) := by
  have h0 := slowStep_nonneg twistScale (u ^ 2 + (WebPicture.strandPos n i * legWidth n u) ^ 2)
  have h1 := slowStep_le_one twistScale (u ^ 2 + (WebPicture.strandPos n i * legWidth n u) ^ 2)
  rw [legTurn]
  exact ⟨mul_nonneg (by positivity) (by linarith),
    mul_le_of_le_one_right (by positivity) (by linarith)⟩

/-- Beyond its disc the twist is over. -/
theorem legTurn_of_ge (i : Fin n) {u : ℝ}
    (h : squashScale ≤ u ^ 2 + (WebPicture.strandPos n i * legWidth n u) ^ 2) :
    legTurn n i u = 0 := by
  rw [legTurn, twistScale, slowStep_scaleBelow_of_ge squashScale_pos h, sub_self, mul_zero]

/-- The twisted edges stay to the right and near the axis. -/
theorem legPoint_mem (hn : 0 < n) (i : Fin n) {u : ℝ} (hu : 0 ≤ u) :
    2 / 5 < (legPoint n i u).1 ∧ |(legPoint n i u).2| ≤ 1 / 4 := by
  obtain ⟨hw0, hw1⟩ := legWidth_mem n hn hu
  have hp := abs_strandPos_le_one i
  set t := WebPicture.strandPos n i * legWidth n u with htdef
  have ht : |t| ≤ 1 / 4 := by
    rw [htdef, abs_mul, abs_of_nonneg hw0]
    exact (mul_le_of_le_one_left hw0 hp).trans hw1
  rw [legPoint_eq n i (by linarith)]
  rcases le_or_gt squashScale (u ^ 2 + t ^ 2) with h | h
  · rw [legTurn_of_ge n i h]
    simp only [cos_zero, sin_zero, mul_one, mul_zero, add_zero, neg_zero, zero_add]
    exact ⟨by linarith, ht⟩
  · have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
    have hx := sin_sq_add_cos_sq (legTurn n i u)
    set c := cos (legTurn n i u)
    set σ := sin (legTurn n i u)
    have e : (u * c + t * σ) ^ 2 + (-(u * σ) + t * c) ^ 2 = u ^ 2 + t ^ 2 := by
      linear_combination (u ^ 2 + t ^ 2) * hx
    constructor
    · nlinarith [sq_nonneg (-(u * σ) + t * c), sq_nonneg (u * c + t * σ + 1 / 10)]
    · refine abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (u * c + t * σ)]) (by norm_num)

/-- A twisted edge is smooth. -/
theorem contDiff_legPoint (i : Fin n) : ContDiff ℝ ∞ (legPoint n i) := by
  rw [funext (legPoint_def n i)]
  exact contDiff_twistPlane contDiff_const ((contDiff_const.add contDiff_id).prodMk
    (contDiff_const.mul (contDiff_legWidth n)))

/-- The drop is not flat away from the vertex. -/
theorem deriv_flatDrop_eq_one {b : ℝ} (hb : 1 / 4 < b) (h : twistScale / 16 < (b - 1 / 2) ^ 2) :
    deriv flatDrop b = 1 := by
  have hev : flatDrop =ᶠ[𝓝 b] id := by
    have h1 : ∀ᶠ x in 𝓝 b, twistScale / 16 ≤ (x - 1 / 2) ^ 2 :=
      ((continuous_id.sub continuous_const).pow 2).continuousAt.preimage_mem_nhds (Ici_mem_nhds h)
    filter_upwards [Ioi_mem_nhds hb, h1] with x hx hx'
    have e1 : flatPart (x - 1 / 2) = 0 := by
      rw [flatPart, flatScale, slowStep_scaleBelow_of_ge (div_pos twistScale_pos
        (show (0 : ℝ) < 16 by norm_num)) hx']
      ring
    rw [flatDrop, e1, flatPart_of_le (show 1 / 10 ≤ |-x - 1 / 2| by
        rw [abs_of_neg (by linarith [mem_Ioi.1 hx])]; linarith [mem_Ioi.1 hx]),
      bendSide_of_le (by norm_num) (by linarith [mem_Ioi.1 hx])]
    simp
  rw [hev.deriv_eq, deriv_id]

/-- The height in the cube of a twisted edge. -/
def legHeight (i : Fin n) (u : ℝ) : ℝ :=
  ((bend flatProfile 0 (legPoint n i u)).2 + 5 / 2) / 3

/-- **The edges descend.** -/
theorem deriv_legHeight_neg (hn : 0 < n) (i : Fin n) {u : ℝ} (hu : 0 ≤ u) :
    deriv (legHeight n i) u < 0 := by
  set p := WebPicture.strandPos n i with hpdef
  obtain ⟨hp0, hp1⟩ := abs_le.1 (abs_strandPos_le_one i)
  obtain ⟨D, hD, hWd⟩ := deriv_legWidth_mem n hu
  set t := p * legWidth n u with htdef
  set a := p * D with hadef
  set x := u ^ 2 + t ^ 2 with hxdef
  set S₁ := deriv (slowStep twistScale) x with hS₁
  set ψ := legTurn n i u with hψdef
  set ψ' := -(π / 2 * (S₁ * (2 * u + 2 * t * a))) with hψ'def
  have hψ : HasDerivAt (legTurn n i) ψ' u := by
    have hx : HasDerivAt (fun u => u ^ 2 + (p * legWidth n u) ^ 2) (2 * u + 2 * t * a) u :=
      (((hasDerivAt_id u).pow 2).add ((hWd.const_mul p).pow 2)).congr_deriv (by
        simp [htdef, hadef])
    have hS : HasDerivAt (slowStep twistScale) S₁ x :=
      (hasDerivAt_slowStep (by nlinarith [twistScale_pos])).differentiableAt.hasDerivAt
    exact (((hS.comp u hx).const_sub 1).const_mul (π / 2)).congr_deriv (by
      simp [hψ'def])
  have hB : HasDerivAt (fun u => 1 / 2 + (u * cos (legTurn n i u) +
      p * legWidth n u * sin (legTurn n i u)))
      (cos ψ + a * sin ψ + ψ' * (-(u * sin ψ) + t * cos ψ)) u :=
    ((((hasDerivAt_id u).mul hψ.cos).add ((hWd.const_mul p).mul hψ.sin)).const_add _).congr_deriv
      (by simp [hψdef, htdef, hadef]; ring)
  have hT : HasDerivAt (fun u => -(u * sin (legTurn n i u)) +
      p * legWidth n u * cos (legTurn n i u))
      (-sin ψ + a * cos ψ + ψ' * (-(u * cos ψ) - t * sin ψ)) u :=
    ((((hasDerivAt_id u).mul hψ.sin).neg).add ((hWd.const_mul p).mul hψ.cos)).congr_deriv
      (by simp [hψdef, htdef, hadef]; ring)
  set B := 1 / 2 + (u * cos ψ + t * sin ψ) with hBdef
  set d := deriv flatDrop B
  have hpt := legPoint_eq n i (show -(1 / 4) < u by linarith)
  have hB25 : 2 / 5 < B := by
    have := (legPoint_mem n hn i hu).1
    rw [hpt] at this
    exact this
  have hd : HasDerivAt flatProfile.drop d B :=
    (flatProfile.contDiff_drop.differentiable (by simp) B).hasDerivAt
  have hZ : HasDerivAt (legHeight n i) (((-sin ψ + a * cos ψ + ψ' * (-(u * cos ψ) - t * sin ψ)) -
      d * (cos ψ + a * sin ψ + ψ' * (-(u * sin ψ) + t * cos ψ))) / 3) u := by
    refine (((hT.sub (hd.comp u hB)).add_const (5 / 2)).div_const 3).congr_of_eventuallyEq ?_
    refine Filter.eventually_of_mem (Ioi_mem_nhds (show -(1 / 4) < u by linarith)) fun w hw => ?_
    simp only [legHeight, bend, legPoint_eq n i (mem_Ioi.1 hw), sub_zero, one_mul, hpdef]
    rfl
  rw [hZ.deriv]
  refine div_neg_of_neg_of_pos ?_ (by norm_num)
  obtain ⟨hψ0, hψ1⟩ := legTurn_mem n i u
  rw [← hψdef] at hψ0 hψ1
  have hs0 : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [pi_pos])
  have hc0 : 0 ≤ cos ψ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hψ1⟩
  have hsc := sin_sq_add_cos_sq ψ
  have ha : |a| ≤ 5 / 8 := by
    rw [hadef, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_strandPos_le_one i)).trans hD
  obtain ⟨ha0, ha1⟩ := abs_le.1 ha
  -- the turning is slow
  have hKey : ∀ w, w ^ 2 ≤ x → |ψ' * w| ≤ 1 / 8 := fun w hw => by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have h1 : (u + t * a) ^ 2 ≤ x * (25 / 16) := by
      nlinarith only [sq_nonneg (u * a - t), hxdef, mul_nonneg (show 0 ≤ x by positivity)
        (show 0 ≤ 9 / 16 - a ^ 2 by nlinarith only [ha0, ha1])]
    have h2 : (x * S₁) ^ 2 ≤ (1 / 32) ^ 2 :=
      sq_le_sq' (abs_le.1 (abs_mul_deriv_slowStep_le twistScale_pos (by positivity))).1
        (abs_le.1 (abs_mul_deriv_slowStep_le twistScale_pos (by positivity))).2
    have h3 : π ^ 2 ≤ 10 := by nlinarith only [pi_lt_d2, pi_pos]
    calc (ψ' * w) ^ 2 = π ^ 2 * S₁ ^ 2 * ((u + t * a) ^ 2 * w ^ 2) := by rw [hψ'def]; ring
      _ ≤ π ^ 2 * S₁ ^ 2 * (x * (25 / 16) * x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 hw (sq_nonneg _) (by positivity))
            (by positivity)
      _ = π ^ 2 * (x * S₁) ^ 2 * (25 / 16) := by ring
      _ ≤ 10 * (1 / 32) ^ 2 * (25 / 16) := by gcongr
      _ ≤ (1 / 8) ^ 2 := by norm_num
  have hK1 := abs_le.1 (hKey (-(u * cos ψ) - t * sin ψ) (by
    nlinarith only [hsc, hxdef, sq_nonneg (-(u * sin ψ) + t * cos ψ)]))
  have hK2 := abs_le.1 (hKey (-(u * sin ψ) + t * cos ψ) (by
    nlinarith only [hsc, hxdef, sq_nonneg (u * cos ψ + t * sin ψ)]))
  -- where the twist is active the edge is straight
  have hnear : x < squashScale → a = p * legScale n ∧ t = p * legScale n * u := fun h => by
    have hu2 : u ^ 2 < squashScale := lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg t)) h
    refine ⟨?_, by rw [htdef, legWidth_near n hu2.le]; ring⟩
    have h0 : ∀ᶠ w in 𝓝 u, w ^ 2 ≤ squashScale :=
      (continuous_pow 2).continuousAt.preimage_mem_nhds (Iic_mem_nhds hu2)
    have hev : ∀ᶠ w in 𝓝 u, legWidth n w = legScale n * w :=
      h0.mono fun w hw => legWidth_near n hw
    have := hWd.unique (((hasDerivAt_id u).const_mul (legScale n)).congr_of_eventuallyEq hev)
    rw [hadef, this, mul_one]
  obtain ⟨hl0, hl1⟩ := legScale_mem n
  have hm : |p * legScale n| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hl0]
    exact (mul_le_of_le_one_left hl0 (abs_strandPos_le_one i)).trans hl1.le
  rcases le_or_gt (cos ψ) (sin ψ) with hcase | hcase
  · have hx : x < squashScale := not_le.1 fun h => by
      rw [hψdef, legTurn_of_ge n i h] at hcase
      simp at hcase
      linarith
    obtain ⟨ea, -⟩ := hnear hx
    rw [← ea] at hm
    obtain ⟨hm0, hm1⟩ := abs_le.1 hm
    obtain ⟨hd0, hd1⟩ := (deriv_flatDrop B).2.1 (by linarith)
    have hs : 7 / 10 ≤ sin ψ := by
      nlinarith only [hsc, hs0, mul_self_le_mul_self hc0 hcase]
    have e1 : a * cos ψ ≤ 1 / 4 * cos ψ := mul_le_mul_of_nonneg_right hm1 hc0
    have e2 : -(1 / 4) * sin ψ ≤ a * sin ψ := mul_le_mul_of_nonneg_right hm0 hs0
    have e3 : d * (-(1 / 4) * sin ψ - 1 / 8) ≤
        d * (cos ψ + a * sin ψ + ψ' * (-(u * sin ψ) + t * cos ψ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hd0
    have e4 : d * (1 / 4 * sin ψ + 1 / 8) ≤ 17 / 16 * (1 / 4 * sin ψ + 1 / 8) :=
      mul_le_mul_of_nonneg_right hd1 (by linarith)
    linarith
  · have hd1 : d = 1 := by
      refine deriv_flatDrop_eq_one (by linarith) ?_
      rw [show B - 1 / 2 = u * cos ψ + t * sin ψ by rw [hBdef]; ring]
      have hT4 : twistScale < squashScale := scaleBelow_lt squashScale_pos
      rcases le_or_gt squashScale (u ^ 2) with h | h
      · have h' : squashScale ≤ x := h.trans (le_add_of_nonneg_right (sq_nonneg t))
        rw [hψdef, legTurn_of_ge n i h']
        simp only [cos_zero, sin_zero, mul_one, mul_zero, add_zero]
        linarith [twistScale_pos]
      · have ht : t = p * legScale n * u := by
          rw [htdef, legWidth_near n h.le]
          ring
        obtain ⟨hm0, hm1⟩ := abs_le.1 hm
        have hx : twistScale < x := not_le.1 fun h => by
          rw [hψdef, legTurn, show u ^ 2 + (WebPicture.strandPos n i * legWidth n u) ^ 2 = x from
            rfl, slowStep_of_le twistScale_pos (by positivity) h] at hcase
          simp at hcase
          linarith
        have hu2 : x ≤ 17 / 16 * u ^ 2 := by
          rw [hxdef, ht, mul_pow]
          nlinarith only [mul_nonneg (sq_nonneg u)
            (show 0 ≤ 1 / 16 - (p * legScale n) ^ 2 by nlinarith only [hm0, hm1])]
        have hc : 1 / 2 ≤ cos ψ ^ 2 := by
          nlinarith only [hsc, mul_self_le_mul_self hs0 hcase.le]
        have h1 : u * (3 / 4 * cos ψ) ≤ u * cos ψ + t * sin ψ := by
          rw [ht]
          nlinarith only [
            mul_nonneg hu (mul_nonneg hs0 (show 0 ≤ 1 / 4 + p * legScale n by linarith)),
            mul_nonneg hu (show 0 ≤ cos ψ - sin ψ by linarith)]
        have h2 : (u * (3 / 4 * cos ψ)) ^ 2 ≤ (u * cos ψ + t * sin ψ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg u), twistScale_pos, h2, hu2, hx]
    rw [hd1]
    have h1 : 1 ≤ sin ψ + cos ψ := by nlinarith only [hsc, hs0, hc0, mul_nonneg hs0 hc0]
    have e1 : a * cos ψ ≤ 5 / 8 * cos ψ := mul_le_mul_of_nonneg_right ha1 hc0
    have e2 : -(5 / 8) * sin ψ ≤ a * sin ψ := mul_le_mul_of_nonneg_right ha0 hs0
    linarith

/-! ### The descending legs -/

/-- **An edge is straight at the vertex**, under the angle of the leg of a spider. -/
theorem legPoint_straight (i : Fin n) {u : ℝ} (hu : 2 * u ^ 2 ≤ twistScale) :
    legPoint n i u = (1 / 2 + u * (spiderSlope n i / 2), -u) := by
  have h := pairPath_ray n true i hu
  simp only [if_true, pairIndex, pairCentre] at h
  rw [legPoint, h, mul_comm u]

/-- Far from the vertex an edge is horizontal. -/
theorem legPoint_far (i : Fin n) {u : ℝ} (hu : 1 ≤ u) :
    legPoint n i u = (1 / 2 + u, farPos n i) := by
  have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  have hw : WebPicture.strandPos n i * legWidth n u = farPos n i := by
    rw [legWidth_far n hu, farPos, mul_comm]
  rw [legPoint_eq n i (by linarith), legTurn_of_ge n i (by nlinarith), hw]
  simp

/-- The parameter of a leg, from the bottom of the cube to the square. -/
def sourceLegTime (ε : ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  (1 - s) * (2 + farPos n i) + s * (2 * ε)

/-- **The legs and the square in the right half of the cube.** -/
def sourceLegs (ε : ℝ) : PlanarCurves (descGraph n false) where
  curve i s := (8 / 9 * (bend flatProfile 0 (legPoint n i (sourceLegTime n ε i s))).1,
    legHeight n i (sourceLegTime n ε i s))
  across _ q := 8 / 9 * ((1 + ε * (q.2 - 2) / 4) * bendSide 1 (1 / 2 + ε * (q.1 - 1 / 2)))
  low _ := (2 - 2 * ε) / 3
  high _ := ε / 3

/-- Curves that rise over the same interval and do not meet keep their order at every height. -/
theorem fst_lt_of_forall_ne {f g : ℝ → ℝ × ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hf' : StrictMonoOn (fun s => (f s).2) (Icc 0 1))
    (hg' : StrictMonoOn (fun s => (g s).2) (Icc 0 1)) (h0 : (f 0).2 = (g 0).2)
    (h1 : (f 1).2 = (g 1).2) (hlt : (f 0).1 < (g 0).1)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, f s ≠ g s') {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (he : (f s).2 = (g s').2) :
    (f s).1 < (g s').1 := by
  set F : ℝ × ℝ → (ℝ × ℝ) × ℝ × ℝ := fun z => (f z.1, g z.2)
  have hF : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1) :=
    (hf.comp continuousOn_fst fun z hz => hz.1).prodMk
      (hg.comp continuousOn_snd fun z hz => hz.2)
  have hclosed : ∀ T : Set ((ℝ × ℝ) × ℝ × ℝ), IsClosed T →
      IsClosed (Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ F ⁻¹' T)) := fun T hT =>
    (((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hF.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hT)
        inter_subset_left).image continuous_fst).isClosed
  have c11 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.1 := continuous_fst.fst
  have c12 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.2 := continuous_fst.snd
  have c21 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => z.2.1 := continuous_snd.fst
  have c22 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => z.2.2 := continuous_snd.snd
  set U := Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
    F ⁻¹' ({z | z.1.2 = z.2.2} ∩ {z | z.1.1 ≤ z.2.1}))
  set V := Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
    F ⁻¹' ({z | z.1.2 = z.2.2} ∩ {z | z.2.1 ≤ z.1.1}))
  have hU : IsClosed U := hclosed _ ((isClosed_eq c12 c22).inter (isClosed_le c11 c21))
  have hV : IsClosed V := hclosed _ ((isClosed_eq c12 c22).inter (isClosed_le c21 c11))
  have hcover : Icc (0 : ℝ) 1 ⊆ U ∪ V := fun w hw => by
    have e1 : (g 0).2 ≤ (f w).2 := h0 ▸ hf'.monotoneOn (left_mem_Icc.2 zero_le_one) hw hw.1
    have e2 : (f w).2 ≤ (g 1).2 := h1 ▸ hf'.monotoneOn hw (right_mem_Icc.2 zero_le_one) hw.2
    obtain ⟨w', hw', e⟩ := intermediate_value_Icc zero_le_one
      (continuous_snd.comp_continuousOn hg) ⟨e1, e2⟩
    rcases le_total (f w).1 (g w').1 with h | h
    · exact Or.inl ⟨(w, w'), ⟨⟨hw, hw'⟩, e.symm, h⟩, rfl⟩
    · exact Or.inr ⟨(w, w'), ⟨⟨hw, hw'⟩, e.symm, h⟩, rfl⟩
  by_contra hcon
  obtain ⟨w, hw, ⟨⟨_, a⟩, ⟨⟨-, ha⟩, hae, hal⟩, rfl⟩, ⟨⟨_, b⟩, ⟨⟨-, hb⟩, hbe, hbl⟩, rfl⟩⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Icc U V hU hV hcover
      ⟨0, left_mem_Icc.2 zero_le_one, (0, 0), ⟨⟨left_mem_Icc.2 zero_le_one,
        left_mem_Icc.2 zero_le_one⟩, h0, hlt.le⟩, rfl⟩
      ⟨s, hs, (s, s'), ⟨⟨hs, hs'⟩, he, not_lt.1 hcon⟩, rfl⟩
  obtain rfl : a = b := hg'.injOn ha hb (hae.symm.trans hbe)
  exact hne _ hw a ha (Prod.ext (le_antisymm hal hbl) hae)

/-- **The edges out of the source descend to the square.** -/
theorem isDescending_sourceLegs (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ^ 2 ≤ flatScale) :
    IsDescending (sourceLegs n ε) fun i => 8 / 9 * (1 + farPos n i / 4) := by
  have hfs : flatScale < twistScale / 16 := scaleBelow_lt (div_pos twistScale_pos (by norm_num))
  have hε1 : ε < 1 / 10 := by nlinarith [twistScale_div_lt]
  have hT : ∀ i s, s ∈ Icc (0 : ℝ) 1 → 2 * ε ≤ sourceLegTime n ε i s := fun i s hs => by
    obtain ⟨h1, -⟩ := abs_le.1 (abs_farPos_le n i)
    rw [sourceLegTime]
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (show 0 ≤ 2 + farPos n i - 2 * ε by linarith)]
  have hTc : ∀ i, ContDiff ℝ ∞ (sourceLegTime n ε i) := fun i =>
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have hside : ContDiff ℝ ∞ (bendSide 1) := contDiff_bendSide 1
  have hpt : ∀ i, ContDiff ℝ ∞ fun s => legPoint n i (sourceLegTime n ε i s) := fun i =>
    (contDiff_legPoint n i).comp (hTc i)
  have hY : ∀ i, ContDiff ℝ ∞ fun s =>
      8 / 9 * (bend flatProfile 0 (legPoint n i (sourceLegTime n ε i s))).1 := fun i =>
    contDiff_const.mul ((contDiff_const.add ((hpt i).snd.div_const 4)).mul
      (flatProfile.contDiff_side.comp (hpt i).fst))
  have hH : ∀ i, ContDiff ℝ ∞ (legHeight n i) := fun i => by
    have h := contDiff_legPoint n i
    have hF := flatProfile.contDiff_drop
    exact (((contDiff_const.mul h.snd).sub (hF.comp h.fst)).add contDiff_const).div_const 3
  have hcurve : ∀ i, ContDiff ℝ ∞ ((sourceLegs n ε).curve i) := fun i =>
    (hY i).prodMk ((hH i).comp (hTc i))
  have hrise : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv ((sourceLegs n ε).curve i) s).2 := by
    intro i s hs
    have hd : HasDerivAt (fun s => sourceLegTime n ε i s) (-(2 + farPos n i) + 2 * ε) s :=
      ((((hasDerivAt_id s).const_sub 1).mul_const _).add
        ((hasDerivAt_id s).mul_const _)).congr_deriv (by simp)
    have hL : HasDerivAt (fun s => legHeight n i (sourceLegTime n ε i s))
        (deriv (legHeight n i) (sourceLegTime n ε i s) * (-(2 + farPos n i) + 2 * ε)) s :=
      ((hH i).differentiable (by simp) _).hasDerivAt.comp s hd
    have hc : HasDerivAt ((sourceLegs n ε).curve i) (_, _) s :=
      ((hY i).differentiable (by simp) s).hasDerivAt.prodMk hL
    rw [hc.deriv]
    obtain ⟨h1, -⟩ := abs_le.1 (abs_farPos_le n i)
    exact mul_pos_of_neg_of_neg (deriv_legHeight_neg n hn i (by linarith [hT i s hs]))
      (by linarith)
  have hmono : ∀ i, StrictMonoOn (fun s => ((sourceLegs n ε).curve i s).2) (Icc 0 1) := fun i => by
    have hd : ∀ s, HasDerivAt (fun s => ((sourceLegs n ε).curve i s).2)
        (deriv ((sourceLegs n ε).curve i) s).2 s := fun s =>
      ((hcurve i).differentiable (by simp) s).hasDerivAt.snd
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s).deriv]
    exact hrise i s (Ioo_subset_Icc_self hs)
  have hstart : ∀ i, (sourceLegs n ε).curve i 0 = (8 / 9 * (1 + farPos n i / 4), 0) := fun i => by
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_farPos_le n i)
    obtain ⟨e1, e2⟩ := flatProfile.of_one_le (1 / 2 + (2 + farPos n i)) (by linarith)
    simp only [sourceLegs, legHeight, sourceLegTime, sub_zero, one_mul, zero_mul, add_zero,
      legPoint_far n i (show 1 ≤ 2 + farPos n i by linarith), bend, e1, e2, mul_one]
    exact Prod.ext rfl (by ring)
  have hend : ∀ i, (sourceLegs n ε).curve i 1 =
      (8 / 9 * ((1 + -(2 * ε) / 4) * bendSide 1 (1 / 2 + ε * spiderSlope n i)),
        (2 - 2 * ε) / 3) := fun i => by
    obtain ⟨h1, h2⟩ := spiderSlope_mem n i
    have e : flatDrop (1 / 2 + 2 * ε * (spiderSlope n i / 2)) = 1 / 2 :=
      flatDrop_eq_half (Or.inl (by
        nlinarith [mul_nonneg (sq_nonneg ε) (show 0 ≤ 1 - spiderSlope n i ^ 2 by nlinarith)]))
    simp only [sourceLegs, legHeight, sourceLegTime, sub_self, zero_mul, one_mul, zero_add,
      legPoint_straight n i (show 2 * (2 * ε) ^ 2 ≤ twistScale by nlinarith),
      bend, flatProfile, sub_zero, e]
    exact Prod.ext (by ring_nf) (by ring)
  refine
    { contDiff := hcurve
      rises := hrise
      start := hstart
      vertical := fun i => ?_
      height := fun i => congrArg Prod.snd (hend i)
      below := fun i => ?_
      ordered := fun j l hjl s hs s' hs' he => ?_
      inside := fun i s hs => ?_
      contDiff_across := contDiff_const.mul ((contDiff_const.add ((contDiff_const.mul
        (contDiff_snd.sub contDiff_const)).div_const 4)).mul (hside.comp (contDiff_const.add
          (contDiff_const.mul (contDiff_fst.sub contDiff_const)))))
      across_increases := fun q hq => ?_
      across_mem := fun q hq => ?_
      low_pos := show 0 < (2 - 2 * ε) / 3 by linarith
      high_pos := show 0 < ε / 3 by positivity
      top_lt := show (2 - 2 * ε) / 3 + ε / 3 < 1 by linarith }
  · obtain ⟨h1, h2⟩ := abs_le.1 (abs_farPos_le n i)
    have h : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), 1 ≤ sourceLegTime n ε i s :=
      mem_nhdsWithin_of_mem_nhds ((hTc i).continuous.continuousAt.preimage_mem_nhds
        (Ici_mem_nhds (show 1 < sourceLegTime n ε i 0 by simp [sourceLegTime]; linarith)))
    filter_upwards [h] with s hs
    simp only [sourceLegs, legPoint_far n i hs, bend,
      (flatProfile.of_one_le (1 / 2 + sourceLegTime n ε i s) (by linarith)).1, mul_one]
  · obtain ⟨h1, h2⟩ := spiderSlope_mem n i
    have hm : StrictMonoOn (bendSide 1) (Icc (-1) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hside.continuous.continuousOn fun b hb => by
        rw [interior_Icc] at hb
        exact deriv_bendSide_pos (abs_lt.2 hb)
    rw [hend]
    simp only [sourceLegs]
    rw [show ε * ((0 : ℝ) - 2) / 4 = -(2 * ε) / 4 by ring]
    have hb : ∀ w ∈ Icc (-(1 / 2) : ℝ) (1 / 2), 1 / 2 + ε * w ∈ Icc (-1 : ℝ) 1 := fun w hw =>
      ⟨by nlinarith [hw.1, hw.2], by nlinarith [hw.1, hw.2]⟩
    have hA : 0 < 1 + -(2 * ε) / 4 := by linarith
    constructor
    · refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hm (hb _ ⟨by norm_num, by norm_num⟩)
        (hb _ ⟨by linarith, by linarith⟩) ?_) hA) (by norm_num)
      linarith [mul_lt_mul_of_pos_left (show (0 : ℝ) - 1 / 2 < spiderSlope n i by linarith) hε]
    · refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hm (hb _ ⟨by linarith, by linarith⟩)
        (hb _ ⟨by norm_num, by norm_num⟩) ?_) hA) (by norm_num)
      linarith [mul_lt_mul_of_pos_left (show spiderSlope n i < (1 : ℝ) - 1 / 2 by linarith) hε]
  · refine fst_lt_of_forall_ne (hcurve j).continuous.continuousOn
      (hcurve l).continuous.continuousOn (hmono j) (hmono l) ?_ ?_ ?_ ?_ hs hs' he
    · simp only [hstart]
    · simp only [hend]
    · simp only [hstart]
      linarith [strictMono_farPos n hjl]
    · intro a ha b hb hab
      obtain ⟨e1, e2⟩ := Prod.mk.inj hab
      simp only [legHeight] at e2
      have hu := hT j a ha
      have hu' := hT l b hb
      obtain ⟨-, hT1⟩ := legPoint_mem n hn j (show 0 ≤ sourceLegTime n ε j a by linarith)
      obtain ⟨-, hT2⟩ := legPoint_mem n hn l (show 0 ≤ sourceLegTime n ε l b by linarith)
      have e3 := (flatProfile.eq_of_bend_eq (p := legPoint n j (sourceLegTime n ε j a))
        (q := legPoint n l (sourceLegTime n ε l b)) ⟨le_rfl, zero_le_one⟩ (Or.inl zero_lt_one)
        (by linarith [(abs_le.1 hT1).1]) (by linarith [(abs_le.1 hT2).1])
        (Prod.ext (by linarith) (by linarith))).2.1 zero_lt_one
      obtain ⟨e4, e5⟩ := Prod.mk.inj (by
        simpa only [legPoint_def, untwistPlane_twistPlane] using congrArg (untwistPlane 1) e3)
      rw [show sourceLegTime n ε l b = sourceLegTime n ε j a by linarith] at e5
      exact hjl.ne ((strictMono_strandPos (n := n)).injective
        (mul_right_cancel₀ (legWidth_pos n hn (by linarith)).ne' e5))
  · obtain ⟨hB, hT'⟩ := legPoint_mem n hn i (show 0 ≤ sourceLegTime n ε i s by linarith [hT i s hs])
    obtain ⟨hT1, hT2⟩ := abs_le.1 hT'
    have h1 := flatProfile.side_pos _
      (show 0 < (legPoint n i (sourceLegTime n ε i s)).1 by linarith)
    have h2 := (abs_le.1 (flatProfile.abs_side_le (legPoint n i (sourceLegTime n ε i s)).1)).2
    simp only [sourceLegs, bend]
    constructor
    · exact mul_pos (by norm_num) (mul_pos (by linarith) h1)
    · nlinarith
  · have hd : HasDerivAt (fun x => (sourceLegs n ε).across 0 (x, q.2))
        (8 / 9 * ((1 + ε * (q.2 - 2) / 4) *
          (deriv (bendSide 1) (1 / 2 + ε * (q.1 - 1 / 2)) * (ε * 1)))) q.1 :=
      (((hside.differentiable (by simp) _).hasDerivAt.comp q.1
        ((((hasDerivAt_id q.1).sub_const (1 / 2)).const_mul ε).const_add (1 / 2))).const_mul
          (1 + ε * (q.2 - 2) / 4)).const_mul (8 / 9)
    have hq' : DifferentiableAt ℝ ((sourceLegs n ε).across 0) q := by
      have := hside.differentiable (by simp)
      simp only [sourceLegs]
      fun_prop
    have hf : HasDerivAt (fun x => (sourceLegs n ε).across 0 (x, q.2))
        (fderiv ℝ ((sourceLegs n ε).across 0) q (1, 0)) q.1 :=
      hq'.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    rw [hf.unique hd]
    have h1 := hq.1.1
    have h2 := hq.1.2
    have h3 := hq.2.1
    refine mul_pos (by norm_num) (mul_pos (by nlinarith) (mul_pos (deriv_bendSide_pos ?_)
      (by linarith)))
    rw [abs_lt]
    constructor <;> nlinarith
  · have h1 := hq.1.1
    have h2 := hq.2.1
    have h3 := hq.2.2
    have hb : 0 < 1 / 2 + ε * (q.1 - 1 / 2) := by nlinarith
    have hs := (abs_le.1 (flatProfile.abs_side_le (1 / 2 + ε * (q.1 - 1 / 2)))).2
    simp only [flatProfile] at hs
    have hsp := (bendSide_sign one_pos).2.1 _ hb
    simp only [sourceLegs]
    constructor
    · exact mul_pos (by norm_num) (mul_pos (by nlinarith) hsp)
    · have := mul_le_one₀ (show 1 + ε * (q.2 - 2) / 4 ≤ 1 by nlinarith) hsp.le hs
      linarith

end Skein.SLnCounit

end
