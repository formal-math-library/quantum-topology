/-
The curve of the turns of the model and the ratio along it.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelMap
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The ratio along the turns of the model

After the gains a turn has, at `W = v ^ 2 > 0`, a spread latitude which falls from `∞` to `0` and a
direction on the real line.  So the ratio that sends a turn to a straight strand is a function of
the latitude: smooth and positive while the angle stays within one turn, the cosine of the angle
near `0`, and `32 / 65` times the slope of the strand for large latitudes.  With this ratio the
straight strands are exactly the images of the turns.

The results hold for every bound `e` of the great circle for which the height decreases along the
turns, so for all small `e` by `SeibergWitten.TorsionSide.BallCut.exists_deriv_turnHeightSq_neg`.

## Main results

* `SeibergWitten.TorsionSide.BallCut.bijOn_turnImage_fst`: the latitudes of a turn.
* `SeibergWitten.TorsionSide.BallCut.contDiffAt_modelRatio`, `BallCut.modelRatio_pos`,
  `BallCut.modelRatio_of_lt`, `BallCut.exists_modelRatio_of_ge`: the ratio.
* `SeibergWitten.TorsionSide.BallCut.ofBall_aimPoint_eq_one_or_iff`: the turns go to the strands.
-/

open Set Filter Complex
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The first coordinate along a turn. -/
private def turnNorth (e W : ℝ) : ℝ :=
  (4 * turnSq e W * (turnSq e W - 1) + W) / (4 * turnSq e W * (1 + turnSq e W))

/-- The square of the second coordinate along a turn. -/
private def turnEastSq (e W : ℝ) : ℝ :=
  (8 * turnSq e W - W) * W / (16 * turnSq e W ^ 2 * (1 + turnSq e W))

/-- The distance from the axis of the poles along a turn. -/
private def turnPole (e W : ℝ) : ℝ :=
  √(turnEastSq e W + turnNorth e W ^ 2)

/-- The gain along a turn. -/
private def turnGain (e W : ℝ) : ℝ :=
  axisGain (turnNorth e W / turnPole e W)

/-- The latitude along a turn. -/
private def turnLat (e W : ℝ) : ℝ :=
  √(turnHeightSq e W) / turnPole e W

/-- The spread latitude along a turn. -/
private def turnLevel (e W : ℝ) : ℝ :=
  spread (turnGain e W) (turnLat e W)

/-- The size of the direction along a turn, after the gain. -/
private def turnSize (e W : ℝ) : ℝ :=
  (turnGain e W + 1) * (√(turnEastSq e W) / (turnPole e W + turnNorth e W))

variable {e W : ℝ}

private theorem turnSq_pos (hW : 0 ≤ W) : 0 < turnSq e W :=
  lt_of_lt_of_le (by norm_num) (turnSq_ge W hW).1

private theorem sub_pos' (hW : 0 ≤ W) : 0 < 8 * turnSq e W - W := by
  linarith [turnSq_pos (e := e) hW, (turnSq_ge (e := e) W hW).2]

private theorem turnNorth_nonneg (hW : 0 ≤ W) : 0 ≤ turnNorth e W := by
  have := turnSq_pos (e := e) hW
  exact div_nonneg (turnNum_nonneg hW) (by positivity)

private theorem turnEastSq_pos (hW : 0 < W) : 0 < turnEastSq e W := by
  have := turnSq_pos (e := e) hW.le
  exact div_pos (mul_pos (sub_pos' hW.le) hW) (by positivity)

private theorem turnHeightSq_pos (hW : 0 ≤ W) : 0 < turnHeightSq e W := by
  have := turnSq_pos (e := e) hW
  exact div_pos (pow_pos (sub_pos' hW) 2) (by positivity)

private theorem turn_sum (hW : 0 ≤ W) :
    turnEastSq e W + turnNorth e W ^ 2 = 1 - turnHeightSq e W := by
  have := turnSq_pos (e := e) hW
  rw [turnEastSq, turnNorth, turnHeightSq]
  field_simp
  ring

private theorem turnPole_pos (hW : 0 < W) : 0 < turnPole e W :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (turnEastSq_pos hW) (sq_nonneg _))

private theorem turnPole_sq (hW : 0 < W) :
    turnPole e W ^ 2 = turnEastSq e W + turnNorth e W ^ 2 :=
  Real.sq_sqrt (add_nonneg (turnEastSq_pos hW).le (sq_nonneg _))

private theorem turnNorth_le_turnPole (hW : 0 < W) : turnNorth e W / turnPole e W ≤ 1 := by
  rw [div_le_one (turnPole_pos hW)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith [turnEastSq_pos (e := e) hW]))

private theorem turnGain_mem (hW : 0 < W) : turnGain e W ∈ Icc 1 (33 / 32 : ℝ) :=
  axisGain_mem (turnNorth_le_turnPole hW)

private theorem turnLat_pos (hW : 0 < W) : 0 < turnLat e W :=
  div_pos (Real.sqrt_pos.2 (turnHeightSq_pos hW.le)) (turnPole_pos hW)

private theorem turnSize_pos (hW : 0 < W) : 0 < turnSize e W :=
  mul_pos (by linarith [(turnGain_mem (e := e) hW).1]) (div_pos
    (Real.sqrt_pos.2 (turnEastSq_pos hW))
    (add_pos_of_pos_of_nonneg (turnPole_pos hW) (turnNorth_nonneg hW.le)))

private theorem turnLevel_pos (hW : 0 < W) : 0 < turnLevel e W := by
  have h := strictMono_spread (g := turnGain e W) (by linarith [(turnGain_mem (e := e) hW).1])
    (by linarith [(turnGain_mem (e := e) hW).2]) (turnLat_pos (e := e) hW)
  rwa [show spread (turnGain e W) 0 = 0 from zero_mul _] at h

/-- A point of a turn, with latitude and direction. -/
private theorem turn_point {τ v : ℝ} (hτ : τ = 1 ∨ τ = -1) (hv : v ≠ 0) :
    let p : ℝ × ℂ := (τ * √(turnSq e (v ^ 2)), ((τ * (v / √(turnSq e (v ^ 2))) : ℝ) : ℂ))
    0 < poleDist (toBall p) + (toBall p).1.re ∧ gainMap (latLong (toBall p)) =
      (τ * turnLevel e (v ^ 2), ((τ * (v / |v|) * turnSize e (v ^ 2) : ℝ) : ℂ)) := by
  intro p
  set W := v ^ 2 with hWdef
  have hW : 0 < W := by positivity
  set D := turnSq e W with hDdef
  have hD : 0 < D := turnSq_pos hW.le
  have h8 : 0 < 8 * D - W := sub_pos' hW.le
  have hb : toBall p = (((turnNorth e W : ℝ) : ℂ) + ((τ * √(turnHeightSq e W) : ℝ) : ℂ) * I,
      ((τ * (v / |v|) * √(turnEastSq e W) : ℝ) : ℂ)) := by
    rw [toBall_turn hD hWdef.symm (by linarith [(turnSq_ge (e := e) W hW.le).2]) hτ]
    have hH : √(turnHeightSq e W) = √D * ((8 * D - W) / (4 * D * (1 + D))) := by
      rw [show turnHeightSq e W = (√D * ((8 * D - W) / (4 * D * (1 + D)))) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hD.le, turnHeightSq, ← hDdef]; field_simp; ring]
      exact Real.sqrt_sq (by positivity)
    have hE : √(turnEastSq e W) = √((8 * D - W) / (4 * D * (1 + D))) / 2 * (|v| / √D) := by
      rw [show turnEastSq e W =
          (√((8 * D - W) / (4 * D * (1 + D))) / 2 * (|v| / √D)) ^ 2 by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hD.le, sq_abs, Real.sq_sqrt (by positivity),
          ← hWdef, turnEastSq, ← hDdef]
        field_simp
        ring]
      exact Real.sqrt_sq (by positivity)
    rw [hH, hE, mul_assoc τ (√D)]
    refine Prod.ext rfl (congrArg Complex.ofReal ?_)
    have := abs_ne_zero.2 hv
    field_simp
  have hsq : (τ * (v / |v|)) ^ 2 = 1 := by
    rw [mul_pow, div_pow, sq_abs, div_self (pow_ne_zero 2 hv)]
    rcases hτ with rfl | rfl <;> norm_num
  have hη : ‖(toBall p).2‖ ^ 2 = turnEastSq e W := by
    rw [hb, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hsq, one_mul,
      Real.sq_sqrt (turnEastSq_pos hW).le]
  have hre : (toBall p).1.re = turnNorth e W := by simp [hb]
  have him : (toBall p).1.im = τ * √(turnHeightSq e W) := by simp [hb]
  have hpole : poleDist (toBall p) = turnPole e W := by rw [poleDist, hη, hre]; rfl
  have hden : 0 < turnPole e W + turnNorth e W :=
    add_pos_of_pos_of_nonneg (turnPole_pos hW) (turnNorth_nonneg hW.le)
  refine ⟨by rwa [hpole, hre], ?_⟩
  have hν : northShare ((turnPole e W + turnNorth e W)⁻¹ • (toBall p).2) =
      turnNorth e W / turnPole e W := by
    have := turnPole_pos (e := e) hW
    rw [northShare, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hη,
      show turnEastSq e W = turnPole e W ^ 2 - turnNorth e W ^ 2 by
        rw [turnPole_sq hW]; ring,
      show (turnPole e W + turnNorth e W)⁻¹ ^ 2 * (turnPole e W ^ 2 - turnNorth e W ^ 2) =
          (turnPole e W - turnNorth e W) / (turnPole e W + turnNorth e W) by field_simp; ring,
      one_sub_div hden.ne', one_add_div hden.ne', div_div_div_cancel_right₀ hden.ne',
      add_sub_sub_cancel, show turnPole e W + turnNorth e W + (turnPole e W - turnNorth e W) =
        2 * turnPole e W by ring, ← two_mul, mul_div_mul_left _ _ two_ne_zero]
  rw [latLong, hpole, hre, him, gainMap, hν]
  refine Prod.ext ?_ ?_
  · show spread (turnGain e W) (τ * √(turnHeightSq e W) / turnPole e W) = τ * turnLevel e W
    rcases hτ with rfl | rfl
    · simp [turnLevel, turnLat]
    · rw [turnLevel, turnLat, neg_one_mul, neg_one_mul, neg_div, spread_neg]
  · show (turnGain e W + 1) • (turnPole e W + turnNorth e W)⁻¹ • (toBall p).2 = _
    rw [hb, smul_smul, Complex.real_smul, ← ofReal_mul, turnSize]
    congr 1
    ring

/-- The latitude and direction of the upper turn. -/
private theorem turnImage_eq (hW : 0 < W) :
    turnImage e W = (turnLevel e W, ((turnSize e W : ℝ) : ℂ)) := by
  have hs : 0 < √W := Real.sqrt_pos.2 hW
  have h := (turn_point (e := e) (.inl rfl) hs.ne').2
  rw [Real.sq_sqrt hW.le, abs_of_pos hs, div_self hs.ne'] at h
  simpa [turnImage] using h

/-! ### The latitude decreases from `∞` to `0` -/

private theorem turnNorth_of_ge (hW : 17 / 16 ≤ W) :
    turnNorth e W = (4 * W - 3) / (4 * (1 + W)) ∧ turnEastSq e W = 7 / (16 * (1 + W)) ∧
      turnHeightSq e W = (7 * √W / (4 * (1 + W))) ^ 2 := by
  have hW0 : 0 < W := by linarith
  simp only [turnNorth, turnEastSq, turnHeightSq, turnSq_of_ge hW]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · rw [div_pow, mul_pow, Real.sq_sqrt hW0.le]
    field_simp
    ring

/-- Up to `17 / 16` the direction is far from the north. -/
private theorem turnGain_of_le (hW : 0 < W) (hW1 : W ≤ 17 / 16) : turnGain e W = 33 / 32 := by
  refine axisGain_of_le ?_
  have hp := turnPole_pos (e := e) hW
  rw [div_le_iff₀ hp]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, turnPole_sq hW]
  suffices 65 * turnNorth e W ^ 2 ≤ 1024 * turnEastSq e W by linarith
  set D := turnSq e W with hD
  obtain ⟨hD1, hD2⟩ := turnSq_ge (e := e) W hW.le
  have hn := turnNum_nonneg (e := e) hW.le
  rw [turnNorth, turnEastSq, ← hD, div_pow, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  suffices 65 * (4 * D * (D - 1) + W) ^ 2 ≤ 1024 * ((8 * D - W) * W) * (1 + D) by
    nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 16 * D ^ 2 * (1 + D) by positivity)]
  have h1 : 7 * (3 / 4) ≤ 8 * D - W := by linarith
  rcases lt_or_ge W (1 / 2) with h | h
  · have hDle := (turnSq_low_bounds (e := e) hW.le h).2
    have hb : 4 * D * (D - 1) + W ≤ W := by nlinarith
    calc 65 * (4 * D * (D - 1) + W) ^ 2 ≤ 65 * W ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hb 2) (by norm_num)
      _ ≤ 1024 * (21 / 4 * W) := by nlinarith
      _ ≤ 1024 * ((8 * D - W) * W) := by nlinarith
      _ ≤ 1024 * ((8 * D - W) * W) * (1 + D) :=
          le_mul_of_one_le_right (by nlinarith) (by linarith)
  · have hDle := turnSq_le (e := e) hW.le hW1
    have hb : 4 * D * (D - 1) + W ≤ 2 := by nlinarith
    calc 65 * (4 * D * (D - 1) + W) ^ 2 ≤ 65 * 2 ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hb 2) (by norm_num)
      _ ≤ 1024 * ((8 * D - W) * W) := by nlinarith
      _ ≤ 1024 * ((8 * D - W) * W) * (1 + D) :=
          le_mul_of_one_le_right (by nlinarith) (by linarith)

private theorem antitoneOn_turnGain : AntitoneOn (turnGain e) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  rcases le_or_gt a (17 / 16) with h | h
  · rw [turnGain_of_le ha h]
    exact (turnGain_mem hb).2
  · obtain ⟨ca, ea, -⟩ := turnNorth_of_ge (e := e) h.le
    obtain ⟨cb, eb, -⟩ := turnNorth_of_ge (e := e) (h.le.trans hab)
    have hpa := turnPole_pos (e := e) ha
    have hpb := turnPole_pos (e := e) hb
    refine antitone_axisGain ((div_le_div_iff₀ hpa hpb).2 ?_)
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (turnNorth_nonneg hb.le) hpa.le) ?_
    rw [mul_pow, mul_pow, turnPole_sq ha, turnPole_sq hb, mul_add, mul_add,
      mul_comm (turnNorth e b ^ 2) (turnNorth e a ^ 2)]
    refine add_le_add ?_ le_rfl
    rw [ca, cb, ea, eb, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have key : (4 * a - 3) ^ 2 * (1 + b) ≤ (4 * b - 3) ^ 2 * (1 + a) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hab) (show 0 ≤ (4 * a - 3) * (4 * b - 3) by nlinarith),
        mul_nonneg (sub_nonneg.2 hab) (show 0 ≤ a + b by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left key
      (show 0 ≤ 7 * (4 * (1 + a)) * (4 * (1 + b)) * 4 by positivity)]

private theorem turnPole_eq_sqrt (hW : 0 < W) : turnPole e W = √(1 - turnHeightSq e W) := by
  rw [turnPole, turn_sum hW.le]

private theorem turnLat_eq (hW : 0 < W) :
    turnLat e W = √(turnHeightSq e W / (1 - turnHeightSq e W)) := by
  rw [turnLat, turnPole_eq_sqrt hW, Real.sqrt_div (turnHeightSq_pos hW.le).le]

variable (he : 0 < e) (he5 : e ≤ 1 / 5) (hdec : ∀ W, 0 ≤ W → deriv (turnHeightSq e) W < 0)

include he he5 in
private theorem contDiffAt_turn (hW : 0 < W) :
    ContDiffAt ℝ ∞ (turnGain e) W ∧ ContDiffAt ℝ ∞ (turnLat e) W ∧
      ContDiffAt ℝ ∞ (turnLevel e) W ∧ ContDiffAt ℝ ∞ (turnSize e) W := by
  have hD : ContDiffAt ℝ ∞ (turnSq e) W := (contDiff_turnSq he he5).contDiffAt
  have hD0 := turnSq_pos (e := e) hW.le
  have hid : ContDiffAt ℝ ∞ (fun y : ℝ => y) W := contDiffAt_id
  have hC : ContDiffAt ℝ ∞ (turnNorth e) W :=
    (((contDiffAt_const.mul hD).mul (hD.sub contDiffAt_const)).add hid).div
      ((contDiffAt_const.mul hD).mul (contDiffAt_const.add hD)) (by positivity)
  have hE : ContDiffAt ℝ ∞ (turnEastSq e) W :=
    (((contDiffAt_const.mul hD).sub hid).mul hid).div
      ((contDiffAt_const.mul (hD.pow 2)).mul (contDiffAt_const.add hD)) (by positivity)
  have hH : ContDiffAt ℝ ∞ (turnHeightSq e) W :=
    (((contDiffAt_const.mul hD).sub hid).pow 2).div
      ((contDiffAt_const.mul hD).mul ((contDiffAt_const.add hD).pow 2)) (by positivity)
  have hP : ContDiffAt ℝ ∞ (turnPole e) W :=
    (hE.add (hC.pow 2)).sqrt (add_pos_of_pos_of_nonneg (turnEastSq_pos hW) (sq_nonneg _)).ne'
  have hp0 := turnPole_pos (e := e) hW
  have hG : ContDiffAt ℝ ∞ (turnGain e) W :=
    ContDiffAt.comp (g := axisGain) W contDiff_axisGain.contDiffAt (hC.div hP hp0.ne')
  have hL : ContDiffAt ℝ ∞ (turnLat e) W :=
    (hH.sqrt (turnHeightSq_pos hW.le).ne').div hP hp0.ne'
  exact ⟨hG, hL, ContDiffAt.comp (g := Function.uncurry spread) W contDiff_spread.contDiffAt
    (hG.prodMk hL), (hG.add contDiffAt_const).mul ((hE.sqrt (turnEastSq_pos hW).ne').div
      (hP.add hC) (add_pos_of_pos_of_nonneg hp0 (turnNorth_nonneg hW.le)).ne')⟩

include he he5 hdec in
private theorem deriv_turnLevel_neg (hW : 0 < W) : deriv (turnLevel e) W < 0 := by
  obtain ⟨hG, hL, -, -⟩ := contDiffAt_turn he he5 hW
  set x := turnLat e W
  set g := turnGain e W
  have hg := (hG.differentiableAt (by simp)).hasDerivAt
  have hx : HasDerivAt (turnLat e) (deriv (turnLat e) W) W :=
    (hL.differentiableAt (by simp)).hasDerivAt
  have hx' : deriv (turnLat e) W < 0 := by
    have hH := (differentiableAt_of_deriv_ne_zero (hdec W hW.le).ne).hasDerivAt
    have hH0 := turnHeightSq_pos (e := e) hW.le
    have h1 : 0 < 1 - turnHeightSq e W := by
      rw [← turn_sum hW.le]
      exact add_pos_of_pos_of_nonneg (turnEastSq_pos hW) (sq_nonneg _)
    have hd := ((hH.fun_div (hH.const_sub 1) h1.ne').sqrt
      (div_pos hH0 h1).ne').congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hW)
        fun y hy => turnLat_eq (e := e) hy)
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_ (by positivity)) (by positivity)
    linarith [hdec W hW.le]
  have hg' : deriv (turnGain e) W ≤ 0 := by
    rw [← derivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 hW)]
    exact antitoneOn_turnGain.derivWithin_nonpos
  -- the spread latitude is affine in the gain
  set P := fun y : ℝ => y * (1 - Real.smoothTransition ((y ^ 2 - 16) / 48))
  have hs : ∀ a y : ℝ, spread a y = spread 0 y + a * P y := fun a y => by
    simp only [spread, P]
    ring
  have hP : HasDerivAt P (deriv P x) x := by
    refine DifferentiableAt.hasDerivAt ?_
    exact differentiableAt_id.mul ((differentiableAt_const _).sub
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).comp x
        (((differentiableAt_id.pow 2).sub_const _).div_const _)))
  have hQ : HasDerivAt (spread 0) (deriv (spread 0) x) x :=
    ((contDiff_spread.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) x).hasDerivAt
  have hsum : deriv (spread g) x = deriv (spread 0) x + g * deriv P x := by
    rw [show spread g = fun y => spread 0 y + g * P y from funext (hs g)]
    exact (hQ.fun_add (hP.const_mul g)).deriv
  have hd : HasDerivAt (turnLevel e) (deriv (spread 0) x * deriv (turnLat e) W +
      (deriv (turnGain e) W * P x + g * (deriv P x * deriv (turnLat e) W))) W := by
    rw [show turnLevel e = fun y => spread 0 (turnLat e y) + turnGain e y * P (turnLat e y) from
      funext fun y => hs _ _]
    exact (hQ.comp W hx).fun_add (hg.fun_mul (hP.comp W hx))
  rw [hd.deriv]
  have h1 : deriv (spread g) x * deriv (turnLat e) W < 0 :=
    mul_neg_of_pos_of_neg (deriv_spread_pos (by linarith [(turnGain_mem (e := e) hW).1])
      (by linarith [(turnGain_mem (e := e) hW).2]) x) hx'
  have h2 : deriv (turnGain e) W * P x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg'
    (mul_nonneg (turnLat_pos hW).le (sub_nonneg.2 (Real.smoothTransition.le_one _)))
  rw [hsum] at h1
  linarith

include he he5 hdec in
private theorem strictAntiOn_turnLevel : StrictAntiOn (turnLevel e) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hW => (contDiffAt_turn he he5 hW).2.2.1.continuousAt.continuousWithinAt)
    fun _ hW => deriv_turnLevel_neg he he5 hdec (by rwa [interior_Ioi] at hW)

/-- Past `20` the gain is the inverse of the share of the north. -/
private theorem turn_of_twenty_le (hW : 20 ≤ W) :
    turnLevel e W = 7 * √W / (4 * W - 3) ∧
      turnSize e W = √(turnEastSq e W) / turnNorth e W ∧
        turnLevel e W = √(turnHeightSq e W) / turnNorth e W := by
  obtain ⟨hc, hE, hH⟩ := turnNorth_of_ge (e := e) (by linarith : 17 / 16 ≤ W)
  have hW0 : 0 < W := by linarith
  have hp := turnPole_pos (e := e) hW0
  have hc0 : 0 < turnNorth e W := by rw [hc]; exact div_pos (by linarith) (by linarith)
  have hsh : √(turnHeightSq e W) = 7 * √W / (4 * (1 + W)) := by
    rw [hH]; exact Real.sqrt_sq (by positivity)
  have hν : 64 / 65 ≤ turnNorth e W / turnPole e W := by
    rw [le_div_iff₀ hp]
    refine le_of_pow_le_pow_left₀ two_ne_zero hc0.le ?_
    rw [mul_pow, turnPole_sq hW0]
    suffices 4096 * turnEastSq e W ≤ 129 * turnNorth e W ^ 2 by linarith
    rw [hc, hE, div_pow, mul_div_assoc', mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by positivity)]
    suffices 4096 * 7 * (1 + W) ≤ 129 * (4 * W - 3) ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 16 * (1 + W) by positivity)]
    nlinarith
  have hg : turnGain e W = turnPole e W / turnNorth e W := by
    rw [turnGain, axisGain_of_ge hν, one_div_div]
  have hx : |turnLat e W| ≤ 4 := by
    rw [abs_of_pos (turnLat_pos hW0), turnLat, div_le_iff₀ hp, hsh]
    have h1 : turnNorth e W ≤ turnPole e W := by
      have := turnNorth_le_turnPole (e := e) hW0
      rwa [div_le_one hp] at this
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
    rw [hc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [Real.sq_sqrt hW0.le, Real.sqrt_nonneg W, sq_nonneg (√W - 1)]
  have hlevel : turnLevel e W = √(turnHeightSq e W) / turnNorth e W := by
    rw [turnLevel, spread_of_le hx, hg, turnLat, div_mul_div_cancel₀ hp.ne']
  refine ⟨?_, ?_, hlevel⟩
  · rw [hlevel, hsh, hc]
    have : (4 * W - 3) ≠ 0 := by linarith
    field_simp
  · rw [turnSize, hg]
    field_simp

include he he5 in
private theorem surjOn_turnLevel : SurjOn (turnLevel e) (Ioi 0) (Ioi 0) := by
  intro y (hy : 0 < y)
  -- near `0` the height is near `1`
  set a := min e (1 / (2 + y ^ 2)) with hadef
  have ha : 0 < a := lt_min he (by positivity)
  have hae : a ≤ e := min_le_left _ _
  have hay : a * (2 + y ^ 2) ≤ 1 := by
    calc a * (2 + y ^ 2) ≤ 1 / (2 + y ^ 2) * (2 + y ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 := div_mul_cancel₀ _ (by positivity)
  have hD : 3 / 4 ≤ turnSq e a ∧ a ≤ turnSq e a := turnSq_ge a ha.le
  have hbig : y ≤ turnLevel e a := by
    have hH0 := turnHeightSq_pos (e := e) ha.le
    have hE : turnEastSq e a + turnNorth e a ^ 2 ≤ a := by
      have hc : turnNorth e a = 0 := by rw [turnNorth, turnNum_of_le he he5 hae, zero_div]
      have := turnSq_pos (e := e) ha.le
      rw [hc, zero_pow two_ne_zero, add_zero, turnEastSq, div_le_iff₀ (by positivity)]
      calc (8 * turnSq e a - a) * a ≤ 8 * turnSq e a * a := by nlinarith
        _ ≤ a * (16 * turnSq e a ^ 2 * (1 + turnSq e a)) := by
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ ha.le
          nlinarith [mul_le_mul_of_nonneg_left hD.1 (show 0 ≤ turnSq e a by linarith)]
    have hy2 : y ≤ turnLat e a := by
      rw [turnLat_eq ha]
      refine Real.le_sqrt_of_sq_le ((le_div_iff₀ ?_).2 ?_)
      · rw [← turn_sum ha.le]
        exact add_pos_of_pos_of_nonneg (turnEastSq_pos ha) (sq_nonneg _)
      · have := turn_sum (e := e) ha.le
        nlinarith [mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ y ^ 2 by positivity)]
    refine hy2.trans ?_
    obtain ⟨hg1, hg2⟩ := turnGain_mem (e := e) ha
    have hx := (turnLat_pos (e := e) ha).le
    refine le_mul_of_one_le_right hx ?_
    nlinarith [Real.smoothTransition.nonneg ((turnLat e a ^ 2 - 16) / 48),
      Real.smoothTransition.le_one ((turnLat e a ^ 2 - 16) / 48)]
  set b := max 20 (((3 : ℝ) / y) ^ 2)
  have hb20 : 20 ≤ b := le_max_left _ _
  have hsmall : turnLevel e b ≤ y := by
    rw [(turn_of_twenty_le hb20).1, div_le_iff₀ (by linarith)]
    have hs : 3 / y ≤ √b := Real.le_sqrt_of_sq_le (le_max_right _ _)
    rw [div_le_iff₀ hy] at hs
    nlinarith [Real.sq_sqrt (show 0 ≤ b by linarith), Real.sqrt_nonneg b,
      mul_le_mul_of_nonneg_right hs (show 0 ≤ √b by positivity)]
  obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc' (show a ≤ b by linarith [hae.trans he5])
    (fun w hw => (contDiffAt_turn he he5 (ha.trans_le hw.1)).2.2.1.continuousAt.continuousWithinAt)
    ⟨hsmall, hbig⟩
  exact ⟨w, ha.trans_le hw.1, hwy⟩

include he he5 hdec in
/-- **The latitudes of a turn run through the positive numbers once.** -/
theorem bijOn_turnImage_fst : BijOn (fun W => (turnImage e W).1) (Ioi 0) (Ioi 0) := by
  refine BijOn.congr (f₁ := turnLevel e) ⟨fun W hW => turnLevel_pos hW,
    (strictAntiOn_turnLevel he he5 hdec).injOn, surjOn_turnLevel he he5⟩ fun W hW => ?_
  simp only [turnImage_eq (mem_Ioi.1 hW)]

/-- The parameter of a spread latitude. -/
private def levelInv (e y : ℝ) : ℝ :=
  Function.invFunOn (fun W => (turnImage e W).1) (Ioi 0) y

include he he5 hdec in
private theorem levelInv_spec {y : ℝ} (hy : 0 < y) :
    0 < levelInv e y ∧ turnLevel e (levelInv e y) = y := by
  have hmem := (bijOn_turnImage_fst he he5 hdec).surjOn (mem_Ioi.2 hy)
  have h0 : 0 < levelInv e y := Function.invFunOn_mem hmem
  refine ⟨h0, ?_⟩
  have := Function.invFunOn_eq hmem
  change (turnImage e (levelInv e y)).1 = y at this
  rwa [turnImage_eq h0] at this

include he he5 hdec in
private theorem levelInv_turnLevel (hW : 0 < W) : levelInv e (turnLevel e W) = W := by
  obtain ⟨h, h'⟩ := levelInv_spec he he5 hdec (turnLevel_pos hW)
  exact (strictAntiOn_turnLevel he he5 hdec).injOn h hW h'

include he he5 hdec in
private theorem contDiffAt_levelInv {y : ℝ} (hy : 0 < y) : ContDiffAt ℝ ∞ (levelInv e) y := by
  obtain ⟨W, hW, rfl⟩ := surjOn_turnLevel he he5 (mem_Ioi.2 hy)
  obtain ⟨-, -, hF, -⟩ := contDiffAt_turn he he5 hW
  have hd : HasFDerivAt (turnLevel e) (ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 _ (deriv_turnLevel_neg he he5 hdec hW).ne) : ℝ →L[ℝ] ℝ) W := by
    refine (hF.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
      |>.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine (hF.to_localInverse hd hn).congr_of_eventuallyEq ?_
  exact (hF.hasStrictFDerivAt' hd hn).localInverse_unique
    (eventually_of_mem (Ioi_mem_nhds hW) fun _ ht => levelInv_turnLevel he he5 hdec ht)

/-! ### The straight strands -/

private theorem lineRadius_spec (σ : ℝ) : 0 < lineRadius σ ∧ lineRadius σ ≤ 1 ∧
    4 * lineRadius σ ^ 2 - lineRadius σ * Real.cos σ - 3 = 0 ∧
      (Real.cos σ < 1 → lineRadius σ < 1) := by
  have h48 : 0 ≤ Real.cos σ ^ 2 + 48 := by positivity
  have hsq := Real.sq_sqrt h48
  have hs0 := Real.sqrt_nonneg (Real.cos σ ^ 2 + 48)
  have hc1 := Real.cos_le_one σ
  have hc2 := Real.neg_one_le_cos σ
  refine ⟨?_, ?_, ?_, fun hlt => ?_⟩ <;> rw [lineRadius]
  · nlinarith
  · nlinarith
  · linear_combination (1 / 16 : ℝ) * hsq
  · nlinarith

private theorem eq_lineRadius {σ r : ℝ} (hr : 0 < r) (h : 4 * r ^ 2 - r * Real.cos σ - 3 = 0) :
    r = lineRadius σ := by
  obtain ⟨h0, -, h1, -⟩ := lineRadius_spec σ
  have : (r - lineRadius σ) * (4 * (r + lineRadius σ) - Real.cos σ) = 0 := by
    linear_combination h - h1
  refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right fun hc => ?_)
  nlinarith [mul_pos hr h0]

private theorem lineSlope_pos {σ : ℝ} (h : Real.cos σ < 1) : 0 < lineSlope σ := by
  obtain ⟨h0, -, -, h1⟩ := lineRadius_spec σ
  exact div_pos (Real.sqrt_pos.2 (by nlinarith [h1 h])) h0

private theorem lineSlope_zero : lineSlope 0 = 0 := by
  have h : (1 : ℝ) = lineRadius 0 := eq_lineRadius one_pos (by rw [Real.cos_zero]; norm_num)
  simp [lineSlope, ← h]

private theorem contDiffAt_lineSlope {σ : ℝ} (h : Real.cos σ < 1) :
    ContDiffAt ℝ ∞ lineSlope σ := by
  obtain ⟨h0, -, -, h1⟩ := lineRadius_spec σ
  have hr : ContDiffAt ℝ ∞ lineRadius σ :=
    (Real.contDiff_cos.contDiffAt.add (((Real.contDiff_cos.contDiffAt.pow 2).add
      contDiffAt_const).sqrt (by positivity))).div_const _
  exact ((contDiffAt_const.sub (hr.pow 2)).sqrt (by nlinarith [h1 h])).div hr h0.ne'

private theorem cos_turnAngle_lt_one {R f : ℝ} (hR : 0 < R) (hf : f ≠ 0)
    (hσ : |turnAngle R f| < 2 * Real.pi) : Real.cos (turnAngle R f) < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one _) fun h => hf ?_
  refine (strictMono_turnAngle hR).injective ?_
  rw [(Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.1 hσ).1 (abs_lt.1 hσ).2).1 h,
    turnAngle_of_le hR (by rw [abs_zero]; exact hR.le), Real.arctan_zero]

include he he5 hdec in
/-- Near `0` the ratio of slope and size is the cosine of the angle. -/
private theorem slope_div_size {R f : ℝ} (hR : 1 ≤ R) (hf : f ≠ 0) (hf2 : |f| < 2 / 5) :
    lineSlope (turnAngle R f) / turnSize e (levelInv e |f|) = (√(1 + f ^ 2))⁻¹ := by
  obtain ⟨hW0, hWf⟩ := levelInv_spec he he5 hdec (abs_pos.2 hf)
  set W := levelInv e |f|
  have hW : 20 ≤ W := by
    refine le_of_not_gt fun hlt => ?_
    have h := strictAntiOn_turnLevel he he5 hdec hW0 (show (0 : ℝ) < 20 by norm_num) hlt
    rw [(turn_of_twenty_le le_rfl).1, hWf] at h
    have h20 : (22 / 5 : ℝ) ≤ √20 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith [show (2 : ℝ) / 5 ≤ 7 * √20 / (4 * 20 - 3) by
      rw [le_div_iff₀ (by norm_num)]; linarith]
  obtain ⟨-, hsize, hlevel⟩ := turn_of_twenty_le (e := e) hW
  obtain ⟨hc, hE, hH⟩ := turnNorth_of_ge (e := e) (by linarith : 17 / 16 ≤ W)
  have hc0 : 0 < turnNorth e W := by rw [hc]; exact div_pos (by linarith) (by linarith)
  have hσ : turnAngle R f = Real.arctan f := turnAngle_of_le (by linarith) (by linarith)
  set k := √(1 + f ^ 2)
  have hk : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hk2 : k ^ 2 = 1 + f ^ 2 := Real.sq_sqrt (by positivity)
  have hf' : f ^ 2 * turnNorth e W ^ 2 = turnHeightSq e W := by
    rw [← sq_abs f, ← hWf, hlevel, div_pow, Real.sq_sqrt (turnHeightSq_pos hW0.le).le,
      div_mul_cancel₀ _ (pow_ne_zero 2 hc0.ne')]
  set r := turnNorth e W * k
  have hr2 : r ^ 2 = turnNorth e W ^ 2 + turnHeightSq e W := by
    rw [mul_pow, hk2, ← hf']; ring
  have hr : r = lineRadius (turnAngle R f) := by
    refine eq_lineRadius (mul_pos hc0 hk) ?_
    rw [hσ, Real.cos_arctan, hr2, mul_one_div, mul_div_assoc, div_self hk.ne', mul_one, hc, hH]
    simp only [div_pow, mul_pow, Real.sq_sqrt hW0.le]
    field_simp
    ring
  have h1 : 1 - r ^ 2 = turnEastSq e W := by
    rw [hr2]
    linarith [turn_sum (e := e) hW0.le]
  rw [lineSlope, ← hr, h1, hsize, show r = turnNorth e W * k from rfl]
  have := (Real.sqrt_pos.2 (turnEastSq_pos (e := e) hW0)).ne'
  field_simp

include he he5 hdec in
private theorem modelRatio_eq {R f : ℝ} (hR : 1 ≤ R) (hf : f ≠ 0) :
    modelRatio e R f = lineSlope (turnAngle R f) / turnSize e (levelInv e |f|) := by
  rw [modelRatio]
  split_ifs with h
  · exact (slope_div_size he he5 hdec hR hf (by linarith)).symm
  · have hW := (levelInv_spec he he5 hdec (abs_pos.2 hf)).1
    show lineSlope _ / ‖(turnImage e (levelInv e |f|)).2‖ = _
    rw [turnImage_eq hW, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (turnSize_pos hW)]

include he he5 hdec in
/-- For latitudes below `2 / 5` the ratio is the cosine of the angle. -/
theorem modelRatio_of_lt {R f : ℝ} (hR : 1 ≤ R) (hf : |f| < 2 / 5) :
    modelRatio e R f = (√(1 + f ^ 2))⁻¹ := by
  rcases eq_or_ne f 0 with rfl | h
  · simp [modelRatio]
  · rw [modelRatio_eq he he5 hdec hR h, slope_div_size he he5 hdec hR h hf]

include he he5 hdec in
/-- Within a turn the ratio is positive. -/
theorem modelRatio_pos {R f : ℝ} (hR : 1 ≤ R) (hσ : |turnAngle R f| < 2 * Real.pi) :
    0 < modelRatio e R f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [modelRatio]
  · rw [modelRatio_eq he he5 hdec hR hf]
    exact div_pos (lineSlope_pos (cos_turnAngle_lt_one (by linarith) hf hσ))
      (turnSize_pos (levelInv_spec he he5 hdec (abs_pos.2 hf)).1)

include he he5 hdec in
/-- Within a turn the ratio is smooth. -/
theorem contDiffAt_modelRatio {R f : ℝ} (hR : 1 ≤ R) (hσ : |turnAngle R f| < 2 * Real.pi) :
    ContDiffAt ℝ ∞ (modelRatio e R) f := by
  rcases lt_or_ge |f| (2 / 5) with h | h
  · refine (((contDiffAt_const.add (contDiffAt_id.pow 2)).sqrt (show (1 : ℝ) + f ^ 2 ≠ 0 by
      positivity)).inv (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + f ^ 2 by
        positivity)).ne').congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with y hy
    exact modelRatio_of_lt he he5 hdec hR hy
  · have hf : f ≠ 0 := fun e' => by rw [e', abs_zero] at h; linarith
    have hW := (levelInv_spec he he5 hdec (abs_pos.2 hf)).1
    have hsize : ContDiffAt ℝ ∞ (fun y => turnSize e (levelInv e |y|)) f :=
      ContDiffAt.comp (g := turnSize e) f (contDiffAt_turn he he5 hW).2.2.2
        (ContDiffAt.comp (g := levelInv e) f
          (contDiffAt_levelInv he he5 hdec (abs_pos.2 hf)) (contDiffAt_abs hf))
    refine ((ContDiffAt.comp (g := lineSlope) f
      (contDiffAt_lineSlope (cos_turnAngle_lt_one (by linarith) hf hσ))
        (contDiff_turnAngle (by linarith)).contDiffAt).div hsize
          (turnSize_pos hW).ne').congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hf] with y hy
    exact modelRatio_eq he he5 hdec hR hy

include he he5 hdec in
/-- For large latitudes the turns are on the equator. -/
theorem exists_modelRatio_of_ge :
    ∃ B : ℝ, ∀ R f : ℝ, 1 ≤ R → B ≤ |f| →
      modelRatio e R f = lineSlope (turnAngle R f) * (32 / 65) := by
  refine ⟨max 1 (turnLevel e e), fun R f hR hB => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.1 hB
  have hf : f ≠ 0 := fun e' => by rw [e', abs_zero] at h1; linarith
  obtain ⟨hW, hWf⟩ := levelInv_spec he he5 hdec (abs_pos.2 hf)
  set W := levelInv e |f|
  have hWe : W ≤ e := by
    by_contra hc
    have := strictAntiOn_turnLevel he he5 hdec he hW (not_le.1 hc)
    linarith
  have hsize : turnSize e W = 65 / 32 := by
    have hc : turnNorth e W = 0 := by rw [turnNorth, turnNum_of_le he he5 hWe, zero_div]
    have hg : turnGain e W = 33 / 32 := turnGain_of_le hW (by linarith)
    have hp : turnPole e W = √(turnEastSq e W) := by rw [turnPole, hc]; simp
    rw [turnSize, hg, hp, hc, add_zero, div_self (Real.sqrt_pos.2 (turnEastSq_pos hW)).ne']
    norm_num
  rw [modelRatio_eq he he5 hdec hR hf]
  change lineSlope (turnAngle R f) / turnSize e W = _
  rw [hsize]
  ring

/-! ### The turns go to the strands -/

/-- A point over a non-zero direction is on a straight strand exactly if the direction is real, of
the slope of the strand. -/
private theorem ofBall_aimPoint_iff {σ : ℝ} {w : ℂ} (hw : w ≠ 0) :
    (ofBall (aimPoint σ w)).2 = 1 ∨ (ofBall (aimPoint σ w)).2 = -1 ↔
      w.im = 0 ∧ ‖w‖ = lineSlope σ := by
  have hw2 : 0 < ‖w‖ := norm_pos_iff.2 hw
  set n := (√(1 + ‖w‖ ^ 2))⁻¹ with hndef
  have hn0 : 0 < n := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hn2 : n ^ 2 * (1 + ‖w‖ ^ 2) = 1 := by
    rw [hndef, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hn1 : n < 1 := by nlinarith [mul_pos (pow_pos hn0 2) (pow_pos hw2 2)]
  have hre : (aimPoint σ w).1.re = n * Real.cos σ := by
    simp [aimPoint, hndef, exp_ofReal_mul_I_re]
  have him : (aimPoint σ w).1.im = n * Real.sin σ := by
    simp [aimPoint, hndef, exp_ofReal_mul_I_im]
  set a := 1 - n * Real.cos σ with hadef
  have ha : 0 < a := by nlinarith [Real.cos_le_one σ]
  set q := 13 - 4 * (a + (n * Real.sin σ) ^ 2 / a) with hqdef
  have hqa : a * (q - 5) = 8 * a - 4 * a ^ 2 - 4 * (n * Real.sin σ) ^ 2 := by
    rw [hqdef]
    field_simp
    ring
  have hη : a * (q - 5) = 4 * (n * ‖w‖) ^ 2 := by
    rw [hqa, hadef, mul_pow, mul_pow]
    linear_combination (-4 : ℝ) * hn2 - 4 * n ^ 2 * Real.sin_sq_add_cos_sq σ
  have hq13 : q < 13 := by
    have := div_nonneg (sq_nonneg (n * Real.sin σ)) ha.le
    rw [hqdef]
    linarith
  have hk := levelRatio_pos hq13
  set s := √(4 * levelRatio q / a) * n with hsdef
  have hs : 0 < s := mul_pos (Real.sqrt_pos.2 (by positivity)) hn0
  have hz : (ofBall (aimPoint σ w)).2 = s • w := by
    rw [ofBall, hre, him, ← hadef, ← hqdef, aimPoint, smul_smul]
  have hnorm : (s * ‖w‖) ^ 2 = levelHeight q := by
    rw [hsdef, mul_assoc, mul_pow, Real.sq_sqrt (by positivity), levelHeight,
      show (n * ‖w‖) ^ 2 = a * (q - 5) / 4 by rw [hη]; ring]
    field_simp
  have h6 : levelHeight 6 = 1 := by rw [levelHeight_of_le (by norm_num)]; norm_num
  have hlevel : s * ‖w‖ = 1 ↔ 4 * n ^ 2 - n * Real.cos σ - 3 = 0 := by
    rw [← sq_eq_sq₀ (mul_pos hs hw2).le one_pos.le, one_pow, hnorm, ← h6,
      strictMonoOn_levelHeight.injOn.eq_iff hq13 (show (6 : ℝ) < 13 by norm_num)]
    have e1 : 4 * n ^ 2 - n * Real.cos σ - 3 = -(a * (q - 6)) := by
      have hq6 : a * (q - 6) = 8 * a - 4 * a ^ 2 - 4 * (n * Real.sin σ) ^ 2 - a := by
        rw [← hqa]; ring
      rw [hq6, hadef]
      linear_combination (-4 * n ^ 2) * Real.sin_sq_add_cos_sq σ
    rw [e1, neg_eq_zero, mul_eq_zero]
    exact ⟨fun h => .inr (sub_eq_zero.2 h), fun h => sub_eq_zero.1 (h.resolve_left ha.ne')⟩
  have hslope : 4 * n ^ 2 - n * Real.cos σ - 3 = 0 ↔ ‖w‖ = lineSlope σ := by
    obtain ⟨r0, r1, r2, -⟩ := lineRadius_spec σ
    constructor
    · intro h
      rw [lineSlope, ← eq_lineRadius hn0 h, eq_div_iff hn0.ne',
        show 1 - n ^ 2 = (‖w‖ * n) ^ 2 by linear_combination -hn2]
      exact (Real.sqrt_sq (by positivity)).symm
    · intro h
      suffices hnr : n = lineRadius σ by rw [hnr]; exact r2
      have hs1 : 0 ≤ 1 - lineRadius σ ^ 2 := by nlinarith
      rw [hndef, h, lineSlope, div_pow, Real.sq_sqrt hs1,
        show 1 + (1 - lineRadius σ ^ 2) / lineRadius σ ^ 2 = (1 / lineRadius σ) ^ 2 by
          field_simp; ring,
        Real.sqrt_sq (by positivity), one_div, inv_inv]
  rw [hz]
  constructor
  · intro h
    have him' : (s • w).im = 0 := by rcases h with h | h <;> simp [h]
    refine ⟨by simpa [hs.ne'] using him', hslope.1 (hlevel.1 ?_)⟩
    rcases h with h | h <;>
      · rw [← abs_of_pos hs, ← Real.norm_eq_abs, ← norm_smul, h]
        simp
  · rintro ⟨hi, hl⟩
    have habs : |w.re| = ‖w‖ := by
      rw [Complex.norm_def, normSq_apply, hi, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
    have h1 : s * |w.re| = 1 := by rw [habs]; exact hlevel.2 (hslope.2 hl)
    rcases abs_choice w.re with hc | hc <;> rw [hc] at h1
    · exact .inl (Complex.ext (by simpa using h1) (by simp [hi]))
    · exact .inr (Complex.ext (by simp; linarith) (by simp [hi]))

include he he5 hdec in
/-- **With the ratio the straight strands are exactly the images of the turns.** -/
theorem ofBall_aimPoint_eq_one_or_iff {R : ℝ} (hR : 1 ≤ R) {p : ℝ × ℂ}
    (hp : 0 < poleDist (toBall p) + (toBall p).1.re)
    (hσ : |turnAngle R (gainMap (latLong (toBall p))).1| < 2 * Real.pi) :
    ((ofBall (aimPoint (turnAngle R (gainMap (latLong (toBall p))).1)
          (modelRatio e R (gainMap (latLong (toBall p))).1 •
            (gainMap (latLong (toBall p))).2))).2 = 1 ∨
      (ofBall (aimPoint (turnAngle R (gainMap (latLong (toBall p))).1)
          (modelRatio e R (gainMap (latLong (toBall p))).1 •
            (gainMap (latLong (toBall p))).2))).2 = -1) ↔ p ∈ modelTurns e := by
  set f := (gainMap (latLong (toBall p))).1 with hfdef
  set w := (gainMap (latLong (toBall p))).2 with hwdef
  set m := modelRatio e R f
  have hm : 0 < m := modelRatio_pos he he5 hdec hR hσ
  -- what a turn looks like
  have hturn : p ∈ modelTurns e → ∃ W : ℝ, 0 < W ∧ f ≠ 0 ∧ |f| = turnLevel e W ∧
      w.im = 0 ∧ ‖w‖ = turnSize e W := by
    rintro ⟨τ, v, hτ, rfl⟩
    have hv : v ≠ 0 := by
      rintro rfl
      have h1 : turnSq e 0 = 1 := by
        rw [turnSq_of_le he he5 he.le, sub_zero, Real.sqrt_one]; norm_num
      simp only [zero_pow two_ne_zero, zero_div, mul_zero, ofReal_zero] at hp
      have := toBall_turn (D := turnSq e 0) (W := 0) (v := 0) (σ := τ) (by rw [h1]; norm_num)
        (by norm_num) (by rw [h1]; norm_num) hτ
      simp [h1] at this hp
      norm_num [this, poleDist] at hp
    have hW : 0 < v ^ 2 := by positivity
    have h := (turn_point (e := e) hτ hv).2
    have hτ1 : |τ| = 1 := by rcases hτ with rfl | rfl <;> simp
    have hτ0 : τ ≠ 0 := fun e' => by simp [e'] at hτ1
    refine ⟨v ^ 2, hW, ?_, ?_, ?_, ?_⟩ <;> simp only [hfdef, hwdef, h]
    · exact mul_ne_zero hτ0 (turnLevel_pos hW).ne'
    · rw [abs_mul, hτ1, one_mul, abs_of_pos (turnLevel_pos hW)]
    · simp
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, hτ1, abs_div, abs_abs,
        div_self (abs_ne_zero.2 hv), one_mul, one_mul, abs_of_pos (turnSize_pos hW)]
  rcases eq_or_ne w 0 with hw | hw
  · refine iff_of_false (by simp [hw, ofBall, aimPoint]) fun hp' => ?_
    obtain ⟨W, hW, -, -, -, hn⟩ := hturn hp'
    rw [hw, norm_zero] at hn
    linarith [turnSize_pos (e := e) hW]
  rw [ofBall_aimPoint_iff (smul_ne_zero hm.ne' hw), norm_smul, Real.norm_eq_abs, abs_of_pos hm,
    show (m • w).im = m * w.im by simp, mul_eq_zero, or_iff_right hm.ne']
  constructor
  · rintro ⟨hi, hl⟩
    have hf : f ≠ 0 := by
      intro hf0
      rw [hf0, turnAngle_of_le (by linarith) (by rw [abs_zero]; linarith), Real.arctan_zero,
        lineSlope_zero] at hl
      exact (mul_pos hm (norm_pos_iff.2 hw)).ne' hl
    obtain ⟨hW, hWf⟩ := levelInv_spec he he5 hdec (abs_pos.2 hf)
    set W := levelInv e |f| with hWdef
    have hsize : ‖w‖ = turnSize e W := by
      have hS := turnSize_pos (e := e) hW
      have hl0 := lineSlope_pos (cos_turnAngle_lt_one (by linarith) hf hσ)
      rw [show m = lineSlope (turnAngle R f) / turnSize e W from
        modelRatio_eq he he5 hdec hR hf] at hl
      field_simp at hl
      exact hl
    have hwre : w.re ≠ 0 := fun h => hw (Complex.ext h hi)
    set τ := f / |f|
    have hτ : τ = 1 ∨ τ = -1 := by
      rcases lt_or_gt_of_ne hf with h | h
      · exact .inr (by simp [τ, abs_of_neg h, hf])
      · exact .inl (by simp [τ, abs_of_pos h, hf])
    set v := τ * (w.re / |w.re|) * √W
    have hv2 : v ^ 2 = W := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hW.le, show (w.re / |w.re|) ^ 2 = 1 by
        rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hwre)]]
      rcases hτ with h | h <;> rw [h] <;> norm_num
    have hv : v ≠ 0 := fun h => by rw [h] at hv2; norm_num at hv2; linarith
    have hva : |v| = √W := by rw [← hv2, Real.sqrt_sq_eq_abs]
    obtain ⟨hp', he'⟩ := turn_point (e := e) hτ hv
    refine ⟨τ, v, hτ, ?_⟩
    have heq : gainMap (latLong (toBall p)) =
        (τ * turnLevel e (v ^ 2), ((τ * (v / |v|) * turnSize e (v ^ 2) : ℝ) : ℂ)) := by
      rw [hv2, hWf, ← hsize, hva]
      refine Prod.ext ?_ (Complex.ext ?_ ?_)
      · show f = f / |f| * |f|
        rw [div_mul_cancel₀ _ (abs_ne_zero.2 hf)]
      · show w.re = τ * (v / √W) * ‖w‖
        rw [show v / √W = τ * (w.re / |w.re|) by
          simp only [v]; rw [mul_div_assoc, div_self (Real.sqrt_pos.2 hW).ne', mul_one],
          show τ * (τ * (w.re / |w.re|)) = w.re / |w.re| by
            rcases hτ with h | h <;> rw [h] <;> ring,
          show ‖w‖ = |w.re| by
            rw [Complex.norm_def, normSq_apply, hi, mul_zero, add_zero,
              Real.sqrt_mul_self_eq_abs],
          div_mul_cancel₀ _ (abs_ne_zero.2 hwre)]
      · show w.im = _
        simp [hi]
    have hl' := bijective_gainMap.1 (heq.trans he'.symm)
    have hb := congrArg unLatLong hl'
    rw [unLatLong_latLong (sq_norm_toBall p) hp, unLatLong_latLong (sq_norm_toBall _) hp'] at hb
    simpa [ofBall_toBall] using congrArg ofBall hb
  · intro hp'
    obtain ⟨W, hW, hf, hfW, hi, hn⟩ := hturn hp'
    refine ⟨hi, ?_⟩
    rw [show m = _ from modelRatio_eq he he5 hdec hR hf, hfW,
      levelInv_turnLevel he he5 hdec hW, hn, div_mul_cancel₀ _ (turnSize_pos hW).ne']

end SeibergWitten.TorsionSide.BallCut

end
