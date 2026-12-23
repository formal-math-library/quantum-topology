/-
The band of a strand which winds once around the axis.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Local
import Canon.Lemmas.Skein.RogerYang.Quantum.SideLoop.Chart
import Canon.Lemmas.Skein.SmoothAbsSlope
import Canon.Lemmas.Tangle.TensorIsotopy

/-!
# The winding strand

Either smoothing of the crossing of a strand with a circle around the axis is a strand which comes
in, turns onto the circle, goes once around it and turns in to the axis.  In the coordinates of
the crossing both turns are one closed formula in the rounded absolute value.  The radius never
increases along it and the angle moves wherever the radius rests, so it straightens by convex
combination of radius, angle and height.

## Main definitions and statements

* `Skein.RogerYang.Quantum.sideBand σ e U τ`: the winding strand, straightened by the amount `τ`.
* `Skein.RogerYang.Quantum.isEndBand_sideBand`: it is an end band.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum

/-! ### The coordinates of a turn -/

/-- The part of the parameter which a turn has run beyond its corner. -/
def turnPart (u : ℝ) : ℝ :=
  (smoothAbs u + u) / 2

theorem contDiff_turnPart : ContDiff ℝ ∞ turnPart :=
  (contDiff_smoothAbs.add contDiff_id).div_const 2

theorem turnPart_nonneg (u : ℝ) : 0 ≤ turnPart u := by
  have h := abs_le.1 (abs_le_smoothAbs u)
  rw [turnPart]
  linarith [h.1, h.2]

theorem turnPart_of_le {u : ℝ} (h : u ≤ -(3 / 2)) : turnPart u = 0 := by
  rw [turnPart, smoothAbs_eq_abs_of_le (by rw [abs_of_nonpos (by linarith)]; linarith),
    abs_of_nonpos (by linarith)]
  ring

theorem turnPart_of_ge {u : ℝ} (h : 3 / 2 ≤ u) : turnPart u = u := by
  rw [turnPart, smoothAbs_eq_abs_of_le (by rw [abs_of_nonneg (by linarith)]; linarith),
    abs_of_nonneg (by linarith)]
  ring

theorem turnPart_le (u : ℝ) : turnPart u ≤ max u 0 + 1 / 2 := by
  have h := smoothAbs_le u
  rw [turnPart]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at h
    rw [max_eq_left hu]
    linarith
  · rw [abs_of_nonpos hu] at h
    rw [max_eq_right hu]
    linarith

theorem turnPart_neg (u : ℝ) : turnPart (-u) = turnPart u - u := by
  rw [turnPart, turnPart, smoothAbs_neg]
  ring

theorem deriv_turnPart_mem (u : ℝ) : deriv turnPart u ∈ Icc (0 : ℝ) 1 := by
  have h : HasDerivAt turnPart ((deriv smoothAbs u + 1) / 2) u :=
    ((Kink.hasDerivAt_smoothAbs u).differentiableAt.hasDerivAt.add (hasDerivAt_id u)).div_const 2
  rw [h.deriv]
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_deriv_smoothAbs_le u)
  constructor <;> linarith

/-! ### The winding strand in the coordinates of the crossing -/

/-- The length of a whole turn in the coordinate along the circle. -/
def turnLen : ℝ :=
  40 * Real.pi

theorem turnLen_gt : 120 < turnLen := by
  unfold turnLen
  linarith [Real.pi_gt_three]

/-- The coordinate across the circle along the winding strand. -/
def windAcross (u : ℝ) : ℝ :=
  turnPart u - u - turnPart (u - turnLen)

/-- The coordinate along the circle along the winding strand which turns in the sense `σ`. -/
def windAlong (σ u : ℝ) : ℝ :=
  σ * (turnPart u - turnPart (u - turnLen))

/-- The height along the winding strand. -/
def windHeight (σ e u : ℝ) : ℝ :=
  e * (hill (windAlong σ u) + hill (windAlong σ u - σ * turnLen) - hill (windAcross u))

theorem contDiff_windAcross : ContDiff ℝ ∞ windAcross :=
  (contDiff_turnPart.sub contDiff_id).sub (contDiff_turnPart.comp (contDiff_id.sub contDiff_const))

theorem contDiff_windAlong (σ : ℝ) : ContDiff ℝ ∞ (windAlong σ) :=
  contDiff_const.mul
    (contDiff_turnPart.sub (contDiff_turnPart.comp (contDiff_id.sub contDiff_const)))

theorem contDiff_windHeight (σ e : ℝ) : ContDiff ℝ ∞ (windHeight σ e) :=
  contDiff_const.mul (((contDiff_hill.comp (contDiff_windAlong σ)).add
    (contDiff_hill.comp ((contDiff_windAlong σ).sub contDiff_const))).sub
      (contDiff_hill.comp contDiff_windAcross))

theorem hasDerivAt_turnPart (u : ℝ) : HasDerivAt turnPart (deriv turnPart u) u :=
  (contDiff_turnPart.differentiable (by simp) u).hasDerivAt

theorem hasDerivAt_windAcross (u : ℝ) :
    HasDerivAt windAcross (deriv turnPart u - 1 - deriv turnPart (u - turnLen)) u := by
  have h := (hasDerivAt_turnPart (u - turnLen)).comp u ((hasDerivAt_id u).sub_const turnLen)
  exact ((hasDerivAt_turnPart u).sub (hasDerivAt_id u)).sub (by simpa [Function.comp_def] using h)

theorem hasDerivAt_windAlong (σ u : ℝ) :
    HasDerivAt (windAlong σ) (σ * (deriv turnPart u - deriv turnPart (u - turnLen))) u := by
  have h := (hasDerivAt_turnPart (u - turnLen)).comp u ((hasDerivAt_id u).sub_const turnLen)
  exact ((hasDerivAt_turnPart u).sub (by simpa [Function.comp_def] using h)).const_mul σ

theorem deriv_windAcross_nonpos (u : ℝ) : deriv windAcross u ≤ 0 := by
  rw [(hasDerivAt_windAcross u).deriv]
  linarith [(deriv_turnPart_mem u).2, (deriv_turnPart_mem (u - turnLen)).1]

/-- Where the strand does not move across the circle it moves along it with the speed `1`. -/
theorem deriv_windAlong_of_deriv_windAcross {σ u : ℝ} (h : deriv windAcross u = 0) :
    deriv (windAlong σ) u = σ := by
  rw [(hasDerivAt_windAcross u).deriv] at h
  rw [(hasDerivAt_windAlong σ u).deriv]
  linear_combination σ * h

theorem antitone_windAcross : Antitone windAcross :=
  antitone_of_deriv_nonpos (contDiff_windAcross.differentiable (by simp)) deriv_windAcross_nonpos

/-- The strand is not back across after a whole turn. -/
theorem windAcross_add_turnLen_lt (u : ℝ) : windAcross (u + turnLen) < windAcross u := by
  have hL := turnLen_gt
  simp only [windAcross, add_sub_cancel_right]
  rcases le_or_gt u (-(3 / 2)) with h | h
  · rw [turnPart_of_le h, turnPart_of_le (u := u - turnLen) (by linarith)]
    have h1 := turnPart_le (u + turnLen)
    have h2 : max (u + turnLen) 0 ≤ turnLen - 3 / 2 := max_le (by linarith) (by linarith)
    linarith
  rw [turnPart_of_ge (u := u + turnLen) (by linarith)]
  rcases le_or_gt u (3 / 2) with h' | h'
  · rw [turnPart_of_le (u := u - turnLen) (by linarith)]
    have h1 : 0 < turnPart u - u + turnPart u := by
      unfold turnPart
      linarith [smoothAbs_pos u]
    linarith
  · rw [turnPart_of_ge h'.le]
    have h1 := turnPart_le (u - turnLen)
    have h2 : max (u - turnLen) 0 < u - 1 / 2 := max_lt (by linarith) (by linarith)
    linarith

/-- Along a rest of the radius the angle runs with the speed `1`. -/
theorem windAlong_sub_of_eq {σ u u' : ℝ} (huu : u < u') (h : windAcross u = windAcross u') :
    windAlong σ u' - windAlong σ u = σ * (u' - u) := by
  have hconst : ∀ x ∈ Icc u u', windAcross x = windAcross u := fun x hx =>
    le_antisymm (antitone_windAcross hx.1) (h.trans_le (antitone_windAcross hx.2))
  have hd : ∀ x ∈ Ioo u u', deriv windAcross x = 0 := fun x hx => by
    have : windAcross =ᶠ[𝓝 x] fun _ => windAcross u := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using hconst y hy
    rw [this.deriv_eq, deriv_const]
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (windAlong σ) huu
    (contDiff_windAlong σ).continuous.continuousOn
    ((contDiff_windAlong σ).differentiable (by simp)).differentiableOn
  rw [deriv_windAlong_of_deriv_windAcross (hd ξ hξ), eq_div_iff (sub_pos.2 huu).ne'] at hslope
  exact hslope.symm

theorem abs_windHeight_le {σ e : ℝ} (hσ : |σ| = 1) (he : |e| = 1) (u : ℝ) :
    |windHeight σ e u| ≤ 1 := by
  rw [windHeight, abs_mul, he, one_mul]
  have h0 := hill_nonneg (windAlong σ u)
  have h1 := hill_le_one (windAlong σ u)
  have h2 := hill_nonneg (windAlong σ u - σ * turnLen)
  have h3 := hill_le_one (windAlong σ u - σ * turnLen)
  have h4 := hill_nonneg (windAcross u)
  have h5 := hill_le_one (windAcross u)
  have hsum : hill (windAlong σ u) + hill (windAlong σ u - σ * turnLen) ≤ 1 := by
    rcases lt_or_ge |windAlong σ u| 1 with h | h
    · rw [hill_of_one_le (x := windAlong σ u - σ * turnLen)]
      · linarith
      · have := abs_sub_abs_le_abs_sub (σ * turnLen) (windAlong σ u)
        rw [abs_sub_comm (windAlong σ u), ]
        rw [abs_mul, hσ, one_mul, abs_of_pos (by linarith [turnLen_gt] : (0 : ℝ) < turnLen)] at this
        linarith [turnLen_gt]
    · rw [hill_of_one_le h]
      linarith
  rw [abs_le]
  constructor <;> linarith

/-! ### The change of parameter -/

/-- The parameter of the winding strand: the two turns are run in short windows around the radius
`1 / 2` and the circle between them. -/
def IsWindParam (U : ℝ → ℝ) : Prop :=
  TangleB.IsIncrDiffeo U ∧ (∀ x ≤ -(13 / 20 : ℝ), U x = 20 * (x + 1 / 2)) ∧
    ∀ x, -(7 / 20 : ℝ) ≤ x → U x = 20 * (x + 1 / 2) + turnLen

theorem exists_isWindParam : ∃ U, IsWindParam U := by
  have haff : ∀ d : ℝ, TangleB.IsIncrDiffeo fun x : ℝ => 20 * (x + 1 / 2) + d := fun d =>
    ⟨((contDiff_id.add contDiff_const).const_smul (20 : ℝ)).add contDiff_const,
      fun x => by
        rw [show deriv (fun x : ℝ => 20 * (x + 1 / 2) + d) x = 20 * 1 from
          ((((hasDerivAt_id x).add_const (1 / 2 : ℝ)).const_mul (20 : ℝ)).add_const d).deriv]
        norm_num,
      fun y => ⟨(y - d) / 20 - 1 / 2, by ring⟩⟩
  obtain ⟨U, hU, hl, hr⟩ := (haff 0).exists_glue (haff turnLen) (a := -(13 / 20)) (b := -(7 / 20))
    (by norm_num) (by linarith [turnLen_gt])
  exact ⟨U, hU, fun x hx => by simpa using hl x hx, hr⟩

/-- The radius of the winding strand, straightened by the amount `τ`. -/
def sideRadius (U : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  (1 - τ) * (1 / 2 + windAcross (U x) / 20) + τ * -x

/-- The winding strand which turns in the sense `σ`, straightened by the amount `τ`. -/
def sideBand (σ e : ℝ) (U : ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  westPolarPoint (sideRadius U τ p.1) ((1 - τ) * (windAlong σ (U p.1) / 20))
    ((1 - τ) * windHeight σ e (U p.1) + τ * e + p.2 / 4)

namespace IsWindParam

variable {U : ℝ → ℝ} (hU : IsWindParam U) {σ e τ : ℝ}
include hU

theorem strictMono : StrictMono U :=
  strictMono_of_deriv_pos hU.1.2.1

/-- Before the first window the strand is straight at the height `e`. -/
theorem outer {x : ℝ} (hx : x ≤ -(13 / 20)) (hσ : |σ| = 1) :
    1 / 2 + windAcross (U x) / 20 = -x ∧ windAlong σ (U x) = 0 ∧ windHeight σ e (U x) = e := by
  have hL := turnLen_gt
  rw [hU.2.1 x hx]
  have h1 : turnPart (20 * (x + 1 / 2)) = 0 := turnPart_of_le (by linarith)
  have h2 : turnPart (20 * (x + 1 / 2) - turnLen) = 0 := turnPart_of_le (by linarith)
  have hA : windAlong σ (20 * (x + 1 / 2)) = 0 := by rw [windAlong, h1, h2]; ring
  have hX : windAcross (20 * (x + 1 / 2)) = -(20 * (x + 1 / 2)) := by
    rw [windAcross, h1, h2]; ring
  refine ⟨by rw [hX]; ring, hA, ?_⟩
  rw [windHeight, hA, hX, hill_zero, hill_of_one_le (x := 0 - σ * turnLen), hill_of_one_le]
  · ring
  · rw [abs_neg, abs_of_nonpos (by linarith)]
    linarith
  · rw [zero_sub, abs_neg, abs_mul, hσ, one_mul, abs_of_pos (by linarith)]
    linarith

/-- After the second window the strand is straight at the height `e`, one turn further. -/
theorem inner {x : ℝ} (hx : -(7 / 20) ≤ x) (hσ : |σ| = 1) :
    1 / 2 + windAcross (U x) / 20 = -x ∧ windAlong σ (U x) = σ * turnLen ∧
      windHeight σ e (U x) = e := by
  have hL := turnLen_gt
  rw [hU.2.2 x hx]
  have h1 : turnPart (20 * (x + 1 / 2) + turnLen) = 20 * (x + 1 / 2) + turnLen :=
    turnPart_of_ge (by linarith)
  have h2 : turnPart (20 * (x + 1 / 2) + turnLen - turnLen) = 20 * (x + 1 / 2) := by
    rw [add_sub_cancel_right]
    exact turnPart_of_ge (by linarith)
  have hA : windAlong σ (20 * (x + 1 / 2) + turnLen) = σ * turnLen := by
    rw [windAlong, h1, h2]; ring
  have hX : windAcross (20 * (x + 1 / 2) + turnLen) = -(20 * (x + 1 / 2)) := by
    rw [windAcross, h1, h2]; ring
  refine ⟨by rw [hX]; ring, hA, ?_⟩
  rw [windHeight, hA, hX, sub_self, hill_zero, hill_of_one_le (x := σ * turnLen), hill_of_one_le]
  · ring
  · rw [abs_neg, abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_mul, hσ, one_mul, abs_of_pos (by linarith)]
    linarith

theorem sideRadius_antitone (hτ : τ ∈ Icc (0 : ℝ) 1) : Antitone (sideRadius U τ) := by
  intro x y hxy
  have h := antitone_windAcross (hU.strictMono.monotone hxy)
  unfold sideRadius
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hτ.2),
    mul_le_mul_of_nonneg_left hxy hτ.1]

/-- The radius is positive before the axis and `0` on it. -/
theorem sideRadius_mem (hτ : τ ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 0) :
    sideRadius U τ x ∈ Icc (0 : ℝ) 3 ∧ (sideRadius U τ x = 0 ↔ x = 0) := by
  have hval : ∀ y, (y ≤ -(13 / 20) ∨ -(7 / 20) ≤ y) → sideRadius U τ y = -y := by
    intro y hy
    have h : 1 / 2 + windAcross (U y) / 20 = -y := by
      rcases hy with hy | hy
      exacts [(hU.outer (e := 1) hy (σ := 1) (by simp)).1,
        (hU.inner (e := 1) hy (σ := 1) (by simp)).1]
    rw [sideRadius, h]
    ring
  have hanti := hU.sideRadius_antitone hτ
  refine ⟨⟨?_, ?_⟩, fun h0 => ?_, fun h0 => ?_⟩
  · exact (hval 0 (Or.inr (by norm_num))).symm.trans_le (hanti hx.2) |>.trans' (by norm_num)
  · exact (hanti hx.1).trans ((hval (-3) (Or.inl (by norm_num))).le.trans (by norm_num))
  · rcases le_or_gt x (-(7 / 20)) with h | h
    · have := (hval (-(7 / 20)) (Or.inr le_rfl)).symm.trans_le (hanti h)
      linarith
    · rw [hval x (Or.inr h.le)] at h0
      linarith
  · rw [h0, hval 0 (Or.inr (by norm_num))]
    simp

/-- **The winding strand, straightened by any amount, is an end band.** -/
theorem isEndBand_sideBand (hσ : |σ| = 1) (he : |e| = 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsEndBand standardBall e (sideBand σ e U τ) := by
  have hUc := hU.1.1
  have hX := contDiff_windAcross.comp (hUc.comp (contDiff_fst (E := ℝ) (F := ℝ)))
  have hY := (contDiff_windAlong σ).comp (hUc.comp (contDiff_fst (E := ℝ) (F := ℝ)))
  have hH := (contDiff_windHeight σ e).comp (hUc.comp (contDiff_fst (E := ℝ) (F := ℝ)))
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℝ => sideRadius U τ p.1 :=
    (contDiff_const.mul (contDiff_const.add (hX.div_const 20))).add
      (contDiff_const.mul contDiff_fst.neg)
  have hB : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - τ) * (windAlong σ (U p.1) / 20) :=
    contDiff_const.mul (hY.div_const 20)
  have hcd : ContDiff ℝ ∞ (sideBand σ e U τ) := by
    refine (contDiff_piLp 2).2 fun k => ?_
    fin_cases k
    · simpa [sideBand] using (hR.mul hB.cos).neg
    · simpa [sideBand] using (hR.mul hB.sin).neg
    · simpa [sideBand, Function.comp_def] using
        ((contDiff_const.mul hH).add contDiff_const).add (contDiff_snd.div_const 4)
  have hheight : ∀ u, |(1 - τ) * windHeight σ e u + τ * e| ≤ 1 := fun u => by
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_windHeight_le hσ he u)
    obtain ⟨e1, e2⟩ := abs_le.1 he.le
    rw [abs_le]
    constructor <;> nlinarith [hτ.1, hτ.2]
  refine ⟨hcd, fun x s hx => ?_, fun p hp => ?_, ?_, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨hr, hA, hH'⟩ := hU.outer (e := e) (x := x) (by linarith) hσ
    rw [sideBand, sideRadius, hr, hA, hH', show (1 - τ) * (0 / 20) = 0 by ring, westPolarPoint_zero]
    ext k
    fin_cases k <;> simp <;> ring
  · have hm : sideBand σ e U τ p ∈ standardBall := by
      refine westPolarPoint_mem_standardBall (hU.sideRadius_mem hτ hp.1).1 ?_
      obtain ⟨h1, h2⟩ := abs_le.1 (hheight (U p.1))
      rw [abs_le]
      constructor <;> linarith [hp.2.1, hp.2.2]
    exact ⟨hm, hm⟩
  · intro p hp q hq h
    obtain ⟨hr, hz, hk⟩ := westPolarPoint_eq (hU.sideRadius_mem hτ hp.1).1.1
      (hU.sideRadius_mem hτ hq.1).1.1 h
    suffices hx : p.1 = q.1 by
      refine Prod.ext hx ?_
      rw [hx] at hz
      linarith
    by_contra hne
    wlog hlt : p.1 < q.1 generalizing p q
    · exact this hq hp h.symm hr.symm hz.symm (hk.elim (fun h0 => Or.inl (hr.symm.trans h0))
        fun ⟨k, hk⟩ => Or.inr ⟨-k, by push_cast; linarith⟩) (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hA := antitone_windAcross (hU.strictMono hlt).le
    have hr' : (1 - τ) * ((windAcross (U p.1) - windAcross (U q.1)) / 20) +
        τ * (q.1 - p.1) = 0 := by
      have := hr
      unfold sideRadius at this
      linarith
    have hnn : 0 ≤ (1 - τ) * ((windAcross (U p.1) - windAcross (U q.1)) / 20) :=
      mul_nonneg (sub_nonneg.2 hτ.2) (by linarith)
    have hτ0 : τ = 0 := by
      by_contra h0
      have : 0 < τ * (q.1 - p.1) :=
        mul_pos (lt_of_le_of_ne hτ.1 (Ne.symm h0)) (sub_pos.2 hlt)
      linarith
    have heq : windAcross (U p.1) = windAcross (U q.1) := by
      rw [hτ0] at hr'
      linarith
    rcases hk with h0 | ⟨k, hk⟩
    · have h1 := (hU.sideRadius_mem hτ hp.1).2.1 h0
      linarith [hq.1.2]
    have hY' := windAlong_sub_of_eq (σ := σ) (hU.strictMono hlt) heq
    have hlen : U q.1 - U p.1 = |(k : ℝ)| * turnLen := by
      have e1 : windAlong σ (U q.1) - windAlong σ (U p.1) = k * turnLen := by
        rw [hτ0] at hk
        unfold turnLen
        linarith
      have e2 : |σ * (U q.1 - U p.1)| = |(k : ℝ) * turnLen| := by rw [← hY', e1]
      rwa [abs_mul, hσ, one_mul, abs_of_pos (sub_pos.2 (hU.strictMono hlt)), abs_mul,
        abs_of_pos (by linarith [turnLen_gt] : (0 : ℝ) < turnLen)] at e2
    have hk1 : 1 ≤ |(k : ℝ)| := by
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hlen
        linarith [hU.strictMono hlt]
      exact_mod_cast Int.one_le_abs hk0
    have hge : U p.1 + turnLen ≤ U q.1 := by
      nlinarith [turnLen_gt]
    linarith [antitone_windAcross hge, windAcross_add_turnLen_lt (U p.1)]
  · set u := U p.1
    have hdU : HasDerivAt U (deriv U p.1) p.1 := (hUc.differentiable (by simp) p.1).hasDerivAt
    have hU' := hU.1.2.1 p.1
    have hXd := ((hasDerivAt_windAcross u).comp p.1 hdU).div_const 20
    have hrd : HasDerivAt (sideRadius U τ)
        ((1 - τ) * (deriv windAcross u * deriv U p.1 / 20) + τ * -1) p.1 := by
      rw [(hasDerivAt_windAcross u).deriv]
      exact ((hXd.const_add (1 / 2 : ℝ)).const_mul (1 - τ)).add
        ((hasDerivAt_id p.1).neg.const_mul τ)
    have hβd : HasDerivAt (fun x => (1 - τ) * (windAlong σ (U x) / 20))
        ((1 - τ) * (deriv (windAlong σ) u * deriv U p.1 / 20)) p.1 := by
      rw [(hasDerivAt_windAlong σ u).deriv]
      exact (((hasDerivAt_windAlong σ u).comp p.1 hdU).div_const 20).const_mul (1 - τ)
    have hhd : HasDerivAt (fun x => (1 - τ) * windHeight σ e (U x) + τ * e)
        ((1 - τ) * (deriv (windHeight σ e) u * deriv U p.1)) p.1 :=
      ((((contDiff_windHeight σ e).differentiable (by simp) u).hasDerivAt.comp p.1 hdU).const_mul
        (1 - τ)).add_const (τ * e)
    set r' := (1 - τ) * (deriv windAcross u * deriv U p.1 / 20) + τ * -1 with hr'
    set β' := (1 - τ) * (deriv (windAlong σ) u * deriv U p.1 / 20) with hβ'
    set β := (1 - τ) * (windAlong σ u / 20) with hβdef
    have hrp := hrd.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.1) p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hβp := hβd.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.1) p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hhp := (hhd.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.1) p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (4 : ℝ)⁻¹)
    have hd : HasFDerivAt (sideBand σ e U τ) (fderiv ℝ (sideBand σ e U τ) p) p :=
      (hcd.differentiable (by simp) p).hasFDerivAt
    have g0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp p hd).unique
      ((hrp.mul hβp.cos).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [sideBand]))
    have g1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp p hd).unique
      ((hrp.mul hβp.sin).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [sideBand]))
    have g2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp p hd).unique
      (hhp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [sideBand, div_eq_inv_mul]))
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h0 := DFunLike.congr_fun g0 w
    have h1 := DFunLike.congr_fun g1 w
    have h2 := DFunLike.congr_fun g2 w
    simp [hw] at h0 h1 h2
    have hcs := Real.sin_sq_add_cos_sq β
    have k0 : r' * w.1 = 0 := by
      linear_combination Real.cos β * h0 + Real.sin β * h1 - r' * w.1 * hcs
    have k1 : sideRadius U τ p.1 * β' * w.1 = 0 := by
      linear_combination -Real.sin β * h0 + Real.cos β * h1 -
        sideRadius U τ p.1 * β' * w.1 * hcs
    have hw1 : w.1 = 0 := by
      by_contra hne
      have hr0 : r' = 0 := (mul_eq_zero.1 k0).resolve_right hne
      have hneg : deriv windAcross u * deriv U p.1 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (deriv_windAcross_nonpos u) hU'.le
      have hτ0 : τ = 0 := by
        rw [hr'] at hr0
        nlinarith [hτ.1, hτ.2]
      have hX0 : deriv windAcross u = 0 := by
        rw [hr', hτ0] at hr0
        simp [hU'.ne'] at hr0
        exact hr0
      have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
      have hβ0 : β' ≠ 0 := by
        rw [hβ', hτ0, deriv_windAlong_of_deriv_windAcross hX0]
        simp [hσ0, hU'.ne']
      have hx0 := (hU.sideRadius_mem hτ hp.1).2.1
        ((mul_eq_zero.1 ((mul_eq_zero.1 k1).resolve_right hne)).resolve_right hβ0)
      -- at the axis the radius decreases
      have hev : sideRadius U τ =ᶠ[𝓝 p.1] fun x => -x := by
        filter_upwards [Ioi_mem_nhds (show (-(7 / 20) : ℝ) < p.1 by rw [hx0]; norm_num)] with y hy
        rw [sideRadius, (hU.inner (e := e) (le_of_lt hy) hσ).1]
        ring
      have := (hrd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id p.1).neg
      linarith
    refine Prod.ext hw1 ?_
    simp [hw1] at h2
    simpa using h2
  · rw [sideBand, westPolarPoint_axis_iff]
    exact (hU.sideRadius_mem hτ hp.1).2
  · intro s _ s' _ h
    simp only [sideBand, westPolarPoint_apply_two]
    linarith

end IsWindParam

end Skein.RogerYang.Quantum
