import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedTangle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A half turn of two loops of a traced tangle

Near the loops of two neighbouring closed positions space is a solid torus whose discs are
parametrised by position and depth. Half a turn of these discs along the returns, brought back to
none across the middle of the sector of the braid, exchanges the two loops and fixes everything
away from them.

## Main definitions

* `Canon.SlabTangle.sectorTurn`: the turn in the coordinates of the sector.
* `Canon.SlabTangle.loopTurn`: the turn as a diffeomorphism of space.

## Main results

* `Canon.SlabTangle.loopTurn_tracedChart`
* `Canon.SlabTangle.loopTurn_image_returnLoop`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Filter
open Real (smoothTransition)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {p l n : ℕ}

/-! ### Half a turn of a disc -/

/-- One on the disc of squared radius `1 / 2` and zero off that of squared radius `9 / 10`. -/
def discBump (q : ℝ) : ℝ := 1 - smoothTransition ((q - 1 / 2) * (5 / 2))

theorem discBump_of_le {q : ℝ} (h : q ≤ 1 / 2) : discBump q = 1 := by
  rw [discBump, smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem discBump_of_ge {q : ℝ} (h : 9 / 10 ≤ q) : discBump q = 0 := by
  rw [discBump, smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The middle between the positions `l` and `l + 1`. -/
def pairMiddle (l : ℕ) : ℝ := (l : ℝ) + 3 / 2

/-- The squared distance from the middle between the positions `l` and `l + 1`. -/
def pairDistance (l : ℕ) (x y : ℝ) : ℝ := (x - pairMiddle l) ^ 2 + y ^ 2

/-- The clockwise turn by `a` about the middle between two positions, cut off away from it: the
position. -/
def turnX (l : ℕ) (a x y : ℝ) : ℝ :=
  pairMiddle l + (x - pairMiddle l) * Real.cos (a * discBump (pairDistance l x y)) +
    y * Real.sin (a * discBump (pairDistance l x y))

/-- The clockwise turn by `a` about the middle between two positions, cut off away from it: the
depth. -/
def turnY (l : ℕ) (a x y : ℝ) : ℝ :=
  -(x - pairMiddle l) * Real.sin (a * discBump (pairDistance l x y)) +
    y * Real.cos (a * discBump (pairDistance l x y))

theorem pairDistance_turn (l : ℕ) (a x y : ℝ) :
    pairDistance l (turnX l a x y) (turnY l a x y) = pairDistance l x y := by
  set b := a * discBump (pairDistance l x y) with hb
  rw [turnX, turnY, ← hb, pairDistance, pairDistance]
  linear_combination ((x - pairMiddle l) ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq b

theorem turn_neg (l : ℕ) (a x y : ℝ) :
    turnX l (-a) (turnX l a x y) (turnY l a x y) = x ∧
      turnY l (-a) (turnX l a x y) (turnY l a x y) = y := by
  set X := turnX l a x y with hX
  set Y := turnY l a x y with hY
  have hd : pairDistance l X Y = pairDistance l x y := pairDistance_turn l a x y
  rw [turnX, turnY, hd, neg_mul, Real.cos_neg, Real.sin_neg, hX, hY, turnX, turnY]
  set b := a * discBump (pairDistance l x y)
  constructor
  · linear_combination (x - pairMiddle l) * Real.sin_sq_add_cos_sq b
  · linear_combination y * Real.sin_sq_add_cos_sq b

theorem turn_of_zero {a x y : ℝ} (h : a * discBump (pairDistance l x y) = 0) :
    turnX l a x y = x ∧ turnY l a x y = y := by
  simp [turnX, turnY, h]

/-- Far to either side the turn does nothing. -/
theorem discBump_of_far {x : ℝ} (y : ℝ) (h : 19 / 20 ≤ |x - pairMiddle l|) :
    discBump (pairDistance l x y) = 0 := by
  refine discBump_of_ge ?_
  have : (19 / 20 : ℝ) ^ 2 ≤ (x - pairMiddle l) ^ 2 := by
    rw [← sq_abs (x - pairMiddle l)]
    exact pow_le_pow_left₀ (by norm_num) h 2
  rw [pairDistance]
  nlinarith [sq_nonneg y]

/-! ### The angle of the turn -/

/-- The angle at a height of the sector: none in the middle band, half a turn off the sector. -/
def bandAngle (z : ℝ) : ℝ :=
  Real.pi * (1 - smoothTransition (smoothTransition (3 - 3 * z)) +
    smoothTransition (smoothTransition (1 - 3 * z)))

theorem contDiff_bandAngle : ContDiff ℝ ∞ bandAngle := by
  unfold bandAngle
  have h : ∀ a : ℝ, ContDiff ℝ ∞ fun z : ℝ => smoothTransition (smoothTransition (a - 3 * z)) :=
    fun a => smoothTransition.contDiff.comp (smoothTransition.contDiff.comp (by fun_prop))
  exact contDiff_const.mul ((contDiff_const.sub (h 3)).add (h 1))

theorem bandAngle_of_ge {z : ℝ} (h : 1 / 3 ≤ z) :
    bandAngle z = Real.pi * (1 - smoothTransition (smoothTransition (3 - 3 * z))) := by
  rw [bandAngle, smoothTransition.zero_of_nonpos (show 1 - 3 * z ≤ 0 by linarith),
    smoothTransition.zero, add_zero]

theorem bandAngle_of_le {z : ℝ} (h : z ≤ 2 / 3) :
    bandAngle z = Real.pi * smoothTransition (smoothTransition (1 - 3 * z)) := by
  rw [bandAngle, smoothTransition.one_of_one_le (show 1 ≤ 3 - 3 * z by linarith),
    smoothTransition.one]
  ring

theorem bandAngle_of_notMem {z : ℝ} (h : z ∉ Ioo (0 : ℝ) 1) : bandAngle z = Real.pi := by
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rcases h with h | h
  · rw [bandAngle_of_le (by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 1 - 3 * z by linarith), smoothTransition.one,
      mul_one]
  · rw [bandAngle_of_ge (by linarith),
      smoothTransition.zero_of_nonpos (show 3 - 3 * z ≤ 0 by linarith), smoothTransition.zero,
      sub_zero, mul_one]

/-- The turn in the coordinates of the sector. -/
def sectorTurn (l : ℕ) (ε : ℝ) (v : V) : V :=
  !₂[turnX l (ε * bandAngle (v 2)) (v 0) (v 1), turnY l (ε * bandAngle (v 2)) (v 0) (v 1), v 2]

theorem contDiff_sectorTurn (l : ℕ) (ε : ℝ) : ContDiff ℝ ∞ (sectorTurn l ε) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : V => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hb : ContDiff ℝ ∞ fun v : V =>
      ε * bandAngle (v 2) * discBump (pairDistance l (v 0) (v 1)) := by
    refine (contDiff_const.mul (contDiff_bandAngle.comp (hp 2))).mul ?_
    unfold discBump pairDistance
    exact contDiff_const.sub (smoothTransition.contDiff.comp
      (((((hp 0).sub contDiff_const).pow 2).add ((hp 1).pow 2)).sub contDiff_const |>.mul
        contDiff_const))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [sectorTurn, turnX, turnY]
  · exact (contDiff_const.add (((hp 0).sub contDiff_const).mul hb.cos)).add ((hp 1).mul hb.sin)
  · exact ((contDiff_const.sub (hp 0)).mul hb.sin).add ((hp 1).mul hb.cos)
  · exact hp 2

/-! ### Position and angle off the axis -/

/-- The radius of the loop through a point of the plane of the loops. -/
def loopGauge (u w : ℝ) : ℝ :=
  √(u ^ 2 + w ^ 2) / shapeFactor (-u / √(u ^ 2 + w ^ 2))

theorem neg_div_le_one (u w : ℝ) : -u / √(u ^ 2 + w ^ 2) ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  exact (neg_le_abs u).trans (Real.abs_le_sqrt (by nlinarith))

theorem loopGauge_nonneg (u w : ℝ) : 0 ≤ loopGauge u w :=
  div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (shapeFactor_mem (neg_div_le_one u w)).1)

theorem loopGauge_le (u w : ℝ) : loopGauge u w ≤ √(u ^ 2 + w ^ 2) :=
  div_le_self (Real.sqrt_nonneg _) (shapeFactor_mem (neg_div_le_one u w)).1

theorem le_loopGauge (u w : ℝ) : √(u ^ 2 + w ^ 2) ≤ 5 / 3 * loopGauge u w := by
  obtain ⟨h1, h2⟩ := shapeFactor_mem (neg_div_le_one u w)
  rw [loopGauge, mul_div_assoc', le_div_iff₀ (by linarith)]
  nlinarith [Real.sqrt_nonneg (u ^ 2 + w ^ 2)]

theorem loopGauge_mul {r : ℝ} (hr : 0 < r) (u w : ℝ) :
    loopGauge (r * u) (r * w) = r * loopGauge u w := by
  have e : √((r * u) ^ 2 + (r * w) ^ 2) = r * √(u ^ 2 + w ^ 2) := by
    rw [show (r * u) ^ 2 + (r * w) ^ 2 = r ^ 2 * (u ^ 2 + w ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [loopGauge, loopGauge, e, ← mul_neg, mul_div_mul_left _ _ hr.ne', mul_div_assoc]

theorem loopGauge_loop {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    loopGauge (r * loopShape θ * Real.cos θ) (r * loopShape θ * Real.sin θ) = r := by
  have hL : loopShape θ = shapeFactor (-Real.cos θ) := rfl
  have hpos : 0 < loopShape θ := by
    rw [hL]
    linarith [(shapeFactor_mem (show -Real.cos θ ≤ 1 by linarith [Real.neg_one_le_cos θ])).1]
  rw [loopGauge_mul (mul_pos hr hpos), loopGauge,
    show Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 by linarith [Real.sin_sq_add_cos_sq θ],
    Real.sqrt_one, div_one, ← hL, one_div, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

/-- In the sector the radius is the distance along the first axis. -/
theorem loopGauge_sector {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ 1 / 12) :
    loopGauge (-r) (r * s) = r := by
  have h0 : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [show -r = r * (-1) by ring, loopGauge_mul hr, loopGauge,
    show (-1 : ℝ) ^ 2 + s ^ 2 = 1 + s ^ 2 by ring, neg_neg, shapeFactor_of_ge, one_div, inv_inv,
    div_self h0.ne', mul_one]
  rw [le_div_iff₀ h0]
  have : s ^ 2 ≤ (1 / 12) ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) hs 2
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + s ^ 2 by positivity)]

/-- The position of the loop of a given radius, read by the formula of the closed positions. -/
def loopPosition (p : ℕ) (u w : ℝ) : ℝ := (p : ℝ) - Real.log (4 * loopGauge u w)

theorem loopPosition_of_eq {x : ℝ} {u w : ℝ} (hx : (p : ℝ) + 1 / 8 ≤ x)
    (h : loopGauge u w = tracedRadius p x) : loopPosition p u w = x := by
  rw [loopPosition, h, tracedRadius_of_ge hx,
    show 4 * (Real.exp ((p : ℝ) - x) / 4) = Real.exp ((p : ℝ) - x) by ring, Real.log_exp]
  ring

theorem loopPosition_mul {r : ℝ} (hr : 0 < r) {u w : ℝ} (h : 0 < loopGauge u w) :
    loopPosition p (r * u) (r * w) = loopPosition p u w - Real.log r := by
  rw [loopPosition, loopPosition, loopGauge_mul hr,
    show 4 * (r * loopGauge u w) = r * (4 * loopGauge u w) by ring,
    Real.log_mul hr.ne' (by positivity)]
  ring

/-- Where the turn acts the loops are small. -/
theorem loopGauge_of_discBump {u w y : ℝ} (hl : p ≤ l)
    (h : discBump (pairDistance l (loopPosition p u w) y) ≠ 0) :
    0 < loopGauge u w ∧ loopGauge u w < 3 / 16 ∧ |y| < 1 := by
  have hlt : |loopPosition p u w - pairMiddle l| < 19 / 20 :=
    not_le.1 fun hh => h (discBump_of_far y hh)
  have hlp : (p : ℝ) ≤ l := by exact_mod_cast hl
  have hx : (p : ℝ) + 1 / 2 < loopPosition p u w := by
    rw [pairMiddle] at hlt
    linarith [(abs_lt.1 hlt).1]
  have h0 : 0 < loopGauge u w := (loopGauge_nonneg u w).lt_of_ne fun e => by
    rw [loopPosition, ← e] at hx
    simp at hx
    linarith
  refine ⟨h0, ?_, ?_⟩
  · rw [loopPosition] at hx
    have : Real.log (4 * loopGauge u w) < -(1 / 2) := by linarith
    have h4 : 4 * loopGauge u w < Real.exp (-(1 / 2)) :=
      (Real.log_lt_iff_lt_exp (by linarith)).1 this
    have he : Real.exp (-(1 / 2)) ≤ 2 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    linarith
  · refine not_le.1 fun hy => h (discBump_of_ge ?_)
    rw [pairDistance]
    nlinarith [sq_abs y, sq_nonneg (loopPosition p u w - pairMiddle l), abs_nonneg y]

/-- The angle of the turn in the direction of a point. -/
def loopAngle (p : ℕ) (u w : ℝ) : ℝ :=
  if u < 0 then bandAngle (1 / 2 + 6 * ((p : ℝ) + 1) * (w / -u)) else Real.pi

theorem loopAngle_mul {r : ℝ} (hr : 0 < r) (u w : ℝ) :
    loopAngle p (r * u) (r * w) = loopAngle p u w := by
  have : r * u < 0 ↔ u < 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  simp only [loopAngle, this, ← mul_neg, mul_div_mul_left _ _ hr.ne']

/-! ### The turn of space -/

/-- The turn, written in the radius and depth of each point and scaled along its direction. -/
def turnMap (p l : ℕ) (ε : ℝ) (x : V) : V :=
  let u := x 0 - ((p : ℝ) + 1 / 2)
  let w := x 2 - 1 / 2
  let X := loopPosition p u w
  let a := ε * loopAngle p u w
  !₂[(p : ℝ) + 1 / 2 + Real.exp (X - turnX l a X (x 1)) * u, turnY l a X (x 1),
    1 / 2 + Real.exp (X - turnX l a X (x 1)) * w]

theorem turnMap_eq_self {ε : ℝ} {x : V}
    (h : discBump (pairDistance l (loopPosition p (x 0 - ((p : ℝ) + 1 / 2)) (x 2 - 1 / 2))
      (x 1)) = 0) :
    turnMap p l ε x = x := by
  obtain ⟨hX, hY⟩ := turn_of_zero (l := l)
    (a := ε * loopAngle p (x 0 - ((p : ℝ) + 1 / 2)) (x 2 - 1 / 2))
    (x := loopPosition p (x 0 - ((p : ℝ) + 1 / 2)) (x 2 - 1 / 2)) (y := x 1) (by rw [h, mul_zero])
  simp only [turnMap, hX, hY, sub_self, Real.exp_zero, one_mul]
  ext i
  fin_cases i <;> simp

theorem turnMap_neg (hl : p ≤ l) (ε : ℝ) (x : V) : turnMap p l (-ε) (turnMap p l ε x) = x := by
  set u := x 0 - ((p : ℝ) + 1 / 2) with hu
  set w := x 2 - 1 / 2 with hw
  by_cases h : discBump (pairDistance l (loopPosition p u w) (x 1)) = 0
  · rw [turnMap_eq_self h, turnMap_eq_self h]
  obtain ⟨hg, -, -⟩ := loopGauge_of_discBump hl h
  set X := loopPosition p u w with hX
  set a := ε * loopAngle p u w with ha
  set r := Real.exp (X - turnX l a X (x 1)) with hr'
  have hr : 0 < r := Real.exp_pos _
  have e : turnMap p l ε x =
      !₂[(p : ℝ) + 1 / 2 + r * u, turnY l a X (x 1), 1 / 2 + r * w] := rfl
  have hX' : loopPosition p (r * u) (r * w) = turnX l a X (x 1) := by
    rw [loopPosition_mul hr hg, ← hX, hr', Real.log_exp]
    ring
  obtain ⟨h1, h2⟩ := turn_neg l a X (x 1)
  rw [e]
  ext i
  fin_cases i <;> simp [turnMap, hX', loopAngle_mul hr, ← ha, h1, h2]
  · rw [← mul_assoc, hr', ← Real.exp_add]
    simp [hu]
  · rw [← mul_assoc, hr', ← Real.exp_add]
    simp [hw]

theorem turnMap_eq_self_of_notMem (hl : p ≤ l) (ε : ℝ) {x : V} (hx : x ∉ slotBox p) :
    turnMap p l ε x = x := by
  refine turnMap_eq_self (by_contra fun h => hx ?_)
  obtain ⟨-, hg, hy⟩ := loopGauge_of_discBump hl h
  have hR := le_loopGauge (x 0 - ((p : ℝ) + 1 / 2)) (x 2 - 1 / 2)
  have h0 := Real.abs_le_sqrt (show (x 0 - ((p : ℝ) + 1 / 2)) ^ 2 ≤
    (x 0 - ((p : ℝ) + 1 / 2)) ^ 2 + (x 2 - 1 / 2) ^ 2 by nlinarith)
  have h2 := Real.abs_le_sqrt (show (x 2 - 1 / 2) ^ 2 ≤
    (x 0 - ((p : ℝ) + 1 / 2)) ^ 2 + (x 2 - 1 / 2) ^ 2 by nlinarith)
  have a0 := abs_le.1 (h0.trans (hR.trans (by linarith : _ ≤ (5 / 16 : ℝ))))
  have a2 := abs_le.1 (h2.trans (hR.trans (by linarith : _ ≤ (5 / 16 : ℝ))))
  exact ⟨⟨by linarith [a0.1, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)], by linarith [a0.2]⟩,
    abs_le.1 hy.le, by linarith [a2.1], by linarith [a2.2]⟩

theorem contDiff_turnMap (hl : p ≤ l) (ε : ℝ) : ContDiff ℝ ∞ (turnMap p l ε) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : V => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  set u : V → ℝ := fun x => x 0 - ((p : ℝ) + 1 / 2) with hu
  set w : V → ℝ := fun x => x 2 - 1 / 2 with hw
  have hus : ContDiff ℝ ∞ u := (hp 0).sub contDiff_const
  have hws : ContDiff ℝ ∞ w := (hp 2).sub contDiff_const
  set R : V → ℝ := fun x => √(u x ^ 2 + w x ^ 2) with hR
  have hRc : Continuous R := ((hus.continuous.pow 2).add (hws.continuous.pow 2)).sqrt
  rcases eq_or_ne (R x₀) 0 with h0 | h0
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ x in 𝓝 x₀, 4 * R x < Real.exp ((p : ℝ) - (l + 3)) :=
      (isOpen_lt (continuous_const.mul hRc) continuous_const).eventually_mem
        (show 4 * R x₀ < _ by rw [h0, mul_zero]; exact Real.exp_pos _)
    filter_upwards [hev] with x hx
    refine turnMap_eq_self (discBump_of_far _ ?_)
    show 19 / 20 ≤ |loopPosition p (u x) (w x) - pairMiddle l|
    have hlp : (p : ℝ) ≤ l := by exact_mod_cast hl
    rw [loopPosition, pairMiddle]
    rcases (loopGauge_nonneg (u x) (w x)).eq_or_lt with e | e
    · rw [← e]
      exact le_abs.2 (.inr (by simp; linarith))
    · refine le_abs.2 (.inl ?_)
      have := Real.log_lt_log (by positivity)
        (show 4 * loopGauge (u x) (w x) < Real.exp ((p : ℝ) - (l + 3)) by
          linarith [loopGauge_le (u x) (w x)])
      rw [Real.log_exp] at this
      linarith
  have hne : u x₀ ^ 2 + w x₀ ^ 2 ≠ 0 := fun e => h0 (by simp [R, e])
  have hRs : ContDiffAt ℝ ∞ R x₀ := ((hus.pow 2).add (hws.pow 2)).contDiffAt.sqrt hne
  have hshape : ContDiffAt ℝ ∞ (fun x => shapeFactor (-u x / R x)) x₀ :=
    contDiff_shapeFactor.contDiffAt.comp x₀ (hus.neg.contDiffAt.div hRs h0)
  have hsp : 0 < shapeFactor (-u x₀ / R x₀) :=
    zero_lt_one.trans_le (shapeFactor_mem (neg_div_le_one _ _)).1
  have hgp : 0 < loopGauge (u x₀) (w x₀) :=
    div_pos ((Real.sqrt_nonneg _).lt_of_ne (Ne.symm h0)) hsp
  have hX : ContDiffAt ℝ ∞ (fun x => loopPosition p (u x) (w x)) x₀ :=
    contDiffAt_const.sub ((contDiffAt_const.mul (hRs.div hshape hsp.ne')).log (by
      simpa [loopGauge, R] using hgp.ne'))
  have hA : ContDiffAt ℝ ∞ (fun x => loopAngle p (u x) (w x)) x₀ := by
    rcases lt_or_ge (u x₀) 0 with hn | hn
    · have hz : ContDiffAt ℝ ∞
          (fun x => 1 / 2 + 6 * ((p : ℝ) + 1) * (w x / -u x)) x₀ :=
        contDiffAt_const.add (contDiffAt_const.mul
          (hws.contDiffAt.div hus.neg.contDiffAt (neg_ne_zero.2 hn.ne)))
      refine (contDiff_bandAngle.contDiffAt.comp x₀ hz).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hus.continuous continuous_const).eventually_mem hn] with x hx
      exact if_pos hx
    · refine (contDiffAt_const (c := Real.pi)).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ x in 𝓝 x₀, 0 < u x ∨ |u x| < |w x| := by
        refine IsOpen.eventually_mem ((isOpen_lt continuous_const hus.continuous).union
          (isOpen_lt hus.continuous.abs hws.continuous.abs)) ?_
        rcases hn.eq_or_lt with e | e
        · refine .inr (show |u x₀| < |w x₀| from ?_)
          rw [← e, abs_zero]
          exact abs_pos.2 fun h => hne (by rw [← e, h]; ring)
        · exact .inl e
      filter_upwards [hev] with x hx
      rcases le_or_gt 0 (u x) with hs | hs
      · exact if_neg hs.not_gt
      · rw [loopAngle, if_pos hs]
        refine bandAngle_of_notMem fun hm => ?_
        have hw1 : |u x| < |w x| := hx.resolve_left hs.not_gt
        have hq : 1 < |w x / -u x| := by
          rwa [abs_div, abs_neg, one_lt_div (abs_pos.2 hs.ne)]
        have hm' : |6 * ((p : ℝ) + 1) * (w x / -u x)| < 1 := abs_lt.2
          ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 * ((p : ℝ) + 1))] at hm'
        nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hy : ContDiffAt ℝ ∞ (fun x : V => x 1) x₀ := (hp 1).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun x =>
      ε * loopAngle p (u x) (w x) * discBump (pairDistance l (loopPosition p (u x) (w x)) (x 1)))
      x₀ :=
    (contDiffAt_const.mul hA).mul (contDiffAt_const.sub ((smoothTransition.contDiff.contDiffAt).comp
      x₀ (((((hX.sub contDiffAt_const).pow 2).add (hy.pow 2)).sub contDiffAt_const).mul
        contDiffAt_const)))
  have hTX : ContDiffAt ℝ ∞ (fun x => turnX l (ε * loopAngle p (u x) (w x))
      (loopPosition p (u x) (w x)) (x 1)) x₀ :=
    (contDiffAt_const.add ((hX.sub contDiffAt_const).mul hd.cos)).add (hy.mul hd.sin)
  have hr := (hX.sub hTX).exp
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [turnMap]
  · exact contDiffAt_const.add (hr.mul hus.contDiffAt)
  · exact ((hX.sub contDiffAt_const).neg.mul hd.sin).add (hy.mul hd.cos)
  · exact contDiffAt_const.add (hr.mul hws.contDiffAt)

/-- The turn as a diffeomorphism, forwards for `ε = 1`. -/
def loopTurn (hl : p ≤ l) (ε : ℝ) : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V where
  toFun := turnMap p l ε
  invFun := turnMap p l (-ε)
  left_inv := turnMap_neg hl ε
  right_inv x := by simpa using turnMap_neg hl (-ε) x
  contMDiff_toFun := (contDiff_turnMap hl ε).contMDiff
  contMDiff_invFun := (contDiff_turnMap hl (-ε)).contMDiff

theorem loopTurn_eq_self (hl : p ≤ l) (ε : ℝ) {x : V} (hx : x ∉ slotBox p) :
    loopTurn hl ε x = x :=
  turnMap_eq_self_of_notMem hl ε hx

theorem turnMap_tracedChart (hl : p ≤ l) (ε : ℝ) {v : V} (hv : v 2 ∈ Icc (0 : ℝ) 1) :
    turnMap p l ε (tracedChart p v) = tracedChart p (sectorTurn l ε v) := by
  set s := (v 2 - 1 / 2) / (6 * ((p : ℝ) + 1)) with hs'
  set r := tracedRadius p (v 0) with hr'
  have hden : (0 : ℝ) < 6 * ((p : ℝ) + 1) := by positivity
  have hr : 0 < r := tracedRadius_pos _
  have hs : |s| ≤ 1 / 12 := by
    rw [hs', abs_div, abs_of_pos hden, div_le_iff₀ hden]
    nlinarith [abs_le.2 (⟨by linarith [hv.1], by linarith [hv.2]⟩ :
      -(1 / 2) ≤ v 2 - 1 / 2 ∧ v 2 - 1 / 2 ≤ 1 / 2), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hu : tracedChart p v 0 - ((p : ℝ) + 1 / 2) = -r := by simp [tracedChart, r]
  have hw : tracedChart p v 2 - 1 / 2 = r * s := by simp [tracedChart, r, s]
  have hA : loopAngle p (-r) (r * s) = bandAngle (v 2) := by
    rw [loopAngle, if_pos (by linarith), neg_neg, mul_div_cancel_left₀ _ hr.ne', hs',
      mul_div_cancel₀ _ hden.ne']
    congr 1
    ring
  have hlp : (p : ℝ) ≤ l := by exact_mod_cast hl
  rcases lt_or_ge (v 0) ((p : ℝ) + 1 / 8) with hx | hx
  · have hfar : discBump (pairDistance l (loopPosition p (-r) (r * s)) (v 1)) = 0 := by
      refine discBump_of_far _ (le_abs.2 (.inr ?_))
      rw [loopPosition, loopGauge_sector hr hs, pairMiddle]
      have h1 : Real.exp ((p : ℝ) - (p + 1 / 8)) / 4 ≤ r := by
        rw [← tracedRadius_of_ge (p := p) le_rfl]
        exact ((strictAnti_tracedRadius p).antitone hx.le)
      have h2 := Real.log_le_log (Real.exp_pos _)
        (show Real.exp ((p : ℝ) - (p + 1 / 8)) ≤ 4 * r by linarith)
      rw [Real.log_exp] at h2
      linarith
    rw [turnMap_eq_self (by rw [hu, hw, show tracedChart p v 1 = v 1 by simp [tracedChart]]
                            exact hfar)]
    congr 1
    obtain ⟨h0, h1⟩ := turn_of_zero (l := l) (a := ε * bandAngle (v 2)) (x := v 0) (y := v 1)
      (by rw [discBump_of_far (v 1) (le_abs.2 (.inr (by rw [pairMiddle]; linarith))), mul_zero])
    ext i
    fin_cases i <;> simp [sectorTurn, h0, h1]
  have hX : loopPosition p (-r) (r * s) = v 0 := loopPosition_of_eq hx (loopGauge_sector hr hs)
  set X' := turnX l (ε * bandAngle (v 2)) (v 0) (v 1) with hX'
  have hX'p : (p : ℝ) + 1 / 8 ≤ X' := by
    by_cases hb : discBump (pairDistance l (v 0) (v 1)) = 0
    · rw [hX', (turn_of_zero (by rw [hb, mul_zero])).1]
      exact hx
    · rw [← pairDistance_turn l (ε * bandAngle (v 2))] at hb
      have := abs_lt.1 (not_le.1 fun hh => hb (discBump_of_far _ hh) :
        |X' - pairMiddle l| < 19 / 20)
      rw [pairMiddle] at this
      linarith [this.1]
  have hscale : Real.exp (v 0 - X') * r = tracedRadius p X' := by
    rw [hr', tracedRadius_of_ge hx, tracedRadius_of_ge hX'p, ← mul_div_assoc, ← Real.exp_add]
    ring_nf
  ext i
  fin_cases i <;> simp only [turnMap, hu, hw, hX, hA,
    show tracedChart p v 1 = v 1 by simp [tracedChart]]
  · simp [tracedChart, sectorTurn, ← hX', hscale]
    ring
  · simp [tracedChart, sectorTurn]
  · simp [tracedChart, sectorTurn, ← hX', ← mul_assoc, hscale, s]

/-- In the coordinates of the sector the turn is the turn of the sector. -/
theorem loopTurn_tracedChart (hl : p ≤ l) (ε : ℝ) {v : V} (hv : v 2 ∈ Icc (0 : ℝ) 1) :
    loopTurn hl ε (tracedChart p v) = tracedChart p (sectorTurn l ε v) :=
  turnMap_tracedChart hl ε hv

/-- The points on the slots of the open positions stay. -/
theorem loopTurn_open (hl : p ≤ l) (ε : ℝ) {q : ℕ} (hq : q < p) (z : ℝ) :
    loopTurn hl ε !₂[(q : ℝ) + 1, 0, z] = !₂[(q : ℝ) + 1, 0, z] := by
  refine turnMap_eq_self (discBump_of_far _ (le_abs.2 (.inr ?_)))
  have hq' : (q : ℝ) + 1 ≤ p := by exact_mod_cast hq
  have hlp : (p : ℝ) ≤ l := by exact_mod_cast hl
  simp [loopPosition, pairMiddle]
  set u := (q : ℝ) + 1 - ((p : ℝ) + 2⁻¹)
  have h1 : 1 / 2 ≤ √(u ^ 2 + (z - 2⁻¹) ^ 2) :=
    (show 1 / 2 ≤ |u| by rw [abs_of_nonpos] <;> simp [u] <;> linarith).trans
      (Real.abs_le_sqrt (by nlinarith))
  have h2 := le_loopGauge u (z - 2⁻¹)
  have h3 := Real.log_nonneg (show 1 ≤ 4 * loopGauge u (z - 2⁻¹) by linarith)
  linarith

/-- The turn keeps the band of the sector. -/
theorem turnMap_mem_band (hl : p ≤ l) (ε : ℝ) {x : V}
    (hx : x ∈ tracedChart p '' {v | v 2 ∈ Ioo (0 : ℝ) 1}) :
    turnMap p l ε x ∈ tracedChart p '' {v | v 2 ∈ Ioo (0 : ℝ) 1} := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨sectorTurn l ε v, by simpa [sectorTurn] using hv,
    (turnMap_tracedChart hl ε (Ioo_subset_Icc_self hv)).symm⟩

theorem turnMap_mem_returnLoop (hl : p ≤ l) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {q : ℕ} (hq : p ≤ q)
    {x : V} (hx : x ∈ returnLoop p q) :
    turnMap p l ε x ∈ returnLoop p (Equiv.swap l (l + 1) q) := by
  obtain ⟨⟨θ, -, rfl⟩, hband⟩ := hx
  refine ⟨⟨θ, mem_univ _, ?_⟩, fun hm => hband ?_⟩
  swap
  · simpa [turnMap_neg hl ε] using turnMap_mem_band hl (-ε) hm
  set q' := Equiv.swap l (l + 1) q with hq'def
  set r := tracedRadius p ((q : ℝ) + 1) with hr'
  have hr : 0 < r := tracedRadius_pos _
  have hqp : (p : ℝ) ≤ q := by exact_mod_cast hq
  have hA : loopAngle p (r * loopShape θ * Real.cos θ) (r * loopShape θ * Real.sin θ) =
      Real.pi := by
    set u := r * loopShape θ * Real.cos θ with hu
    set w := r * loopShape θ * Real.sin θ with hw
    rw [loopAngle]
    split_ifs with hneg
    swap
    · rfl
    refine bandAngle_of_notMem fun hz => hband ?_
    set z := 1 / 2 + 6 * ((p : ℝ) + 1) * (w / -u) with hz'
    have hden : (0 : ℝ) < 6 * ((p : ℝ) + 1) := by positivity
    have hs : (z - 1 / 2) / (6 * ((p : ℝ) + 1)) = w / -u := by
      rw [hz', add_sub_cancel_left, mul_div_cancel_left₀ _ hden.ne']
    have hsa : |w / -u| ≤ 1 / 12 := by
      rw [← hs, abs_div, abs_of_pos hden, div_le_iff₀ hden]
      nlinarith [abs_le.2 (⟨by linarith [hz.1], by linarith [hz.2]⟩ :
        -(1 / 2) ≤ z - 1 / 2 ∧ z - 1 / 2 ≤ 1 / 2), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    have hru : -u = r := by
      have h := loopGauge_sector (neg_pos.2 hneg) hsa
      rw [neg_neg, mul_div_cancel₀ _ (neg_ne_zero.2 hneg.ne), hu, hw, loopGauge_loop hr] at h
      linarith
    refine ⟨!₂[(q : ℝ) + 1, 0, z], by simpa using hz, ?_⟩
    ext i
    fin_cases i <;> simp [tracedChart, loopPoint, ← hr', ← hu, ← hw]
    · linarith
    · rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, hs, ← hru, mul_div_cancel₀ _ (neg_ne_zero.2 hneg.ne)]
  have hX : loopPosition p (r * loopShape θ * Real.cos θ) (r * loopShape θ * Real.sin θ) =
      (q : ℝ) + 1 := loopPosition_of_eq (by linarith) (loopGauge_loop hr θ)
  have hcs : Real.cos (ε * Real.pi) = -1 ∧ Real.sin (ε * Real.pi) = 0 := by
    rcases hε with rfl | rfl <;> simp
  have hT : turnX l (ε * Real.pi) ((q : ℝ) + 1) 0 = (q' : ℝ) + 1 ∧
      turnY l (ε * Real.pi) ((q : ℝ) + 1) 0 = 0 := by
    rw [hq'def, Equiv.swap_apply_def]
    rcases eq_or_ne q l with h | h
    · subst h
      have hb : discBump (pairDistance q ((q : ℝ) + 1) 0) = 1 :=
        discBump_of_le (by simp [pairDistance, pairMiddle]; norm_num)
      simp [turnX, turnY, hb, hcs, pairMiddle]
      ring
    rcases eq_or_ne q (l + 1) with h' | h'
    · subst h'
      rw [if_neg h, if_pos rfl, show (((l + 1 : ℕ) : ℝ) + 1) = pairMiddle l + 1 / 2 by
        push_cast [pairMiddle]; ring]
      have hb : discBump (pairDistance l (pairMiddle l + 1 / 2) 0) = 1 :=
        discBump_of_le (by simp [pairDistance]; norm_num)
      rw [turnX, turnY, hb, mul_one, hcs.1, hcs.2]
      simp [pairMiddle]
      ring
    · have hb : discBump (pairDistance l ((q : ℝ) + 1) 0) = 0 := by
        refine discBump_of_far _ (le_abs.2 ?_)
        rw [pairMiddle]
        rcases lt_or_ge q l with hc | hc
        · have : (q : ℝ) + 1 ≤ l := by exact_mod_cast hc
          exact .inr (by linarith)
        · have : (l : ℝ) + 2 ≤ q := by exact_mod_cast (show l + 2 ≤ q by omega)
          exact .inl (by linarith)
      simp [turnX, turnY, hb, h, h']
  have hq'p : p ≤ q' := by
    rw [hq'def, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hq'p' : (p : ℝ) ≤ q' := by exact_mod_cast hq'p
  have hscale : Real.exp ((q : ℝ) + 1 - ((q' : ℝ) + 1)) * r =
      tracedRadius p ((q' : ℝ) + 1) := by
    rw [hr', tracedRadius_of_ge (by linarith), tracedRadius_of_ge (by linarith),
      ← mul_div_assoc, ← Real.exp_add]
    ring_nf
  ext i
  fin_cases i <;> simp only [turnMap, loopPoint]
  all_goals simp [hX, hA, hT, ← hscale]
  all_goals ring

/-- The turn exchanges the two loops and keeps the others. -/
theorem loopTurn_image_returnLoop (hl : p ≤ l) {q : ℕ} (hq : p ≤ q) :
    loopTurn hl 1 '' returnLoop p q = returnLoop p (Equiv.swap l (l + 1) q) := by
  refine Subset.antisymm ?_ fun y hy => ⟨turnMap p l (-1) y, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact turnMap_mem_returnLoop hl (.inl rfl) hq hx
  · have hq' : p ≤ Equiv.swap l (l + 1) q := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    simpa using turnMap_mem_returnLoop hl (.inr rfl) hq' hy
  · exact (loopTurn hl 1).apply_symm_apply y

end Canon.SlabTangle
