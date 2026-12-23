import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Ribbon
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Surface
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Order.Floor

/-!
# How the state surface turns about the knot

Read in the coordinates of the ribbon, the surface of the all-`A` state meets every small sphere of
the slope gauge in each normal plane of the knot in exactly one point. Along an upper branch and
away from the crossings this point stays below the knot; along a lower branch it makes one turn
backwards. So in these coordinates the surface winds once backwards for each crossing.

## Main definitions

* `Canon.StateSurface.Crossings.sweptSet`

## Main results

* `Canon.StateSurface.Crossings.eventually_exists_sweep`
-/

noncomputable section

open Set Filter Topology Real

namespace Canon.StateSurface

/-- A periodic step: constant outside the intervals of length `L` to the right of the integers, on
each of which it climbs linearly by one. -/
def ramp (L d : ℝ) : ℝ := d + (min 1 (Int.fract d / L) - Int.fract d)

/-- The step is continuous. -/
lemma continuous_ramp {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) : Continuous (ramp L) := by
  refine continuous_id.add (ContinuousOn.comp_fract'' (f := fun x : ℝ => min 1 (x / L) - x)
    (by fun_prop) ?_)
  rw [zero_div, min_eq_right zero_le_one, min_eq_left ((one_le_div hL).2 hL1)]
  ring

/-- The step rises by one in each period. -/
lemma ramp_add_one (L d : ℝ) : ramp L (d + 1) = ramp L d + 1 := by
  simp only [ramp, Int.fract_add_one]
  ring

/-- The step climbs linearly to the right of an integer. -/
lemma ramp_eq {L d : ℝ} (k : ℤ) (hL : 0 < L) (hL1 : L < 1) (h0 : 0 ≤ d - k) (h1 : d - k ≤ L) :
    ramp L d = k + (d - k) / L := by
  have h : Int.fract d = d - k := Int.fract_eq_iff.2 ⟨h0, by linarith, k, by ring⟩
  rw [ramp, h, min_eq_right ((div_le_one hL).2 h1)]
  ring

/-- Elsewhere the step is an integer. -/
lemma exists_ramp_eq_int {L d : ℝ} (hL : 0 < L) (h : ∀ k : ℤ, d - k ∉ Ioo 0 L) :
    ∃ m : ℤ, ramp L d = m := by
  rcases (Int.fract_nonneg d).eq_or_lt with h0 | h0
  · refine ⟨⌊d⌋, ?_⟩
    rw [ramp, ← h0, zero_div, min_eq_right zero_le_one, sub_zero, add_zero]
    linarith [Int.fract_add_floor d]
  · have hLd : L ≤ Int.fract d := not_lt.1 fun hlt => h ⌊d⌋ ⟨h0, hlt⟩
    refine ⟨⌊d⌋ + 1, ?_⟩
    rw [ramp, min_eq_left ((one_le_div hL).2 hLd), Int.fract]
    push_cast
    ring

/-- The section across the upper strand stays below it. -/
lemma im_neg_of_mem_upperSection {h : Bool → ℝ} (hh : ∀ σ, h σ ≤ -1) {u : ℝ} {x : ℂ}
    (hx : 0 < slopeGauge x) (hx1 : slopeGauge x ≤ 1)
    (hm : ((u, x.re), 1 + x.im) ∈ cornerSurface h) : x.im < 0 := by
  wlog hu : 0 ≤ u generalizing u x h
  · exact this (x := ⟨-x.re, x.im⟩) (u := -u) (h := fun σ => h (!σ)) (fun σ => hh _)
      (hx.trans_eq (slopeGauge_conjNeg _ _).symm) ((slopeGauge_conjNeg _ _).trans_le hx1)
      (mem_cornerSurface_neg.1 (by rwa [neg_neg, neg_neg])) (by linarith [not_le.1 hu])
  obtain ⟨b1, b2, -⟩ := bounds_of_slopeGauge_le hx1
  obtain ⟨hw, hv⟩ := (mem_upperSection_iff hh hu (by linarith) b2).1 hm
  refine hw.lt_of_ne fun h0 => hx.ne' ?_
  have : x.re = 0 := by rw [hv, h0]; simp [upperOffset]
  simp [slopeGauge_apply, h0, this]

/-- The section across the lower strand lies on the side of the strand's parameter, above it over
the crossing and below it from the ends of the band on. -/
lemma lowerSection_bounds {h : Bool → ℝ} (hh : ∀ σ, h σ ≤ -2) {v : ℝ} {x : ℂ}
    (hx : 0 < slopeGauge x) (hx1 : slopeGauge x ≤ 1 / 2)
    (hm : ((x.re, v), -1 + x.im) ∈ cornerSurface h) :
    0 ≤ v * x.re ∧ (v = 0 → 0 < x.im) ∧ (1 ≤ |v| → x.im < 0) := by
  wlog hv : 0 ≤ v generalizing v x h
  · have := this (x := ⟨-x.re, x.im⟩) (v := -v) (h := fun σ => h (!σ)) (fun σ => hh _)
      (hx.trans_eq (slopeGauge_conjNeg _ _).symm) ((slopeGauge_conjNeg _ _).trans_le hx1)
      (mem_cornerSurface_neg.1 (by rwa [neg_neg, neg_neg])) (by linarith [not_le.1 hv])
    simpa [abs_neg] using this
  obtain ⟨b1, b2, b3⟩ := bounds_of_slopeGauge_le hx1
  obtain ⟨hu, hc⟩ := (mem_lowerSection_iff hh hv (by linarith) (by linarith) (by linarith)).1 hm
  refine ⟨mul_nonneg hv hu, fun h0 => ?_, fun h1 => ?_⟩
  · subst h0
    rcases hc with ⟨hw, -, e⟩ | ⟨e, -⟩
    · refine hw.lt_of_ne fun h0 => hx.ne' ?_
      rw [zero_mul, mul_eq_zero] at e
      obtain e | e := e
      · simp [slopeGauge_apply, ← h0, e]
      · linarith
    · rw [sub_zero, max_eq_left zero_le_one] at e
      rw [e] at b1
      norm_num at b1
  · rw [abs_of_nonneg hv] at h1
    rcases hc with ⟨hw, hs, e⟩ | ⟨e, hwu⟩
    · obtain rfl : v = 1 := by linarith
      have hre : x.re = 0 := by linarith
      refine absurd ?_ hx.ne'
      rw [hre] at e
      simp [slopeGauge_apply, hre, show x.im = 0 by linarith]
    · rw [max_eq_right (by linarith)] at e
      refine lt_of_le_of_ne (by linarith) fun h0 => hx.ne' ?_
      simp [slopeGauge_apply, h0, e]

namespace Crossings

variable {D : LinkDiagram} {K : Knot} (X : Crossings D K.1)

/-- The surface read in the coordinates of the ribbon. -/
def sweptSet : Set (Circle × ℂ) :=
  {p | planeHeightHomeomorph.symm (X.ribbonMap p) ∈ X.stateSurface}

/-- The surface in the coordinates, over the parameters of the knot. -/
lemma exp_mem_sweptSet_iff {t : ℝ} {x : ℂ} :
    (Circle.exp (2 * π * t), x) ∈ X.sweptSet ↔
      (X.ribbon (t, x.re), K.curve t 2 + x.im) ∈ X.stateSurface := by
  simp [sweptSet, ribbonMap_exp]

/-- The surface read in the coordinates is closed. -/
lemma isClosed_sweptSet (hfree : ∀ i, ∃ y, X.comp y = i) : IsClosed X.sweptSet :=
  (X.isClosed_stateSurface hfree).preimage
    (planeHeightHomeomorph.symm.continuous.comp X.continuous_ribbonMap)

/-- The surface over the plane across an upper branch. -/
lemma mem_sweptSet_upper_iff (c : Fin D.numCrossings) (k : ℤ) {u : ℝ} (hu : |u| ≤ 5 / 2) {x : ℂ}
    (hre : |x.re| < 3) (him : -3 < x.im) :
    (Circle.exp (2 * π * (X.time (c, true) + D.sign c * (X.radius * u) + k)), x) ∈ X.sweptSet ↔
      ((u, -((D.sign c : ℝ) * x.re)), 1 + x.im) ∈
        cornerSurface fun σ => X.depth (cornerSlot c σ) := by
  have hs : |(D.sign c : ℝ)| = 1 := by
    cases hb : D.isPositive c <;> simp [LinkDiagram.sign, hb]
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have hd : |(D.sign c : ℝ) * (X.radius * u)| ≤ 3 * X.radius := by
    rw [abs_mul, abs_mul, hs, abs_of_pos X.radius_pos, one_mul]
    nlinarith [X.radius_pos]
  rw [exp_mem_sweptSet_iff, X.ribbon_upper c hu k, X.curve_two_eq (c, true) hd k, if_pos rfl,
    X.mem_stateSurface_square_iff ⟨⟨by linarith, by linarith⟩, abs_lt.1 ?_⟩ (by linarith)]
  rwa [abs_neg, abs_mul, hs, one_mul]

/-- The surface over the plane across a lower branch. -/
lemma mem_sweptSet_lower_iff (c : Fin D.numCrossings) (k : ℤ) {v : ℝ} (hv : |v| ≤ 5 / 2) {x : ℂ}
    (hre : |x.re| < 3) (him : -1 < x.im) :
    (Circle.exp (2 * π * (X.time (c, false) - X.radius * v + k)), x) ∈ X.sweptSet ↔
      ((-x.re, v), -1 + x.im) ∈ cornerSurface fun σ => X.depth (cornerSlot c σ) := by
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have hd : |-(X.radius * v)| ≤ 3 * X.radius := by
    rw [abs_neg, abs_mul, abs_of_pos X.radius_pos]
    nlinarith [X.radius_pos]
  have hh : K.curve (X.time (c, false) - X.radius * v + k) 2 = -1 := by
    simpa [sub_eq_add_neg] using X.curve_two_eq (c, false) hd k
  obtain ⟨hre1, hre2⟩ := abs_lt.1 hre
  rw [exp_mem_sweptSet_iff, X.ribbon_lower c hv k, hh,
    X.mem_stateSurface_square_iff ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
      (by linarith)]

/-- A half turn back during each passage under a crossing, as an angle. -/
def turning (t : ℝ) : ℝ :=
  -(π / 2) - 2 * π * ∑ c, ramp (2 * X.radius) (t - X.time (c, false) + X.radius)

/-- The angle is continuous. -/
lemma continuous_turning : Continuous X.turning :=
  continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun c _ => by
    have : Nonempty (Fin D.numCrossings) := ⟨c⟩
    exact (continuous_ramp (by linarith [X.radius_pos])
      (by linarith [X.six_mul_radius_lt_one, X.radius_pos])).comp (by fun_prop)))

/-- In one period the angle goes one turn back for each crossing. -/
lemma turning_add_one (t : ℝ) : X.turning (t + 1) = X.turning t - 2 * π * D.numCrossings := by
  simp only [turning, show ∀ c, t + 1 - X.time (c, false) + X.radius =
    t - X.time (c, false) + X.radius + 1 from fun c => by ring, ramp_add_one,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  ring

/-- The step of a crossing is whole away from its lower branch. -/
lemma exists_ramp_time_eq_int {t : ℝ} {c : Fin D.numCrossings}
    (h : ∀ k : ℤ, X.radius ≤ |t - X.time (c, false) - k|) :
    ∃ m : ℤ, ramp (2 * X.radius) (t - X.time (c, false) + X.radius) = m :=
  exists_ramp_eq_int (by linarith [X.radius_pos]) fun k hk =>
    (h k).not_gt (abs_lt.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩)

/-- Away from the lower branches the angle points down. -/
lemma exp_turning_eq {t : ℝ} (h : ∀ c (k : ℤ), X.radius ≤ |t - X.time (c, false) - k|) :
    Circle.exp (X.turning t) = Circle.exp (-(π / 2)) := by
  choose m hm using fun c => X.exists_ramp_time_eq_int (h c)
  refine Circle.exp_eq_exp.2 ⟨-∑ c, m c, ?_⟩
  simp only [turning, hm]
  push_cast
  ring

/-- Under a crossing the angle turns from below through above to below. -/
lemma exp_turning_lower (c : Fin D.numCrossings) (k : ℤ) {v : ℝ} (hv : |v| ≤ 1) :
    Circle.exp (X.turning (X.time (c, false) - X.radius * v + k)) =
      Circle.exp (π / 2 + π * v) := by
  have : Nonempty (Fin D.numCrossings) := ⟨c⟩
  have hr := X.radius_pos
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  set t := X.time (c, false) - X.radius * v + k with ht
  have hne : ∀ d, d ≠ c → ∀ l : ℤ, X.radius ≤ |t - X.time (d, false) - l| := fun d hd l => by
    by_contra hlt
    refine hd (congrArg Prod.fst (X.eq_of_near (x := (d, false)) (y := (c, false)) (k := l)
      (l := k) (t := t) (by linarith [not_le.1 hlt]) ?_))
    rw [show t - X.time (c, false) - k = -(X.radius * v) by rw [ht]; ring, abs_neg, abs_mul,
      abs_of_pos hr]
    nlinarith
  choose! m hm using fun d (hd : d ≠ c) => X.exists_ramp_time_eq_int (hne d hd)
  have hc : ramp (2 * X.radius) (t - X.time (c, false) + X.radius) = k + (1 - v) / 2 := by
    rw [ramp_eq k (by linarith) (by linarith [X.six_mul_radius_lt_one]) (by rw [ht]; nlinarith)
      (by rw [ht]; nlinarith), ht]
    field_simp
    ring
  refine Circle.exp_eq_exp.2 ⟨-(k + (∑ d ∈ Finset.univ.erase c, m d) + 1), ?_⟩
  rw [turning, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), hc,
    Finset.sum_congr rfl fun d hd => hm d (Finset.ne_of_mem_erase hd)]
  push_cast
  ring

/-- Away from the lower branches it suffices to lie below the strand not to be opposite to the
angle. -/
lemma div_norm_ne_neg_of_im_neg {t : ℝ} {x : ℂ}
    (h : ∀ c (k : ℤ), X.radius ≤ |t - X.time (c, false) - k|) (hx : x.im < 0) :
    x / (‖x‖ : ℂ) ≠ -(Circle.exp (X.turning t) : ℂ) := by
  intro e
  have h1 := congrArg Complex.im e
  rw [X.exp_turning_eq h] at h1
  simp [Complex.div_ofReal_im] at h1
  have : x.im / ‖x‖ < 0 := div_neg_of_neg_of_pos hx (norm_pos_iff.2 fun h0 => by simp [h0] at hx)
  linarith

/-- Near an upper visit the lower branches are a radius away. -/
lemma radius_le_of_upper (c d : Fin D.numCrossings) (k l : ℤ) {u : ℝ} (hu : |u| ≤ 5 / 2) :
    X.radius ≤ |X.time (c, true) + D.sign c * (X.radius * u) + k - X.time (d, false) - l| := by
  have hs : |(D.sign c : ℝ)| = 1 := by
    cases hb : D.isPositive c <;> simp [LinkDiagram.sign, hb]
  refine not_lt.1 fun hlt => ?_
  have h : (d, false) = (c, true) := X.eq_of_near (k := l) (l := k)
    (hlt.le.trans (by linarith [X.radius_pos])) (by
      rw [show X.time (c, true) + D.sign c * (X.radius * u) + k - X.time (c, true) - k =
        D.sign c * (X.radius * u) by ring, abs_mul, abs_mul, hs, abs_of_pos X.radius_pos, one_mul]
      nlinarith [X.radius_pos])
  simp at h

/-- Past the ends of the band of a lower visit the lower branches are a radius away. -/
lemma radius_le_of_lower (c d : Fin D.numCrossings) (k l : ℤ) {v : ℝ} (hv : |v| ≤ 5 / 2)
    (hv1 : 1 ≤ |v|) :
    X.radius ≤ |X.time (c, false) - X.radius * v + k - X.time (d, false) - l| := by
  have hr := X.radius_pos
  refine not_lt.1 fun hlt => ?_
  obtain rfl : d = c := congrArg Prod.fst (X.eq_of_near (x := (d, false)) (y := (c, false))
    (k := l) (l := k) (hlt.le.trans (by linarith)) (by
      rw [show X.time (c, false) - X.radius * v + k - X.time (c, false) - k = -(X.radius * v) by
        ring, abs_neg, abs_mul, abs_of_pos hr]
      nlinarith))
  have : Nonempty (Fin D.numCrossings) := ⟨d⟩
  rw [show X.time (d, false) - X.radius * v + k - X.time (d, false) - l =
    ((k - l : ℤ) : ℝ) - X.radius * v by push_cast; ring] at hlt
  have hkl : k - l = 0 := by
    obtain ⟨a1, a2⟩ := abs_lt.1 hlt
    obtain ⟨a3, a4⟩ := abs_le.1 hv
    have h6 := X.six_mul_radius_lt_one
    have : |((k - l : ℤ) : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    rw [← Int.cast_abs] at this
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hkl, Int.cast_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hr] at hlt
  nlinarith

/-- Across an upper branch the surface meets each small sphere of the gauge once, below the
strand. -/
lemma existsUnique_swept_upper (c : Fin D.numCrossings) (k : ℤ) {u r : ℝ} (hu : |u| ≤ 5 / 2)
    (hr : 0 < r) (hr2 : r ≤ 1 / 2) {t : ℝ}
    (ht : t = X.time (c, true) + D.sign c * (X.radius * u) + k) :
    (∃! x, slopeGauge x = r ∧ (Circle.exp (2 * π * t), x) ∈ X.sweptSet) ∧
      ∀ x, slopeGauge x = r → (Circle.exp (2 * π * t), x) ∈ X.sweptSet →
        x / (‖x‖ : ℂ) ≠ -(Circle.exp (X.turning t) : ℂ) := by
  subst ht
  have hh : ∀ σ, X.depth (cornerSlot c σ) ≤ -1 := fun σ => (X.depth_le _).trans (by norm_num)
  have hs : |(D.sign c : ℝ)| = 1 := by
    cases hb : D.isPositive c <;> simp [LinkDiagram.sign, hb]
  have hss : ∀ a : ℝ, -((D.sign c : ℝ) * -((D.sign c : ℝ) * a)) = a := fun a => by
    rw [mul_neg, ← mul_assoc, sign_mul_self, one_mul, neg_neg]
  have hflip : ∀ x : ℂ, slopeGauge ⟨-((D.sign c : ℝ) * x.re), x.im⟩ = slopeGauge x := fun x => by
    simp [slopeGauge_apply, abs_mul, hs]
  have hiff : ∀ x, slopeGauge x = r → _ := fun x hx => by
    obtain ⟨b1, b2, -⟩ := bounds_of_slopeGauge_le hx.le
    exact X.mem_sweptSet_upper_iff c k hu (x := x) (by linarith) (by linarith)
  refine ⟨?_, fun x hx hm => X.div_norm_ne_neg_of_im_neg
    (fun d l => X.radius_le_of_upper c d k l hu)
    (im_neg_of_mem_upperSection hh (x := ⟨-((D.sign c : ℝ) * x.re), x.im⟩)
      (hr.trans_eq ((hflip x).trans hx).symm) (by linarith [(hflip x).trans hx])
      ((hiff x hx).1 hm))⟩
  obtain ⟨x, ⟨hx, hm⟩, huniq⟩ := existsUnique_upperSection hh (u := u) hr.le (by linarith)
  refine ⟨⟨-((D.sign c : ℝ) * x.re), x.im⟩, ⟨(hflip x).trans hx,
    (hiff _ ((hflip x).trans hx)).2 (by rwa [hss])⟩, fun y ⟨hy, hym⟩ => ?_⟩
  rw [← huniq ⟨-((D.sign c : ℝ) * y.re), y.im⟩ ⟨(hflip y).trans hy, (hiff y hy).1 hym⟩]
  exact Complex.ext (hss _).symm rfl

/-- Across a lower branch the surface meets each small sphere of the gauge once, on the side of
the strand to which the angle points or below it. -/
lemma existsUnique_swept_lower (c : Fin D.numCrossings) (k : ℤ) {v r : ℝ} (hv : |v| ≤ 5 / 2)
    (hr : 0 < r) (hr2 : r ≤ 1 / 2) {t : ℝ} (ht : t = X.time (c, false) - X.radius * v + k) :
    (∃! x, slopeGauge x = r ∧ (Circle.exp (2 * π * t), x) ∈ X.sweptSet) ∧
      ∀ x, slopeGauge x = r → (Circle.exp (2 * π * t), x) ∈ X.sweptSet →
        x / (‖x‖ : ℂ) ≠ -(Circle.exp (X.turning t) : ℂ) := by
  subst ht
  have hh : ∀ σ, X.depth (cornerSlot c σ) ≤ -2 := fun σ => X.depth_le _
  have hflip : ∀ x : ℂ, slopeGauge ⟨-x.re, x.im⟩ = slopeGauge x := fun x => slopeGauge_conjNeg _ _
  have hiff : ∀ x, slopeGauge x = r → _ := fun x hx => by
    obtain ⟨b1, b2, -⟩ := bounds_of_slopeGauge_le hx.le
    exact X.mem_sweptSet_lower_iff c k hv (x := x) (by linarith) (by linarith)
  refine ⟨?_, fun x hx hm => ?_⟩
  · obtain ⟨x, ⟨hx, hm⟩, huniq⟩ := existsUnique_lowerSection hh (v := v) hr.le hr2
    refine ⟨⟨-x.re, x.im⟩, ⟨(hflip x).trans hx,
      (hiff _ ((hflip x).trans hx)).2 (by rwa [neg_neg])⟩, fun y ⟨hy, hym⟩ => ?_⟩
    rw [← huniq ⟨-y.re, y.im⟩ ⟨(hflip y).trans hy, (hiff y hy).1 hym⟩]
    simp
  · obtain ⟨hside, h0, h1⟩ := lowerSection_bounds hh (x := ⟨-x.re, x.im⟩)
      (hr.trans_eq ((hflip x).trans hx).symm) (((hflip x).trans hx).trans_le hr2)
      ((hiff x hx).1 hm)
    rcases le_or_gt 1 |v| with hv1 | hv1
    · exact X.div_norm_ne_neg_of_im_neg (fun d l => X.radius_le_of_lower c d k l hv hv1) (h1 hv1)
    intro e
    rw [X.exp_turning_lower c k hv1.le, Circle.coe_exp] at e
    have hn : 0 < ‖x‖ :=
      norm_pos_iff.2 fun h0 => by simp [h0, slopeGauge.map_zero] at hx; linarith
    have ere := congrArg Complex.re e
    have eim := congrArg Complex.im e
    simp only [Complex.neg_re, Complex.neg_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Real.cos_add,
      Real.sin_add, cos_pi_div_two, sin_pi_div_two, zero_mul, one_mul, zero_sub, add_zero,
      neg_neg] at ere eim
    rw [div_eq_iff hn.ne'] at ere eim
    simp only at hside h0
    obtain ⟨hv1, hv2⟩ := abs_lt.1 hv1
    rcases lt_trichotomy v 0 with hlt | rfl | hgt
    · have := sin_neg_of_neg_of_neg_pi_lt (x := π * v) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
      nlinarith [mul_neg_of_neg_of_pos this hn]
    · have := h0 rfl
      simp at eim
      linarith
    · have := sin_pos_of_pos_of_lt_pi (x := π * v) (by positivity) (by nlinarith [pi_pos])
      nlinarith [mul_pos this hn]

/-- Away from the visits the surface meets each small sphere of the gauge once, straight below
the knot. -/
lemma existsUnique_swept_far (hfree : ∀ i, ∃ y, X.comp y = i) {t r δ : ℝ} (hr : 0 < r)
    (hr2 : r ≤ 1 / 2) (hrδ : r ≤ δ)
    (hfar : ∀ t ∈ X.farParams, ∀ a, |a| < δ →
      (∀ c, X.ribbon (t, a) ∉ X.square c '' (Icc (-(3 / 2)) (3 / 2) ×ˢ Icc (-(3 / 2)) (3 / 2))) ∧
        ∀ t', X.ribbon (t, a) = K.shadow t' → a = 0)
    (ht : ∀ y (k : ℤ), 5 / 2 * X.radius < |t - X.time y - k|) :
    (∃! x, slopeGauge x = r ∧ (Circle.exp (2 * π * t), x) ∈ X.sweptSet) ∧
      ∀ x, slopeGauge x = r → (Circle.exp (2 * π * t), x) ∈ X.sweptSet →
        x / (‖x‖ : ℂ) ≠ -(Circle.exp (X.turning t) : ℂ) := by
  have htf : t ∈ X.farParams := fun y l => by linarith [ht y l, X.radius_pos]
  let i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
  have hiff : ∀ x : ℂ, slopeGauge x = r →
      ((Circle.exp (2 * π * t), x) ∈ X.sweptSet ↔ x.re = 0 ∧ x.im ≤ 0) := fun x hx => by
    obtain ⟨b1, b2, -⟩ := bounds_of_slopeGauge_le hx.le
    obtain ⟨hout, honly⟩ := hfar t htf x.re (by linarith)
    have hlo := (abs_le.1 (X.abs_height_le i t)).1
    rw [Knot.curve_apply] at hlo
    rw [exp_mem_sweptSet_iff, X.mem_stateSurface_far_iff hfree (fun c => fun ⟨u, hu, e⟩ =>
      hout c ⟨u, ⟨abs_le.1 ?_, abs_le.1 ?_⟩, e⟩) (by linarith)]
    · simp only [Knot.shadow_apply, Knot.curve_apply]
      refine ⟨fun ⟨_, t', e, hz⟩ => ?_, fun ⟨h0, h1⟩ => ⟨i, t, by rw [h0, ribbon_zero],
        by linarith⟩⟩
      have h0 := honly t' e.symm
      refine ⟨h0, ?_⟩
      rw [h0, ribbon_zero] at e
      obtain ⟨m, rfl⟩ := X.exists_eq_add_int_of_far htf e.symm
      rw [show K.curve (t' + m) = K.curve t' by simpa using K.periodic_curve.int_mul m t'] at hz
      linarith
    all_goals have hu' : |u.1| + |u.2| ≤ 1 := hu
    · linarith [abs_nonneg u.2]
    · linarith [abs_nonneg u.1]
  refine ⟨⟨⟨0, -r⟩, ?_, fun y ⟨hy, hym⟩ => ?_⟩, fun x hx hm => ?_⟩
  · have e : slopeGauge ⟨0, -r⟩ = r := by simp [slopeGauge_apply, abs_of_pos hr]
    exact ⟨e, (hiff _ e).2 ⟨rfl, by simp only; linarith⟩⟩
  · obtain ⟨h0, h1⟩ := (hiff y hy).1 hym
    simp [slopeGauge_apply, h0, abs_of_nonpos h1] at hy
    exact Complex.ext h0 (by simp only; linarith)
  · obtain ⟨h0, h1⟩ := (hiff x hx).1 hm
    refine X.div_norm_ne_neg_of_im_neg (fun d l => by linarith [ht (d, false) l, X.radius_pos])
      (h1.lt_of_ne fun h => ?_)
    simp [slopeGauge_apply, h0, h] at hx
    linarith

/-- Over each parameter the surface meets each small sphere of the gauge once, not opposite to
the angle. -/
lemma eventually_existsUnique_swept (hfree : ∀ i, ∃ y, X.comp y = i) : ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ t r, 0 < r → r ≤ δ →
      (∃! x, slopeGauge x = r ∧ (Circle.exp (2 * π * t), x) ∈ X.sweptSet) ∧
        ∀ x, slopeGauge x = r → (Circle.exp (2 * π * t), x) ∈ X.sweptSet →
          x / (‖x‖ : ℂ) ≠ -(Circle.exp (X.turning t) : ℂ) := by
  filter_upwards [X.eventually_ribbon_far,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hfar hδ t r hr hrδ
  have hr2 : r ≤ 1 / 2 := hrδ.trans hδ.2.le
  have hr0 := X.radius_pos
  by_cases hnear : ∃ (y : Fin D.numCrossings × Bool) (k : ℤ),
      |t - X.time y - k| ≤ 5 / 2 * X.radius
  · obtain ⟨⟨c, b⟩, k, hk⟩ := hnear
    cases b
    · refine X.existsUnique_swept_lower c k (v := -(t - X.time (c, false) - k) / X.radius)
        ?_ hr hr2 ?_
      · rwa [abs_div, abs_neg, abs_of_pos hr0, div_le_iff₀ hr0]
      · rw [mul_div_cancel₀ _ hr0.ne']; ring
    · have hs : |(D.sign c : ℝ)| = 1 := by
        cases hb : D.isPositive c <;> simp [LinkDiagram.sign, hb]
      refine X.existsUnique_swept_upper c k
        (u := D.sign c * (t - X.time (c, true) - k) / X.radius) ?_ hr hr2 ?_
      · rwa [abs_div, abs_mul, hs, one_mul, abs_of_pos hr0, div_le_iff₀ hr0]
      · rw [mul_div_cancel₀ _ hr0.ne', ← mul_assoc, sign_mul_self]; ring
  · simp only [not_exists, not_le] at hnear
    exact X.existsUnique_swept_far hfree hr hr2 hrδ hfar hnear

/-- The zero section is on the surface. -/
lemma zero_mem_sweptSet (hfree : ∀ i, ∃ y, X.comp y = i) (z : Circle) :
    (z, (0 : ℂ)) ∈ X.sweptSet := by
  obtain ⟨δ, hδ, hδ0⟩ :=
    ((X.eventually_existsUnique_swept hfree).and eventually_mem_nhdsWithin).exists
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = z :=
    ⟨Complex.arg (z : ℂ) / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  choose x hx using fun n : ℕ => (hδ t (δ / (n + 1)) (div_pos hδ0 (by positivity))
    (div_le_self (le_of_lt hδ0) (by simp))).1.exists
  obtain ⟨m, hm, hle⟩ := slopeGauge.exists_mul_norm_le
  refine (X.isClosed_sweptSet hfree).mem_of_tendsto (b := atTop)
    (f := fun n : ℕ => (Circle.exp (2 * π * t), x n)) (tendsto_const_nhds.prodMk_nhds ?_)
    (Eventually.of_forall fun n => (hx n).2)
  refine squeeze_zero_norm (a := fun n : ℕ => δ / (n + 1) / m) (fun n => ?_) ?_
  · rw [le_div_iff₀ hm, mul_comm]
    exact (hle _).trans_eq (hx n).1
  · have h : Tendsto (fun n : ℕ => δ / m * (1 / ((n : ℝ) + 1))) atTop (𝓝 (δ / m * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / m)
    rw [mul_zero] at h
    exact h.congr fun n => by ring

/-- In the coordinates of the ribbon the surface is, near the knot, swept by one direction on each
sphere of the slope gauge, and this direction turns once backwards for each crossing. -/
theorem eventually_exists_sweep (hfree : ∀ i, ∃ y, X.comp y = i) : ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∃ e : Circle × ℝ → Circle, (∀ q : Circle × ℝ, 0 < q.2 → ContinuousAt e q) ∧
      (∀ z x, x ≠ 0 → slopeGauge x ≤ δ →
        ((z, x) ∈ X.sweptSet ↔ Gauge.direction x = e (z, slopeGauge x))) ∧
      ∀ r, 0 < r → ∃ η : C(Circle, ℝ),
        ∀ z, e (z, r) = Circle.exp (η z) * z ^ (-(D.numCrossings : ℤ)) := by
  filter_upwards [X.eventually_existsUnique_swept hfree, eventually_mem_nhdsWithin] with δ hU
    (hδ : 0 < δ)
  set N := slopeGauge
  let clamp : Circle × ℂ → Circle × ℂ := fun q => (q.1, ((δ / max δ (N q.2) : ℝ) : ℂ) * q.2)
  have hmax : ∀ s, 0 < max δ s := fun s => hδ.trans_le (le_max_left _ _)
  have hclamp : Continuous clamp := by
    refine continuous_fst.prodMk ((Complex.continuous_ofReal.comp (continuous_const.div
      (continuous_const.max (N.continuous.comp continuous_snd)) fun q => (hmax _).ne')).mul
        continuous_snd)
  have hpoint : ∀ z r u, 0 < r → clamp (z, N.point r u) = (z, N.point (min r δ) u) := by
    intro z r u hr
    simp only [clamp, N.map_point hr.le]
    simp only [Gauge.point, ← mul_assoc, ← Complex.ofReal_mul]
    congr 3
    rcases le_total r δ with h | h
    · rw [max_eq_left h, min_eq_left h, div_self hδ.ne', one_mul]
    · rw [max_eq_right h, min_eq_right h]
      field_simp
  have hlift : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = z := fun z =>
    ⟨Complex.arg (z : ℂ) / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  obtain ⟨e, he, hS⟩ := N.exists_continuous_sweep
    ((X.isClosed_sweptSet hfree).preimage hclamp) fun z r hr => by
    obtain ⟨t, rfl⟩ := hlift z
    have hm : 0 < min r δ := lt_min hr hδ
    obtain ⟨x, ⟨hx, hxS⟩, huniq⟩ := (hU t _ hm (min_le_right _ _)).1
    have hx0 : x ≠ 0 := fun h0 => hm.ne (by rw [← hx, h0, N.map_zero])
    refine ⟨Gauge.direction x, ?_, fun u hu => ?_⟩
    · show clamp _ ∈ X.sweptSet
      rwa [hpoint _ _ _ hr, ← hx, N.point_direction hx0]
    · change clamp _ ∈ X.sweptSet at hu
      rw [hpoint _ _ _ hr] at hu
      rw [← huniq _ ⟨N.map_point hm.le u, hu⟩, N.direction_point hm]
  refine ⟨e, he, fun z x hx hxδ => ?_, fun r hr => ?_⟩
  · rw [← hS z (N x) _ (N.pos x hx), mem_preimage, hpoint _ _ _ (N.pos x hx), min_eq_left hxδ,
      N.point_direction hx]
  set n : ℤ := (D.numCrossings : ℤ) with hn
  set p : ℝ → ℝ := fun t => X.turning t + 2 * π * n * t with hp
  have hpc : Continuous p := X.continuous_turning.add (by fun_prop)
  have hper : Function.Periodic p 1 := fun t => by
    simp only [hp, turning_add_one, hn, Int.cast_natCast]; ring
  let ηf : Circle → ℝ := fun z => p (Complex.arg (z : ℂ) / (2 * π))
  have hηexp : ∀ θ, ηf (Circle.exp θ) = p (θ / (2 * π)) := fun θ => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    simp only [ηf, hm]
    rw [add_div, mul_div_assoc, div_self (by positivity), mul_one]
    simpa using hper.int_mul m (θ / (2 * π))
  have hηc : Continuous ηf := by
    rw [(isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
      fun z => ⟨_, Circle.exp_arg z⟩).continuous_iff]
    exact (hpc.comp (continuous_id.div_const (2 * π))).congr fun θ => (hηexp θ).symm
  let g : Circle → Circle := fun z => Circle.exp (ηf z) * z ^ (-n)
  have hg : ∀ t, g (Circle.exp (2 * π * t)) = Circle.exp (X.turning t) := fun t => by
    simp only [g, hηexp, mul_div_cancel_left₀ _ (by positivity : (2 * π : ℝ) ≠ 0),
      ← Circle.exp_intCast_mul, ← Circle.exp_add, hp]
    congr 1
    push_cast
    ring
  have hec : Continuous fun z => (g z)⁻¹ * e (z, r) :=
    (show Continuous g by fun_prop).inv.mul (continuous_iff_continuousAt.2 fun z =>
      (he (z, r) hr).comp (f := fun z : Circle => (z, r)) (by fun_prop))
  have hslit : ∀ z, (((g z)⁻¹ * e (z, r) : Circle) : ℂ) ∈ Complex.slitPlane := fun z => by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun hπ => ?_, Circle.coe_ne_zero _⟩
    obtain ⟨t, rfl⟩ := hlift z
    have hm : 0 < min r δ := lt_min hr hδ
    have hx : N (N.point (min r δ) (e (Circle.exp (2 * π * t), r))) = min r δ := N.map_point hm.le _
    have hxS := (hS (Circle.exp (2 * π * t)) r _ hr).2 rfl
    rw [mem_preimage, hpoint _ _ _ hr] at hxS
    refine (hU t _ hm (min_le_right _ _)).2 _ hx hxS ?_
    rw [← Gauge.coe_direction (fun h0 => hm.ne (by rw [← hx, h0, N.map_zero])),
      N.direction_point hm, ← hg]
    have h1 := Circle.exp_arg ((g (Circle.exp (2 * π * t)))⁻¹ * e (Circle.exp (2 * π * t), r))
    rw [hπ, eq_inv_mul_iff_mul_eq] at h1
    rw [← h1, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, mul_neg, mul_one]
  refine ⟨⟨fun z => ηf z + Complex.arg (((g z)⁻¹ * e (z, r) : Circle) : ℂ), hηc.add
    (continuous_iff_continuousAt.2 fun z =>
      (Complex.continuousAt_arg (hslit z)).comp (f := fun z => (((g z)⁻¹ * e (z, r) : Circle) : ℂ))
        (continuous_subtype_val.comp hec).continuousAt)⟩, fun z => ?_⟩
  simp only [ContinuousMap.coe_mk, Circle.exp_add, Circle.exp_arg, g]
  rw [mul_right_comm, mul_inv_cancel_left]

end Crossings

end Canon.StateSurface

end
