import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Pieces

/-!
# A component turned at one of its crossings

Let a component meet itself at a crossing. It runs from the upper branch to the lower one and from
there back; running the second stretch backwards, round two smoothed corners, gives a component
with the same shadow outside a small square about the crossing. It is the component of the
smoothing that no orientation of the link respects.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter

namespace Canon

/-- The time at which a turned component passes the point at offset `a`, for a turn at `ℓ`. -/
def turnTime (ℓ a : ℝ) : ℝ := if a < ℓ then a else 1 + ℓ - a

namespace Link

variable {L : Link} {p : Bool → Fin L.numComponents × ℝ}

/-- The parameter of the turned link that corresponds to a parameter of `L`. -/
def turnParam (p : Bool → Fin L.numComponents × ℝ) (q : Fin L.numComponents × ℝ) :
    Fin L.numComponents × ℝ :=
  if q.1 = (p true).1 then
    (q.1, turnTime (circleGap (p true).2 (p false).2) (circleGap (p true).2 q.2))
  else q

lemma turnParam_fst (q : Fin L.numComponents × ℝ) : (turnParam p q).1 = q.1 := by
  unfold turnParam
  split_ifs <;> rfl

lemma sameParam_turnParam {q q' : Fin L.numComponents × ℝ} (h : SameParam q q') :
    SameParam (turnParam p q) (turnParam p q') := by
  obtain ⟨h₁, k, hk⟩ := h
  by_cases hq : q.1 = (p true).1
  · simp only [turnParam, if_pos hq, if_pos (h₁ ▸ hq), hk, circleGap_add_int_right]
    exact ⟨h₁, 0, by simp⟩
  · simp only [turnParam, if_neg hq, if_neg (h₁ ▸ hq)]
    exact ⟨h₁, k, hk⟩

namespace CornerData

variable (K : CornerData L p) (hk : (p true).1 = (p false).1)

include hk in
lemma turn_bounds : 4 * K.radius < circleGap (p true).2 (p false).2 ∧
    circleGap (p true).2 (p false).2 + 4 * K.radius < 1 := by
  have h := pieceLength_of_fst_eq K.not_sameParam (b := true) hk
  have h₁ := K.radius_lt true
  have h₂ := K.radius_lt (!true)
  have e : pieceLength (.inr true : L.Piece p) = circleGap (p true).2 (p false).2 := by
    simp [pieceLength, endBranch, hk]
  exact ⟨by linarith, by linarith⟩

/-- The corner that arrives on the lower branch and goes backwards on the upper one. -/
def backCorner (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  L.curve (p true).1 ((p true).2 + (K.profile x - x)) +
      L.curve (p false).1 ((p false).2 + K.profile x) -
    ((1 - K.step x) • L.curve (p true).1 (p true).2 + K.step x • L.curve (p false).1 (p false).2)

/-- The corner that arrives backwards on the lower branch and leaves on the upper one. -/
def outCorner (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  L.curve (p true).1 ((p true).2 + (x - K.profile x)) +
      L.curve (p false).1 ((p false).2 - K.profile x) -
    ((1 - K.step x) • L.curve (p true).1 (p true).2 + K.step x • L.curve (p false).1 (p false).2)

lemma backCorner_left {x : ℝ} (h : x ≤ -K.radius) :
    K.backCorner x = L.curve (p false).1 ((p false).2 + x) := by
  simp [backCorner, K.profile_left x h]

lemma backCorner_right {x : ℝ} (h : K.radius ≤ x) :
    K.backCorner x = L.curve (p true).1 ((p true).2 - x) := by
  simp [backCorner, K.profile_right x h, ← sub_eq_add_neg]

lemma outCorner_left {x : ℝ} (h : x ≤ -K.radius) :
    K.outCorner x = L.curve (p false).1 ((p false).2 - x) := by
  simp [outCorner, K.profile_left x h]

lemma outCorner_right {x : ℝ} (h : K.radius ≤ x) :
    K.outCorner x = L.curve (p true).1 ((p true).2 + x) := by
  simp [outCorner, K.profile_right x h]

lemma contDiff_backCorner : ContDiff ℝ ∞ K.backCorner :=
  (((L.smooth _).comp (contDiff_const.add (K.contDiff_profile.sub contDiff_id))).add
    ((L.smooth _).comp (contDiff_const.add K.contDiff_profile))).sub
    (((contDiff_const.sub K.contDiff_step).smul contDiff_const).add
      (K.contDiff_step.smul contDiff_const))

lemma contDiff_outCorner : ContDiff ℝ ∞ K.outCorner :=
  (((L.smooth _).comp (contDiff_const.add (contDiff_id.sub K.contDiff_profile))).add
    ((L.smooth _).comp (contDiff_const.sub K.contDiff_profile))).sub
    (((contDiff_const.sub K.contDiff_step).smul contDiff_const).add
      (K.contDiff_step.smul contDiff_const))

/-- The chart coordinates of the two corners, `true` for the one that goes backwards. -/
def turnCoord (back : Bool) (x : ℝ) : ℝ × ℝ :=
  if back then (K.profile x - x, K.profile x) else (x - K.profile x, -K.profile x)

/-- The two corners. -/
def turnCorner (back : Bool) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  if back then K.backCorner else K.outCorner

lemma turnCoord_mem {back : Bool} {x : ℝ} (h : |x| ≤ K.radius) :
    K.turnCoord back x ∈ Icc (-K.radius) K.radius ×ˢ Icc (-K.radius) K.radius := by
  obtain ⟨h₁, h₂, h₃⟩ := K.profile_le x
  obtain ⟨h₃, h₄⟩ := h₃ h
  obtain ⟨h₅, h₆⟩ := abs_le.1 h
  cases back <;> simp [turnCoord] <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma turnCorner_shadow (back : Bool) (x : ℝ) :
    (K.turnCorner back x 0, K.turnCorner back x 1) =
      L.crossingChart (p true) (p false) (K.turnCoord back x) := by
  have h₁ := congrArg Prod.fst K.meet
  have h₂ := congrArg Prod.snd K.meet
  simp only [shadow] at h₁ h₂
  cases back <;> simp [turnCorner, backCorner, outCorner, turnCoord, crossingChart, shadow,
    ← sub_eq_add_neg] <;>
    constructor <;> simp only [h₁, h₂] <;> ring

/-- The corners meet one another nowhere, and do not cross themselves. -/
lemma turnCorner_injective {b b' : Bool} {x x' : ℝ} (hx : |x| ≤ K.radius)
    (hx' : |x'| ≤ K.radius)
    (h : (K.turnCorner b x 0, K.turnCorner b x 1) = (K.turnCorner b' x' 0, K.turnCorner b' x' 1)) :
    b = b' ∧ x = x' := by
  rw [turnCorner_shadow, turnCorner_shadow] at h
  have := K.injOn (K.turnCoord_mem hx) (K.turnCoord_mem hx') h
  obtain ⟨hA₁, hA₂, -⟩ := K.profile_le x
  obtain ⟨hB₁, hB₂, -⟩ := K.profile_le x'
  have h0 := K.profile_zero
  cases b <;> cases b' <;> simp [turnCoord] at this <;> obtain ⟨e₁, e₂⟩ := this
  · exact ⟨rfl, by linarith⟩
  · obtain rfl : x = 0 := by linarith
    linarith
  · obtain rfl : x = 0 := by linarith
    linarith
  · exact ⟨rfl, by linarith⟩

/-- The shadow of a corner is immersed. -/
lemma deriv_turnCorner_shadow_ne_zero {back : Bool} {x : ℝ} (hx : |x| ≤ K.radius) :
    deriv (fun y => (K.turnCorner back y 0, K.turnCorner back y 1)) x ≠ 0 := by
  simp only [turnCorner_shadow]
  obtain ⟨A', hA⟩ : ∃ A', HasDerivAt K.profile A' x :=
    ⟨_, ((K.contDiff_profile.differentiable (by simp)) x).hasDerivAt⟩
  obtain ⟨u₁, u₂, hu, hne⟩ : ∃ u₁ u₂ : ℝ, HasDerivAt (K.turnCoord back) (u₁, u₂) x ∧
      (u₁ ≠ 0 ∨ u₂ ≠ 0) := by
    cases back
    · refine ⟨1 - A', -A', by
        unfold turnCoord
        simpa using ((hasDerivAt_id' x).sub hA).prodMk hA.neg, ?_⟩
      by_contra h
      simp only [not_or, not_not] at h
      linarith
    · refine ⟨A' - 1, A', by
        unfold turnCoord
        simpa using (hA.sub (hasDerivAt_id' x)).prodMk hA, ?_⟩
      by_contra h
      simp only [not_or, not_not] at h
      linarith
  have hsh : ∀ (i : Fin L.numComponents) (t : ℝ),
      HasDerivAt (L.shadow i) (deriv (L.shadow i) t) t := fun i t =>
    ((L.contDiff_shadow i).differentiable (by simp) t).hasDerivAt
  have h₁ : HasDerivAt (fun y => (K.turnCoord back y).1) u₁ x :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt x hu
  have h₂ : HasDerivAt (fun y => (K.turnCoord back y).2) u₂ x :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt x hu
  have hd := (((hsh (p true).1 _).scomp x (h₁.const_add (p true).2)).add
    ((hsh (p false).1 _).scomp x (h₂.const_add (p false).2))).sub_const
      (L.shadow (p false).1 (p false).2)
  simp only [Function.comp_def] at hd
  have hd' : deriv (fun y => L.crossingChart (p true) (p false) (K.turnCoord back y)) x =
      u₁ • deriv (L.shadow (p true).1) ((p true).2 + (K.turnCoord back x).1) +
        u₂ • deriv (L.shadow (p false).1) ((p false).2 + (K.turnCoord back x).2) := hd.deriv
  rw [hd']
  intro h0
  have hdet := K.transverse _ (K.turnCoord_mem (back := back) hx)
  set v := deriv (L.shadow (p true).1) ((p true).2 + (K.turnCoord back x).1)
  set w := deriv (L.shadow (p false).1) ((p false).2 + (K.turnCoord back x).2)
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h0
  simp at e₁ e₂
  have k₁ : u₁ * planeCross v w = 0 := by
    simp only [planeCross]; linear_combination w.2 * e₁ - w.1 * e₂
  have k₂ : u₂ * planeCross v w = 0 := by
    simp only [planeCross]; linear_combination v.1 * e₂ - v.2 * e₁
  simp [hdet] at k₁ k₂
  tauto

/-- An offset outside the square of the crossing. -/
def IsTurnMiddle (a : ℝ) : Prop :=
  K.radius < a ∧ a < circleGap (p true).2 (p false).2 - K.radius ∨
    circleGap (p true).2 (p false).2 + K.radius < a ∧ a < 1 - K.radius

/-- A parameter outside the square of the crossing, if it lies on the turned component. -/
def IsAway (q : Fin L.numComponents × ℝ) : Prop :=
  q.1 = (p true).1 → K.IsTurnMiddle (circleGap (p true).2 q.2)

lemma isTurnMiddle_turnTime {a : ℝ} (h : K.IsTurnMiddle a) :
    K.IsTurnMiddle (turnTime (circleGap (p true).2 (p false).2) a) := by
  have := K.radius_pos
  unfold IsTurnMiddle Canon.turnTime at *
  split_ifs with ha <;> rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁, h₂⟩
  · linarith
  · linarith
  · exact Or.inr ⟨by linarith, by linarith⟩

lemma mem_Ico_of_isTurnMiddle {a : ℝ} (h : K.IsTurnMiddle a) : a ∈ Ico (0 : ℝ) 1 := by
  have := K.radius_pos
  have := circleGap_le_one (p true).2 (p false).2
  have := circleGap_pos (p true).2 (p false).2
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

lemma turnTime_turnTime {a : ℝ} (h : K.IsTurnMiddle a) :
    Canon.turnTime (circleGap (p true).2 (p false).2)
      (Canon.turnTime (circleGap (p true).2 (p false).2) a) = a := by
  have := K.radius_pos
  unfold IsTurnMiddle at h
  unfold Canon.turnTime
  split_ifs with h₁ h₂ <;> rcases h with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> first | rfl | linarith

/-- One period of the turned component. -/
def turnPeriod (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if y < circleGap (p true).2 (p false).2 / 2 then K.outCorner y
  else if y < (circleGap (p true).2 (p false).2 + 1) / 2 then
    K.backCorner (y - circleGap (p true).2 (p false).2)
  else K.outCorner (y - 1)

include hk in
lemma curve_false_add (x : ℝ) : L.curve (p false).1 ((p false).2 + x) =
    L.curve (p true).1 ((p true).2 + (circleGap (p true).2 (p false).2 + x)) := by
  obtain ⟨k, hk'⟩ := exists_add_circleGap (p true).2 (p false).2
  rw [show (p true).2 + (circleGap (p true).2 (p false).2 + x) = (p false).2 + x + k by linarith,
    curve_add_int, hk]

include hk in
lemma contDiff_turnPeriod : ContDiff ℝ ∞ K.turnPeriod := by
  obtain ⟨h₁, h₂⟩ := K.turn_bounds hk
  have := K.radius_pos
  set ℓ := circleGap (p true).2 (p false).2
  refine contDiff_ite_lt K.radius_pos K.contDiff_outCorner (contDiff_ite_lt K.radius_pos
    (K.contDiff_backCorner.comp (contDiff_id.sub contDiff_const))
    (K.contDiff_outCorner.comp (contDiff_id.sub contDiff_const)) fun x hx => ?_) fun x hx => ?_
  · obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
    rw [K.backCorner_right (by linarith), K.outCorner_left (by linarith), sub_eq_add_neg (p false).2,
      curve_false_add hk, show (p true).2 + (ℓ + -(x - 1)) = (p true).2 - (x - ℓ) + ((1 : ℤ) : ℝ) by
        push_cast; ring, curve_add_int]
  · obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
    rw [if_pos (by linarith)]
    rw [K.outCorner_right (by linarith), K.backCorner_left (by linarith), curve_false_add hk, add_sub_cancel]

/-- The turned component. -/
def turnCurve (y : ℝ) : EuclideanSpace ℝ (Fin 3) := K.turnPeriod (Int.fract y)

include hk in
lemma turnPeriod_add_one {x : ℝ} (hx : |x| < K.radius) :
    K.turnPeriod (x + 1) = K.turnPeriod x := by
  obtain ⟨h₁, h₂⟩ := K.turn_bounds hk
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  have := K.radius_pos
  simp only [turnPeriod]
  rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith), add_sub_cancel_right]

include hk in
lemma contDiff_turnCurve : ContDiff ℝ ∞ K.turnCurve := by
  have := contDiff_mul_fract (H := K.turnPeriod) (l := 1)
    (fun x hx => K.turnPeriod_add_one hk hx) K.radius_pos (K.contDiff_turnPeriod hk)
  show ContDiff ℝ ∞ fun y => K.turnPeriod (Int.fract y)
  simpa using this

include hk in
/-- Near a time outside the square the turned component runs along the link. -/
lemma turnCurve_eventuallyEq {y : ℝ} (hy : K.IsTurnMiddle y) :
    ∀ᶠ z in 𝓝 y, K.turnCurve z = L.curve (p true).1 ((p true).2 +
      if y < circleGap (p true).2 (p false).2 then z
      else 1 + circleGap (p true).2 (p false).2 - z) := by
  obtain ⟨h₁, h₂⟩ := K.turn_bounds hk
  have hr := K.radius_pos
  have key : ∀ z, K.IsTurnMiddle z → K.turnCurve z = L.curve (p true).1 ((p true).2 +
      if z < circleGap (p true).2 (p false).2 then z
      else 1 + circleGap (p true).2 (p false).2 - z) := by
    intro z hz
    have hmem := K.mem_Ico_of_isTurnMiddle hz
    set ℓ := circleGap (p true).2 (p false).2
    simp only [turnCurve, Int.fract_eq_self.2 hmem, turnPeriod]
    rcases hz with ⟨hz₁, hz₂⟩ | ⟨hz₁, hz₂⟩
    · rw [if_pos (by linarith : z < ℓ)]
      split_ifs with ha hb
      · exact K.outCorner_right hz₁.le
      · rw [K.backCorner_left (by linarith), curve_false_add hk, add_sub_cancel]
      · linarith
    · rw [if_neg (by linarith : ¬ z < ℓ), if_neg (by linarith)]
      split_ifs with hb
      · rw [K.backCorner_right (by linarith),
          show (p true).2 + (1 + ℓ - z) = (p true).2 - (z - ℓ) + ((1 : ℤ) : ℝ) by push_cast; ring,
          curve_add_int]
      · rw [K.outCorner_left (by linarith), sub_eq_add_neg, curve_false_add hk,
          show ℓ + -(z - 1) = 1 + ℓ - z by ring]
  rcases hy with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩
  · filter_upwards [eventually_gt_nhds hy₁, eventually_lt_nhds hy₂] with z hz₁ hz₂
    rw [key z (Or.inl ⟨hz₁, hz₂⟩), if_pos (by linarith), if_pos (by linarith)]
  · filter_upwards [eventually_gt_nhds hy₁, eventually_lt_nhds hy₂] with z hz₁ hz₂
    rw [key z (Or.inr ⟨hz₁, hz₂⟩), if_neg (by linarith), if_neg (by linarith)]

include hk in
/-- A time in the square is a point of one of the corners, and only that one. -/
lemma exists_turnCorner {y : ℝ} (hy : ¬ K.IsTurnMiddle (Int.fract y)) :
    ∃ back x, |x| ≤ K.radius ∧
      (∀ᶠ z in 𝓝 (Int.fract y), K.turnCurve z = K.turnCorner back (x + (z - Int.fract y))) ∧
      Int.fract y = Int.fract (if back then circleGap (p true).2 (p false).2 + x else x) := by
  obtain ⟨h₁, h₂⟩ := K.turn_bounds hk
  have hr := K.radius_pos
  set ℓ := circleGap (p true).2 (p false).2
  have hfper : ∀ z, K.turnCurve (z + 1) = K.turnCurve z := fun z => by simp [turnCurve]
  set a := Int.fract y with ha
  have ha₀ : 0 ≤ a := Int.fract_nonneg _
  have ha₁ : a < 1 := Int.fract_lt_one _
  unfold IsTurnMiddle at hy
  simp only [not_or, not_and, not_lt] at hy
  rcases le_or_gt a K.radius with hc₁ | hc₁
  · refine ⟨false, a, abs_le.2 ⟨by linarith, hc₁⟩, ?_, by simp [a, Int.fract_fract]⟩
    have : ∀ᶠ z in 𝓝 a, -K.radius < z ∧ z < ℓ / 2 :=
      (eventually_gt_nhds (by linarith)).and (eventually_lt_nhds (by linarith))
    filter_upwards [this] with z hz
    rw [add_sub_cancel]
    rcases le_or_gt 0 z with h | h
    · simp [turnCurve, turnCorner, turnPeriod,
        Int.fract_eq_self.2 ⟨h, (show z < 1 by linarith)⟩,
        show z < circleGap (p true).2 (p false).2 / 2 from hz.2]
    · rw [← hfper z, turnCurve, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩,
        K.turnPeriod_add_one hk (abs_lt.2 ⟨hz.1, by linarith⟩), turnPeriod, if_pos hz.2]
      rfl
  have hc₂ := hy.1 hc₁
  rcases le_or_gt a (ℓ + K.radius) with hc₃ | hc₃
  · refine ⟨true, a - ℓ, abs_le.2 ⟨by linarith, by linarith⟩, ?_, by simp [a, Int.fract_fract]⟩
    have : ∀ᶠ z in 𝓝 a, ℓ / 2 < z ∧ z < (ℓ + 1) / 2 :=
      (eventually_gt_nhds (by linarith)).and (eventually_lt_nhds (by linarith))
    filter_upwards [this] with z hz
    rw [show a - ℓ + (z - a) = z - ℓ by ring]
    simp [turnCurve, turnCorner, turnPeriod,
      Int.fract_eq_self.2 (show z ∈ Ico (0 : ℝ) 1 from ⟨by linarith, by linarith⟩), hz.2,
      hz.1.not_gt, ℓ]
  have hc₄ := hy.2 hc₃
  refine ⟨false, a - 1, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · have : ∀ᶠ z in 𝓝 a, (ℓ + 1) / 2 < z ∧ z < 1 + K.radius :=
      (eventually_gt_nhds (by linarith)).and (eventually_lt_nhds (by linarith))
    filter_upwards [this] with z hz
    rw [show a - 1 + (z - a) = z - 1 by ring]
    rcases lt_or_ge z 1 with h | h
    · rw [turnCurve, Int.fract_eq_self.2 ⟨by linarith, h⟩, turnPeriod, if_neg (by linarith),
        if_neg (by linarith)]
      rfl
    · rw [show z = z - 1 + 1 by ring, hfper, turnCurve,
        Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, turnPeriod, if_pos (by linarith),
        add_sub_cancel_right]
      rfl
  · simp [a, Int.fract_fract, Int.fract_sub_one]

include hk in
/-- A parameter in the square is on one of the axes of the chart. -/
lemma not_isAway_of_chart {q : Fin L.numComponents × ℝ} {u : ℝ × ℝ}
    (hu : u ∈ Icc (-K.radius) K.radius ×ˢ Icc (-K.radius) K.radius)
    (h : L.shadow q.1 q.2 = L.crossingChart (p true) (p false) u) : ¬ K.IsAway q := by
  obtain ⟨h₁, h₂⟩ := K.turn_bounds hk
  have hr := K.radius_pos
  set ℓ := circleGap (p true).2 (p false).2 with hℓ
  obtain ⟨⟨hu₁, hu₂⟩, hv₁, hv₂⟩ := hu
  obtain ⟨n, hn⟩ := exists_add_circleGap (p true).2 (p false).2
  intro hq
  rcases K.axes u ⟨⟨hu₁, hu₂⟩, hv₁, hv₂⟩ _ h with ⟨-, e, k, hk'⟩ | ⟨-, e, k, hk'⟩
  · simp only at e hk'
    have hm := hq e
    obtain ⟨u, v⟩ := u
    rcases lt_or_ge 0 u with hu | hu
    · rw [circleGap_eq hu (by linarith) ⟨k, by linarith⟩] at hm
      rcases hm with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
    · rw [circleGap_eq (d := 1 + u) (by linarith) (by linarith) ⟨k + 1, by push_cast; linarith⟩]
        at hm
      rcases hm with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  · simp only at e hk'
    have hm := hq (e.trans hk.symm)
    obtain ⟨v, u⟩ := u
    rw [circleGap_eq (d := ℓ + u) (by linarith) (by linarith)
      ⟨k + n, by push_cast; linarith⟩] at hm
    rcases hm with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

/-- The curves of the turned link. -/
def turnedCurve (i : Fin L.numComponents) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  if i = (p true).1 then K.turnCurve else L.curve i

include hk in
/-- Outside the square the turned curves run through the points of the link, possibly backwards. -/
lemma turnedCurve_turnParam {q : Fin L.numComponents × ℝ} (hq : K.IsAway q) :
    K.turnedCurve q.1 (turnParam p q).2 = L.curve q.1 q.2 ∧
      deriv (fun z => (K.turnedCurve q.1 z 0, K.turnedCurve q.1 z 1)) (turnParam p q).2 =
        (if q.1 = (p true).1 ∧ circleGap (p true).2 (p false).2 ≤ circleGap (p true).2 q.2
          then (-1 : ℝ) else 1) • deriv (L.shadow q.1) q.2 := by
  by_cases hq₁ : q.1 = (p true).1
  swap
  · simp only [turnedCurve, turnParam, hq₁, false_and, if_false, one_smul]
    exact ⟨trivial, rfl⟩
  have hm := hq hq₁
  have ht := K.isTurnMiddle_turnTime hm
  set a := circleGap (p true).2 q.2 with ha
  set ℓ := circleGap (p true).2 (p false).2 with hℓ
  obtain ⟨n, hn⟩ := exists_add_circleGap (p true).2 q.2
  have hcur : ∀ w, L.curve (p true).1 ((p true).2 + a + w) = L.curve q.1 (q.2 + w) := fun w => by
    rw [hn, add_right_comm, curve_add_int, hq₁]
  have hev := K.turnCurve_eventuallyEq hk ht
  simp only [turnedCurve, turnParam, hq₁, if_true, true_and, ← ha, ← hℓ]
  have hlt : ¬ ℓ ≤ a → turnTime ℓ a = a ∧ turnTime ℓ a < ℓ := fun h =>
    ⟨if_pos (not_le.1 h), by rw [show turnTime ℓ a = a from if_pos (not_le.1 h)]; exact not_le.1 h⟩
  have hge : ℓ ≤ a → turnTime ℓ a = 1 + ℓ - a ∧ ¬ turnTime ℓ a < ℓ := fun h =>
    ⟨if_neg h.not_gt, by
      rw [show turnTime ℓ a = 1 + ℓ - a from if_neg h.not_gt]
      have := circleGap_le_one (p true).2 q.2
      linarith⟩
  by_cases h : ℓ ≤ a
  · obtain ⟨e, hn'⟩ := hge h
    simp only [if_pos h, ← hℓ, hn', if_false] at hev ⊢
    have hev' : ∀ᶠ z in 𝓝 (turnTime ℓ a), K.turnCurve z =
        L.curve q.1 (q.2 + (1 + ℓ - a - z)) := by
      filter_upwards [hev] with z hz
      rw [hz, ← hcur]
      congr 1
      ring
    refine ⟨by simpa [e, hq₁] using hev'.self_of_nhds, ?_⟩
    rw [Filter.EventuallyEq.deriv_eq (f := fun z => L.shadow q.1 (q.2 + (1 + ℓ - a - z)))
      (hev'.mono fun z hz => by simp [shadow, hz])]
    have hlin : HasDerivAt (fun z : ℝ => q.2 + (1 + ℓ - a - z)) (-1 : ℝ) (turnTime ℓ a) := by
      simpa using ((hasDerivAt_id' (turnTime ℓ a)).const_sub (1 + ℓ - a)).const_add q.2
    have hd := ((L.contDiff_shadow q.1).differentiable (by simp)
      (q.2 + (1 + ℓ - a - turnTime ℓ a))).hasDerivAt
    have := (hd.scomp (turnTime ℓ a) hlin).deriv
    simp only [Function.comp_def] at this
    rw [this, e, show q.2 + (1 + ℓ - a - (1 + ℓ - a)) = q.2 by ring, hq₁]
  · obtain ⟨e, hn'⟩ := hlt h
    simp only [if_neg h, ← hℓ, hn', if_true] at hev ⊢
    have hev' : ∀ᶠ z in 𝓝 (turnTime ℓ a), K.turnCurve z = L.curve q.1 (q.2 + (z - a)) := by
      filter_upwards [hev] with z hz
      rw [hz, ← hcur]
      congr 1
      ring
    refine ⟨by simpa [e, hq₁] using hev'.self_of_nhds, ?_⟩
    rw [Filter.EventuallyEq.deriv_eq (f := fun z => L.shadow q.1 (q.2 + (z - a)))
      (hev'.mono fun z hz => by simp [shadow, hz]), one_smul]
    have hlin : HasDerivAt (fun z : ℝ => q.2 + (z - a)) (1 : ℝ) (turnTime ℓ a) := by
      simpa using ((hasDerivAt_id' (turnTime ℓ a)).sub_const a).const_add q.2
    have hd := ((L.contDiff_shadow q.1).differentiable (by simp)
      (q.2 + (turnTime ℓ a - a))).hasDerivAt
    have := (hd.scomp (turnTime ℓ a) hlin).deriv
    simp only [Function.comp_def, one_smul] at this
    rw [this, e, sub_self, add_zero, hq₁]

include hk in
/-- A parameter of the turned curves is in the square or comes from one of the link outside it. -/
lemma turnedCurve_cases (r : Fin L.numComponents × ℝ) :
    (r.1 = (p true).1 ∧ ¬ K.IsTurnMiddle (Int.fract r.2)) ∨
      ∃ q, K.IsAway q ∧ SameParam (turnParam p q) r := by
  by_cases hr : r.1 = (p true).1
  swap
  · exact Or.inr ⟨r, fun h => absurd h hr, by simp [turnParam, hr, SameParam]⟩
  by_cases hm : K.IsTurnMiddle (Int.fract r.2)
  swap
  · exact Or.inl ⟨hr, hm⟩
  have ht := K.isTurnMiddle_turnTime hm
  set a := Canon.turnTime (circleGap (p true).2 (p false).2) (Int.fract r.2)
  have hr₀ := K.radius_pos
  have hmem := K.mem_Ico_of_isTurnMiddle ht
  have ha : circleGap (p true).2 ((p true).2 + a) = a :=
    circleGap_eq (by
      obtain ⟨b₁, b₂⟩ := K.turn_bounds hk
      rcases ht with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith) hmem.2.le ⟨0, by simp⟩
  refine Or.inr ⟨((p true).1, (p true).2 + a), fun _ => by rwa [ha], ?_⟩
  simp only [turnParam, if_pos, ha]
  rw [show Canon.turnTime _ a = Int.fract r.2 from K.turnTime_turnTime hm]
  exact ⟨hr.symm, ⌊r.2⌋, (Int.fract_add_floor r.2).symm⟩

lemma periodic_turnedCurve (i : Fin L.numComponents) : Periodic (K.turnedCurve i) 1 := by
  unfold turnedCurve
  split_ifs
  · exact fun y => by simp [turnCurve]
  · exact L.periodic i

include hk in
lemma deriv_turnedShadow_ne_zero (hL : L.IsGeneric) (i : Fin L.numComponents) (t : ℝ) :
    deriv (fun z => (K.turnedCurve i z 0, K.turnedCurve i z 1)) t ≠ 0 := by
  have hper : ∀ (k : ℤ) (s : ℝ), deriv (fun z => (K.turnedCurve i z 0, K.turnedCurve i z 1))
      (s + k) = deriv (fun z => (K.turnedCurve i z 0, K.turnedCurve i z 1)) s := fun k s => by
    rw [← deriv_comp_add_const]
    congr 1
    funext z
    rw [show K.turnedCurve i (z + k) = K.turnedCurve i z by
      simpa using (K.periodic_turnedCurve i).int_mul k z]
  rcases K.turnedCurve_cases hk (i, t) with ⟨hi, hm⟩ | ⟨q, hq, hs, k, hk'⟩
  · simp only at hi hm
    obtain ⟨back, x, hx, hev, -⟩ := K.exists_turnCorner hk hm
    rw [show t = Int.fract t + (⌊t⌋ : ℤ) from (Int.fract_add_floor t).symm, hper]
    simp only [turnedCurve, if_pos hi]
    rw [Filter.EventuallyEq.deriv_eq (f := fun z => (K.turnCorner back (x - Int.fract t + z) 0,
      K.turnCorner back (x - Int.fract t + z) 1)) (hev.mono fun z hz => by
        simp only [hz, show x + (z - Int.fract t) = x - Int.fract t + z by ring])]
    rw [deriv_comp_const_add (fun z => (K.turnCorner back z 0, K.turnCorner back z 1)),
      show x - Int.fract t + Int.fract t = x by ring]
    exact K.deriv_turnCorner_shadow_ne_zero hx
  · obtain rfl : q.1 = i := (turnParam_fst q).symm.trans hs
    simp only at hk'
    rw [hk', hper, (K.turnedCurve_turnParam hk hq).2]
    refine smul_ne_zero (by split_ifs <;> norm_num) ?_
    exact hL.immersed _ _

end CornerData

end Link

end Canon
