import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Model
import Canon.Other.Proofs.Skein.ModelBox
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# A turn in a window

A strand that runs up through a window and turns one unit sideways in it passes two rounded
corners. In the window the corners are the hyperbolas of a smoothing model; outside it the strand
runs along the two axes. A turn is described by the share of the unit that is passed, which lifts
to a periodic staircase.

## Main definitions

* `Canon.PretzelTwoThree.turnShare`
* `Canon.PretzelTwoThree.risingLift`
* `Canon.PretzelTwoThree.IsTurn`

## Main results

* `Canon.PretzelTwoThree.isTurn_turnShare`
* `Canon.PretzelTwoThree.exists_turnShare_iff`
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

variable {s ε x : ℝ} {f g : ℝ → ℝ}

/-- The distance from the diagonal of a corner rounded at the scale `s`. -/
def roundedDist (s x : ℝ) : ℝ := √(x ^ 2 + 4 * s ^ 2 * Skein.bend ((x / s) ^ 2))

lemma roundedDist_arg_pos (hs : 0 < s) (x : ℝ) :
    0 < x ^ 2 + 4 * s ^ 2 * Skein.bend ((x / s) ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have := Skein.bend_pos (s := ((0 : ℝ) / s) ^ 2) (by norm_num)
    positivity
  · have := Skein.bend_nonneg ((x / s) ^ 2)
    positivity

lemma roundedDist_pos (hs : 0 < s) (x : ℝ) : 0 < roundedDist s x :=
  sqrt_pos.2 (roundedDist_arg_pos hs x)

lemma contDiff_roundedDist (hs : 0 < s) : ContDiff ℝ ∞ (roundedDist s) :=
  ((contDiff_id.pow 2).add (contDiff_const.mul
    (Skein.contDiff_bend.comp ((contDiff_id.div_const s).pow 2)))).sqrt
    fun x => (roundedDist_arg_pos hs x).ne'

lemma roundedDist_sq (hs : 0 < s) (x : ℝ) :
    roundedDist s x ^ 2 = x ^ 2 + 4 * s ^ 2 * Skein.bend ((x / s) ^ 2) :=
  sq_sqrt (roundedDist_arg_pos hs x).le

lemma roundedDist_neg (s x : ℝ) : roundedDist s (-x) = roundedDist s x := by
  simp [roundedDist, neg_div]

lemma roundedDist_eq_abs (hs : 0 < s) (h : s / 2 ≤ |x|) : roundedDist s x = |x| := by
  rw [roundedDist, Skein.bend_eq_zero, mul_zero, add_zero, sqrt_sq_eq_abs]
  rw [← sq_abs, abs_div, abs_of_pos hs, div_pow, le_div_iff₀ (by positivity)]
  nlinarith

lemma abs_le_roundedDist (hs : 0 < s) (x : ℝ) : |x| ≤ roundedDist s x :=
  abs_le_of_sq_le_sq (by
    rw [roundedDist_sq hs]
    nlinarith [Skein.bend_nonneg ((x / s) ^ 2), sq_nonneg s]) (roundedDist_pos hs x).le

lemma roundedDist_le (hs : 0 < s) (x : ℝ) : roundedDist s x ≤ |x| + s / 2 := by
  rw [roundedDist, sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Skein.bend_le ((x / s) ^ 2), sq_abs x, abs_nonneg x, sq_nonneg s,
    mul_nonneg (abs_nonneg x) hs.le]

/-- The share of a unit passed at the diagonal coordinate `x` of two rounded corners. -/
def turnShare (s x : ℝ) : ℝ := (1 + roundedDist s x - roundedDist s (x - 1)) / 2

lemma contDiff_turnShare (hs : 0 < s) : ContDiff ℝ ∞ (turnShare s) :=
  (((contDiff_const.add (contDiff_roundedDist hs)).sub ((contDiff_roundedDist hs).comp
    (contDiff_id.sub contDiff_const))).div_const 2)

lemma turnShare_one_sub (s x : ℝ) : turnShare s (1 - x) = 1 - turnShare s x := by
  rw [turnShare, turnShare, show 1 - x - 1 = -x by ring, roundedDist_neg,
    ← roundedDist_neg s (1 - x), neg_sub]
  ring

lemma turnShare_of_le_half (hs : 0 < s) (hs' : s ≤ 1 / 8) (h : x ≤ 1 / 2) :
    turnShare s x = (x + roundedDist s x) / 2 := by
  rw [turnShare, roundedDist_eq_abs hs (x := x - 1) (by rw [abs_of_neg] <;> linarith),
    abs_of_neg (by linarith : x - 1 < 0)]
  ring

lemma turnShare_of_le (hs : 0 < s) (hs' : s ≤ 1 / 8) (h : x ≤ -(s / 2)) : turnShare s x = 0 := by
  rw [turnShare_of_le_half hs hs' (by linarith), roundedDist_eq_abs hs (by
    rw [abs_of_neg] <;> linarith), abs_of_neg (by linarith)]
  ring

lemma turnShare_of_ge (hs : 0 < s) (hs' : s ≤ 1 / 8) (h : 1 + s / 2 ≤ x) : turnShare s x = 1 := by
  have := turnShare_one_sub s x
  rw [turnShare_of_le hs hs' (by linarith : 1 - x ≤ -(s / 2))] at this
  linarith

lemma turnShare_middle (hs : 0 < s) (h : x ∈ Icc (s / 2) (1 - s / 2)) :
    turnShare s x = x := by
  rw [turnShare, roundedDist_eq_abs hs (h.1.trans (le_abs_self _)),
    roundedDist_eq_abs hs (x := x - 1) (by rw [abs_of_neg] <;> linarith [h.2]),
    abs_of_nonneg (by linarith [h.1]), abs_of_nonpos (by linarith [h.2] : x - 1 ≤ 0)]
  ring

/-- Near the first corner the turn stays in its window. -/
lemma turnShare_of_abs_lt (hs : 0 < s) (hs' : s ≤ 1 / 8) (h : |x| < s / 2) :
    turnShare s x ∈ Ico 0 s ∧ |x - turnShare s x| < s := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [turnShare_of_le_half hs hs' (by linarith)]
  have a := abs_le_roundedDist hs x
  have b := roundedDist_le hs x
  have := roundedDist_pos hs x
  refine ⟨⟨by linarith [neg_le_abs x], by linarith⟩, abs_lt.2 ⟨by linarith, ?_⟩⟩
  linarith [le_abs_self x]

lemma turnShare_mem (hs : 0 < s) (hs' : s ≤ 1 / 8) (x : ℝ) : turnShare s x ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt x (1 / 2) with h | h
  · rw [turnShare_of_le_half hs hs' h]
    refine ⟨by linarith [neg_le_abs x, abs_le_roundedDist hs x], ?_⟩
    rcases le_or_gt 0 x with h0 | h0
    · linarith [roundedDist_le hs x, abs_of_nonneg h0]
    · linarith [roundedDist_le hs x, abs_of_neg h0]
  · have h' : 1 - x ≤ 1 / 2 := by linarith
    have e : turnShare s x = 1 - turnShare s (1 - x) := by rw [turnShare_one_sub, sub_sub_cancel]
    rw [e, turnShare_of_le_half hs hs' h']
    refine ⟨?_, by linarith [neg_le_abs (1 - x), abs_le_roundedDist hs (1 - x)]⟩
    rcases le_or_gt 0 (1 - x) with h0 | h0
    · linarith [roundedDist_le hs (1 - x), abs_of_nonneg h0]
    · linarith [roundedDist_le hs (1 - x), abs_of_neg h0]

lemma neg_of_turnShare_eq_zero (hs : 0 < s) (hs' : s ≤ 1 / 8) (h : turnShare s x = 0) :
    x < 0 := by
  by_contra hx
  push Not at hx
  rcases le_or_gt x (1 / 2) with h' | h'
  · rw [turnShare_of_le_half hs hs' h'] at h
    linarith [roundedDist_pos hs x]
  · have e := turnShare_one_sub s x
    rw [h, turnShare_of_le_half hs hs' (by linarith : 1 - x ≤ 1 / 2)] at e
    rcases le_or_gt 0 (1 - x) with h0 | h0
    · linarith [roundedDist_le hs (1 - x), abs_of_nonneg h0]
    · linarith [roundedDist_le hs (1 - x), abs_of_neg h0]

lemma one_lt_of_turnShare_eq_one (hs : 0 < s) (hs' : s ≤ 1 / 8) (h : turnShare s x = 1) :
    1 < x := by
  linarith [neg_of_turnShare_eq_zero hs hs'
    (show turnShare s (1 - x) = 0 by rw [turnShare_one_sub, h, sub_self])]

/-- Along the turn the height stays in the band. -/
lemma abs_sub_turnShare_le (hs : 0 < s) (hs' : s ≤ 1 / 8) (hε : s ≤ ε)
    (hx : x ∈ Icc (-ε) (1 + ε)) : |x - turnShare s x| ≤ ε := by
  have key : ∀ y, -ε ≤ y → y ≤ 1 / 2 → |y - turnShare s y| ≤ ε := fun y hy hy' => by
    rcases le_or_gt y (-(s / 2)) with h1 | h1
    · rw [turnShare_of_le hs hs' h1, sub_zero, abs_of_neg] <;> linarith
    rcases lt_or_ge y (s / 2) with h2 | h2
    · exact (turnShare_of_abs_lt hs hs' (abs_lt.2 ⟨h1, h2⟩)).2.le.trans hε
    · rw [turnShare_middle hs ⟨h2, by linarith⟩, sub_self, abs_zero]
      linarith
  rcases le_or_gt x (1 / 2) with h | h
  · exact key x hx.1 h
  · have := key (1 - x) (by linarith [hx.2]) (by linarith)
    rwa [turnShare_one_sub, show 1 - x - (1 - turnShare s x) = -(x - turnShare s x) by ring,
      abs_neg] at this

/-- The periodic staircase of a rise in a window round the integers. -/
def risingLift (f : ℝ → ℝ) (t : ℝ) : ℝ := ⌊t + 1 / 2⌋ + f (t - ⌊t + 1 / 2⌋)

lemma risingLift_add_int (f : ℝ → ℝ) (t : ℝ) (m : ℤ) :
    risingLift f (t + m) = risingLift f t + m := by
  rw [risingLift, risingLift, show t + m + 1 / 2 = t + 1 / 2 + m by ring, Int.floor_add_intCast]
  push_cast
  ring_nf

/-- The rise by one in the middle half of the window of width `2ε`. -/
def windowStep (ε t : ℝ) : ℝ := step (-(ε / 2)) (ε / 2) t

/-- The share of a unit passed at the time `t` in a window of width `2ε`, between `0` before and
`1` after it. The height that it leaves to a strand that runs up with speed one and turns by a
unit stays in the band, negative where nothing and positive where all is passed. -/
structure IsTurn (ε : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  before : ∀ t ≤ -ε, f t = 0
  after : ∀ t, ε ≤ t → f t = 1
  mem : ∀ t, f t ∈ Icc (0 : ℝ) 1
  band : ∀ t, |t| ≤ ε → |t + windowStep ε t - f t| ≤ ε
  zero : ∀ t, f t = 0 → t + windowStep ε t < 0
  one : ∀ t, f t = 1 → 1 < t + windowStep ε t

lemma windowStep_of_le (hε : 0 < ε) {t : ℝ} (h : t ≤ -(ε / 2)) : windowStep ε t = 0 :=
  step_of_le (by linarith) h

lemma windowStep_of_ge (hε : 0 < ε) {t : ℝ} (h : ε / 2 ≤ t) : windowStep ε t = 1 :=
  step_of_ge (by linarith) h

theorem isTurn_windowStep (hε : 0 < ε) : IsTurn ε (windowStep ε) where
  smooth := contDiff_step _ _
  before _ h := windowStep_of_le hε (by linarith)
  after _ h := windowStep_of_ge hε (by linarith)
  mem _ := ⟨step_nonneg _ _ _, step_le_one _ _ _⟩
  band t h := by rwa [add_sub_cancel_right]
  zero t h := by
    rw [h, add_zero]
    by_contra h'
    exact (step_pos (show -(ε / 2) < ε / 2 by linarith)
      (show -(ε / 2) < t by linarith)).ne' h
  one t h := by
    rw [h, lt_add_iff_pos_left]
    by_contra h'
    exact (step_lt_one (show -(ε / 2) < ε / 2 by linarith) (show t < ε / 2 by linarith)).ne h

lemma windowTime_mem {t : ℝ} (h : |t| ≤ ε) :
    t + windowStep ε t ∈ Icc (-ε) (1 + ε) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h0 := step_nonneg (-(ε / 2)) (ε / 2) t
  have h0' := step_le_one (-(ε / 2)) (ε / 2) t
  simp only [windowStep]
  constructor <;> linarith

lemma windowTime_mem_window (hε : 0 < ε) {x : ℝ} (h : x ∈ Icc (-ε) (1 + ε)) :
    ∃ t, |t| ≤ ε ∧ t + windowStep ε t = x := by
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith : -ε ≤ ε)
    (continuous_id.add (contDiff_step (-(ε / 2)) (ε / 2)).continuous).continuousOn
    (show x ∈ Icc (-ε + windowStep ε (-ε)) (ε + windowStep ε ε) by
      rw [windowStep_of_le hε (by linarith), windowStep_of_ge hε (by linarith)]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩)
  exact ⟨t, abs_le.2 ht, e⟩

theorem isTurn_turnShare (hs : 0 < s) (hs' : s ≤ 1 / 8) (hε : s ≤ ε) :
    IsTurn ε fun t => turnShare s (t + windowStep ε t) where
  smooth := (contDiff_turnShare hs).comp (contDiff_id.add (contDiff_step _ _))
  before t h := turnShare_of_le hs hs' (by
    rw [windowStep_of_le (by linarith) (by linarith)]; linarith)
  after t h := turnShare_of_ge hs hs' (by
    rw [windowStep_of_ge (by linarith) (by linarith)]; linarith)
  mem _ := turnShare_mem hs hs' _
  band t h := abs_sub_turnShare_le hs hs' hε (windowTime_mem h)
  zero _ h := neg_of_turnShare_eq_zero hs hs' h
  one _ h := one_lt_of_turnShare_eq_one hs hs' h

/-- Between two turns lie turns. -/
theorem IsTurn.combine (hf : IsTurn ε f) (hg : IsTurn ε g) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsTurn ε fun t => (1 - r) * f t + r * g t where
  smooth := (contDiff_const.mul hf.smooth).add (contDiff_const.mul hg.smooth)
  before t h := by rw [hf.before t h, hg.before t h]; ring
  after t h := by rw [hf.after t h, hg.after t h]; ring
  mem t := (convex_Icc (0 : ℝ) 1) (hf.mem t) (hg.mem t) (by linarith [hr.2]) hr.1 (by ring)
  band t h := by
    obtain ⟨a1, a2⟩ := abs_le.1 (hf.band t h)
    obtain ⟨b1, b2⟩ := abs_le.1 (hg.band t h)
    refine abs_le.2 ?_
    constructor <;>
      linarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 hr.2),
        mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 hr.2), mul_le_mul_of_nonneg_left b1 hr.1,
        mul_le_mul_of_nonneg_left b2 hr.1]
  zero t h := by
    rcases hr.1.eq_or_lt with rfl | h0
    · exact hf.zero t (by simpa using h)
    · refine hg.zero t (le_antisymm (le_of_mul_le_mul_left ?_ h0) (hg.mem t).1)
      nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (hf.mem t).1]
  one t h := by
    rcases hr.1.eq_or_lt with rfl | h0
    · exact hf.one t (by simpa using h)
    · refine hg.one t (le_antisymm (hg.mem t).2 (le_of_mul_le_mul_left ?_ h0))
      nlinarith [mul_le_mul_of_nonneg_left (hf.mem t).2 (sub_nonneg.2 hr.2)]

variable (hf : IsTurn ε f) (hε : ε ≤ 1 / 4)
include hf hε

/-- Near an integer the staircase is the rise. -/
lemma IsTurn.risingLift_eq {t : ℝ} {m : ℤ} (h : |t - m| ≤ 1 - ε) :
    risingLift f t = m + f (t - m) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  suffices ∀ u, |u| ≤ 1 - ε → risingLift f u = f u by
    rw [← sub_add_cancel t (m : ℝ), risingLift_add_int, this _ h]
    ring_nf
  intro u hu
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have hε0 : 0 < ε := not_le.1 fun h => zero_ne_one
    ((hf.before 0 (by linarith)).symm.trans (hf.after 0 h))
  rcases lt_or_ge u (-(1 / 2)) with h0 | h0
  · rw [risingLift, Int.floor_eq_iff.2 (⟨by push_cast; linarith, by push_cast; linarith⟩ :
      ((-1 : ℤ) : ℝ) ≤ u + 1 / 2 ∧ u + 1 / 2 < ((-1 : ℤ) : ℝ) + 1),
      hf.after _ (by push_cast; linarith), hf.before u (by linarith)]
    simp
  rcases lt_or_ge u (1 / 2) with h3 | h3
  · rw [risingLift, Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩]
    simp
  · rw [risingLift, Int.floor_eq_iff.2 (⟨by push_cast; linarith, by push_cast; linarith⟩ :
      ((1 : ℤ) : ℝ) ≤ u + 1 / 2 ∧ u + 1 / 2 < ((1 : ℤ) : ℝ) + 1),
      hf.before _ (by push_cast; linarith), hf.after u (by linarith)]
    simp

lemma IsTurn.contDiff_risingLift : ContDiff ℝ ∞ (risingLift f) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  set m := ⌊t + 1 / 2⌋
  have h1 := Int.floor_le (t + 1 / 2)
  have h2 := Int.lt_floor_add_one (t + 1 / 2)
  have hd : ContDiffAt ℝ ∞ (fun u => (m : ℝ) + f (u - m)) t :=
    (contDiff_const.add (hf.smooth.comp (contDiff_id.sub contDiff_const))).contDiffAt
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds
    (show |t - m| < 1 - ε from abs_lt.2 ⟨by linarith, by linarith⟩)] with u hu
  exact hf.risingLift_eq hε (le_of_lt hu)

omit hε in
/-- Off the windows the staircase is an integer. -/
lemma IsTurn.exists_int_of_off {t : ℝ} (h : ∀ m : ℤ, ε < |t - m|) :
    ∃ j : ℤ, risingLift f t = j ∧ ∀ g, IsTurn ε g → risingLift g t = j := by
  set m := ⌊t + 1 / 2⌋
  have h1 := Int.floor_le (t + 1 / 2)
  have h2 := Int.lt_floor_add_one (t + 1 / 2)
  rcases lt_abs.1 (h m) with h3 | h3
  · refine ⟨m + 1, ?_, fun g hg => ?_⟩
    · rw [risingLift, hf.after _ h3.le]; push_cast; rfl
    · rw [risingLift, hg.after _ h3.le]; push_cast; rfl
  · refine ⟨m, ?_, fun g hg => ?_⟩
    · rw [risingLift, hf.before _ (by linarith), add_zero]
    · rw [risingLift, hg.before _ (by linarith), add_zero]

omit hf hε in
/-- The turn in the window is one smoothing model in it and the two axes outside. -/
theorem exists_turnShare_iff (hs : 0 < s) (hsε : 2 * s ≤ ε) (hε : ε ≤ 1 / 8) {u w : ℝ}
    (hw : |w| ≤ ε) :
    (∃ x ∈ Icc (-ε) (1 + ε), ∃ k : ℤ, u + k = turnShare s x ∧ w = x - turnShare s x) ↔
      (∃ k : ℤ, |u + k| < s ∧ |w| < s ∧
          (u + k) * w = -(s ^ 2 * Skein.bend (((u + k + w) / s) ^ 2))) ∨
        (¬∃ k : ℤ, |u + k| < s ∧ |w| < s) ∧ ((∃ k : ℤ, u + k = 0) ∨ w = 0) := by
  have hs' : s ≤ 1 / 8 := by linarith
  constructor
  · rintro ⟨x, hx, k, hu, rfl⟩
    set F := turnShare s x with hF
    by_cases hbox : ∃ j : ℤ, |u + j| < s ∧ |x - F| < s
    · obtain ⟨j, hj, hW⟩ := hbox
      refine .inl ⟨j, hj, hW, ?_⟩
      obtain ⟨a1, a2⟩ := abs_lt.1 hj
      obtain ⟨b1, b2⟩ := abs_lt.1 hW
      obtain ⟨f0, f1⟩ := turnShare_mem hs hs' x
      rw [← hF] at f0 f1
      have hd : F - ((k - j : ℤ) : ℝ) = u + j := by push_cast; linarith
      have e : ∀ {a b : ℝ}, roundedDist s (a + b) ^ 2 = (a - b) ^ 2 →
          a * b = -(s ^ 2 * Skein.bend (((a + b) / s) ^ 2)) := fun {a b} h => by
        rw [roundedDist_sq hs] at h
        linarith
      rcases le_or_gt (k - j) 0 with hk | hk
      · have : k - j = 0 := by
          have : (-1 : ℝ) < ((k - j : ℤ) : ℝ) := by linarith
          have : -1 < k - j := by exact_mod_cast this
          omega
        rw [this] at hd
        push_cast at hd
        refine e ?_
        have hx2 : x ≤ 1 / 2 := by linarith
        rw [hF, turnShare_of_le_half hs hs' hx2] at hd ⊢
        rw [show u + j + (x - (x + roundedDist s x) / 2) = x by linarith]
        congr 1
        linarith
      · have : k - j = 1 := by
          have : ((k - j : ℤ) : ℝ) < 2 := by linarith
          have : k - j < 2 := by exact_mod_cast this
          omega
        rw [this] at hd
        push_cast at hd
        refine e ?_
        have hx2 : 1 - x ≤ 1 / 2 := by linarith
        have e1 := turnShare_one_sub s x
        rw [turnShare_of_le_half hs hs' hx2, ← hF] at e1
        rw [show u + j + (x - F) = -(1 - x) by linarith, roundedDist_neg,
          show u + j - (x - F) = -roundedDist s (1 - x) by linarith, neg_sq]
    · refine .inr ⟨hbox, ?_⟩
      rcases le_or_gt x (-(s / 2)) with h1 | h1
      · exact .inl ⟨k, hu.trans (turnShare_of_le hs hs' h1)⟩
      rcases lt_or_ge x (s / 2) with h2 | h2
      · obtain ⟨⟨c, d⟩, e⟩ := turnShare_of_abs_lt hs hs' (abs_lt.2 ⟨h1, h2⟩)
        exact absurd ⟨k, by rw [hu, abs_of_nonneg c]; exact d, e⟩ hbox
      rcases le_or_gt x (1 - s / 2) with h3 | h3
      · exact .inr (by rw [hF, turnShare_middle hs ⟨h2, h3⟩, sub_self])
      rcases lt_or_ge x (1 + s / 2) with h4 | h4
      · obtain ⟨⟨c, d⟩, e⟩ := turnShare_of_abs_lt hs hs'
          (x := 1 - x) (abs_lt.2 ⟨by linarith, by linarith⟩)
        rw [turnShare_one_sub, ← hF] at c d e
        refine absurd ⟨k - 1, ?_, ?_⟩ hbox
        · push_cast
          rw [show u + ((k : ℝ) - 1) = -(1 - F) by linarith, abs_neg, abs_of_nonneg c]
          exact d
        · rwa [show x - F = -(1 - x - (1 - F)) by ring, abs_neg]
      · exact .inl ⟨k - 1, by rw [hF, turnShare_of_ge hs hs' h4] at hu; push_cast; linarith⟩
  · rintro (⟨k, hu, hw', e⟩ | ⟨hbox, hax⟩)
    · obtain ⟨a1, a2⟩ := abs_lt.1 hu
      obtain ⟨b1, b2⟩ := abs_lt.1 hw'
      set q := u + k + w with hq
      have hd : (u + k - w) ^ 2 = roundedDist s q ^ 2 := by rw [roundedDist_sq hs]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hd with h | h
      · refine ⟨q, ⟨by linarith, by linarith⟩, k, ?_, ?_⟩ <;>
          rw [turnShare_of_le_half hs hs' (by linarith : q ≤ 1 / 2)] <;> linarith
      · have e1 : turnShare s (1 + q) = 1 - (-q + roundedDist s q) / 2 := by
          rw [show 1 + q = 1 - -q by ring, turnShare_one_sub,
            turnShare_of_le_half hs hs' (by linarith : -q ≤ 1 / 2), roundedDist_neg]
        refine ⟨1 + q, ⟨by linarith, by linarith⟩, k + 1, ?_, ?_⟩ <;> rw [e1] <;>
          push_cast <;> linarith
    · obtain ⟨b1, b2⟩ := abs_le.1 hw
      rcases hax with ⟨k, hk⟩ | rfl
      · have hw2 : s ≤ |w| :=
          not_lt.1 fun h => hbox ⟨k, by rw [hk, abs_zero]; exact hs, h⟩
        rcases le_abs.1 hw2 with h | h
        · refine ⟨1 + w, ⟨by linarith, by linarith⟩, k + 1, ?_, ?_⟩ <;>
            rw [turnShare_of_ge hs hs' (by linarith)] <;> push_cast <;> linarith
        · refine ⟨w, ⟨b1, by linarith⟩, k, ?_, ?_⟩ <;>
            rw [turnShare_of_le hs hs' (by linarith)] <;> linarith
      · have h0 := Int.fract_nonneg u
        have h1 := Int.fract_lt_one u
        have e : u + ((-⌊u⌋ : ℤ) : ℝ) = Int.fract u := by push_cast; rw [Int.fract]; ring
        have e' : u + ((-⌊u⌋ - 1 : ℤ) : ℝ) = Int.fract u - 1 := by push_cast; rw [Int.fract]; ring
        have g0 : s ≤ Int.fract u := not_lt.1 fun h => hbox ⟨-⌊u⌋, by
          rw [e, abs_of_nonneg h0]; exact h, by simpa using hs⟩
        have g1 : Int.fract u ≤ 1 - s := not_lt.1 fun h => hbox ⟨-⌊u⌋ - 1, by
          rw [e', abs_of_neg (by linarith)]; linarith, by simpa using hs⟩
        refine ⟨Int.fract u, ⟨by linarith, by linarith⟩, -⌊u⌋, ?_, ?_⟩ <;>
          rw [turnShare_middle hs ⟨by linarith, by linarith⟩]
        · exact e
        · simp

end Canon.PretzelTwoThree

end
