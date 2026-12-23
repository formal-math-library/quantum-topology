import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.TwistLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The angles of the germ along a component

Along a component of the drawing of an alternating code, parametrised by `[0, 1]` from an over
visit, an angle is measured in the normal plane: `0` is to the left, `π / 2` is up, and increasing
angles twist positively. A schedule fixes the times at which the two strips of a germ may turn:
on the first edge the visits of the other drawing, a twist interval and a closing interval, and
on each later edge one flat interval. The front angle, the twist and their difference, the back
angle, are then explicit, and so are the times at which a strip is level, with its side.

## Main definitions

* `Canon.Flyping.GermSchedule`: the times, with `front`, `twist` and `back`.

## Main results

* `Canon.Flyping.GermSchedule.isTwistLift_twist`
* `Canon.Flyping.GermSchedule.sin_front_eq_zero_iff`,
  `Canon.Flyping.GermSchedule.sin_back_eq_zero_iff`
-/

noncomputable section

open Set Real Finset Function

namespace Canon.Flyping

/-- Linear from `0` at `a` to `1` at `b`, constant before and after. -/
def ramp (a b x : ℝ) : ℝ := max 0 (min 1 ((x - a) / (b - a)))

/-- A function on `[0, 1)` extended so that it grows by `c` in each period. -/
def shiftExtend (c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (Int.fract x) + c * ⌊x⌋

section ramp

variable {a b x : ℝ}

theorem ramp_of_le (h : a < b) (hx : x ≤ a) : ramp a b x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)))

theorem ramp_of_ge (h : a < b) (hx : b ≤ x) : ramp a b x = 1 := by
  rw [ramp, min_eq_left ((one_le_div (sub_pos.2 h)).2 (by linarith)), max_eq_right zero_le_one]

theorem ramp_of_mem (h : a < b) (hx : x ∈ Icc a b) : ramp a b x = (x - a) / (b - a) := by
  rw [ramp, min_eq_right ((div_le_one (sub_pos.2 h)).2 (by linarith [hx.2])),
    max_eq_right (div_nonneg (by linarith [hx.1]) (by linarith))]

theorem continuous_ramp (a b : ℝ) : Continuous (ramp a b) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

end ramp

section shiftExtend

variable {c : ℝ} {f : ℝ → ℝ}

theorem shiftExtend_add_one (x : ℝ) : shiftExtend c f (x + 1) = shiftExtend c f x + c := by
  simp only [shiftExtend, Int.fract_add_one, Int.floor_add_one]
  push_cast
  ring

/-- On the unit interval the extension is the function, if that fits at the ends. -/
theorem shiftExtend_of_mem (h : f 1 = f 0 + c) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    shiftExtend c f x = f x := by
  rcases hx.2.eq_or_lt with rfl | h1
  · simp [shiftExtend, h]
  · simp [shiftExtend, Int.fract_eq_self.2 ⟨hx.1, h1⟩, Int.floor_eq_zero_iff.2 ⟨hx.1, h1⟩]

/-- The extension of a continuous function that fits at the ends is continuous. -/
theorem continuous_shiftExtend (hf : Continuous f) (h : f 1 = f 0 + c) :
    Continuous (shiftExtend c f) := by
  have e : shiftExtend c f = fun x => (fun y => f y - c * y) (Int.fract x) + c * x := by
    funext x
    simp only [shiftExtend]
    linear_combination c * Int.fract_add_floor x
  rw [e]
  exact ((hf.sub (continuous_const.mul continuous_id)).continuousOn.comp_fract''
    (by simp [h])).add (continuous_const.mul continuous_id)

end shiftExtend

/-- The times of a germ on a component: the visits `z` of the other drawing, the twist interval
from `twistStart` to `twistEnd` and the closing interval up to `close` on the first edge, and
one interval on each of the later edges, whose number is odd. -/
structure GermSchedule where
  /-- The extra whole turns of the front strip. -/
  degree : ℕ
  /-- Half the number of the later edges, rounded down. -/
  halfEdges : ℕ
  /-- The number of the visits of the other drawing, less one. -/
  lastVisit : ℕ
  /-- The visits of the other drawing. -/
  z : ℕ → ℝ
  /-- The start of the twist interval. -/
  twistStart : ℝ
  /-- The end of the twist interval. -/
  twistEnd : ℝ
  /-- The end of the closing interval. -/
  close : ℝ
  /-- The start of the interval on a later edge. -/
  edgeStart : ℕ → ℝ
  /-- The end of the interval on a later edge. -/
  edgeEnd : ℕ → ℝ
  z_pos : 0 < z 0
  z_lt : ∀ i < lastVisit, z i < z (i + 1)
  z_lt_twistStart : z lastVisit < twistStart
  twistStart_lt : twistStart < twistEnd
  twistEnd_lt : twistEnd < close
  close_lt : close < edgeStart 0
  edgeStart_lt : ∀ j ≤ 2 * halfEdges, edgeStart j < edgeEnd j
  edgeEnd_lt : ∀ j < 2 * halfEdges, edgeEnd j < edgeStart (j + 1)
  edgeEnd_lt_one : edgeEnd (2 * halfEdges) < 1

namespace GermSchedule

variable (S : GermSchedule)

/-- The front angle on `[0, 1]`. -/
def frontBase (x : ℝ) : ℝ :=
  π / 2 + (2 * S.degree - 1) * π * ramp S.twistStart S.twistEnd x -
    π * ∑ j ∈ range (2 * S.halfEdges + 1), ramp (S.edgeStart j) (S.edgeEnd j) x

/-- The twist on `[0, 1]`. -/
def twistBase (x : ℝ) : ℝ :=
  -(π / 4) + π / 4 * ramp 0 (S.z 0) x +
    2 * π * ∑ i ∈ range S.lastVisit, ramp (S.z i) (S.z (i + 1)) x +
    π * ramp (S.z S.lastVisit) S.twistStart x + 3 * π / 4 * ramp S.twistEnd S.close x

/-- The angle of the front strip. -/
def front : ℝ → ℝ := shiftExtend (2 * π * (S.degree - (S.halfEdges + 1))) S.frontBase

/-- The angle from the back strip to the front strip. -/
def twist : ℝ → ℝ := shiftExtend (2 * π * (S.lastVisit + 1)) S.twistBase

/-- The angle of the back strip. -/
def back (x : ℝ) : ℝ := S.front x - S.twist x

theorem z_le {i k : ℕ} (h : i ≤ k) (hk : k ≤ S.lastVisit) : S.z i ≤ S.z k := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact (ih (by omega)).trans (S.z_lt k (by omega)).le

theorem edgeEnd_le_edgeStart {j k : ℕ} (h : j < k) (hk : k ≤ 2 * S.halfEdges) :
    S.edgeEnd j ≤ S.edgeStart k := by
  induction k, Nat.succ_le_of_lt h using Nat.le_induction with
  | base => exact (S.edgeEnd_lt j (by omega)).le
  | succ k hjk ih =>
    exact ((ih (by omega) (by omega)).trans (S.edgeStart_lt k (by omega)).le).trans
      (S.edgeEnd_lt k (by omega)).le

theorem z_mem {i : ℕ} (hi : i ≤ S.lastVisit) : S.z i ∈ Ioo 0 S.twistStart :=
  ⟨S.z_pos.trans_le (S.z_le i.zero_le hi), (S.z_le hi le_rfl).trans_lt S.z_lt_twistStart⟩

theorem edge_mem {j : ℕ} (hj : j ≤ 2 * S.halfEdges) :
    S.close < S.edgeStart j ∧ S.edgeEnd j < 1 := by
  constructor
  · rcases j.eq_zero_or_pos with rfl | h
    · exact S.close_lt
    · exact S.close_lt.trans
        ((S.edgeStart_lt 0 (Nat.zero_le _)).trans_le (S.edgeEnd_le_edgeStart h hj))
  · rcases hj.eq_or_lt with rfl | h
    · exact S.edgeEnd_lt_one
    · exact (((S.edgeEnd_le_edgeStart h le_rfl)).trans
        (S.edgeStart_lt _ le_rfl).le).trans_lt S.edgeEnd_lt_one

theorem twistStart_pos : 0 < S.twistStart := (S.z_mem le_rfl).1.trans (S.z_mem le_rfl).2

theorem close_lt_one : S.close < 1 :=
  ((S.edge_mem le_rfl).1.trans (S.edgeStart_lt _ le_rfl)).trans S.edgeEnd_lt_one

/-- Before the intervals of the later edges none of their ramps has begun. -/
theorem sum_edge_of_le {x : ℝ} (hx : x ≤ S.edgeStart 0) :
    ∑ j ∈ range (2 * S.halfEdges + 1), ramp (S.edgeStart j) (S.edgeEnd j) x = 0 := by
  refine sum_eq_zero fun j hj => ?_
  have hj' : j ≤ 2 * S.halfEdges := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine ramp_of_le (S.edgeStart_lt j hj') ?_
  rcases j.eq_zero_or_pos with rfl | h
  · exact hx
  · linarith [S.edgeEnd_le_edgeStart h hj', S.edgeStart_lt 0 (Nat.zero_le _)]

/-- In the interval of a later edge the ramps before it are over and those after have not begun. -/
theorem sum_edge_of_mem {x : ℝ} {j : ℕ} (hj : j ≤ 2 * S.halfEdges)
    (hx : x ∈ Icc (S.edgeStart j) (S.edgeEnd j)) :
    ∑ k ∈ range (2 * S.halfEdges + 1), ramp (S.edgeStart k) (S.edgeEnd k) x =
      j + (x - S.edgeStart j) / (S.edgeEnd j - S.edgeStart j) := by
  have hsub : Finset.range (j + 1) ⊆ range (2 * S.halfEdges + 1) :=
    range_subset_range.2 (by omega)
  rw [← sum_subset hsub fun k hk hk' => ?_, sum_range_succ,
    sum_eq_card_nsmul (s := range j) (b := (1 : ℝ)) fun k hk => ?_,
    ramp_of_mem (S.edgeStart_lt j hj) hx]
  · simp
  · have hk' : k < j := Finset.mem_range.1 hk
    exact ramp_of_ge (S.edgeStart_lt k (by omega))
      ((S.edgeEnd_le_edgeStart hk' hj).trans hx.1)
  · simp only [Finset.mem_range] at hk hk'
    exact ramp_of_le (S.edgeStart_lt k (by omega))
      (hx.2.trans (S.edgeEnd_le_edgeStart (by omega) (by omega)))

/-- Outside the intervals of the later edges their ramps count to a whole number. -/
theorem exists_sum_edge_eq {x : ℝ}
    (h : ∀ j ≤ 2 * S.halfEdges, x ∉ Ioo (S.edgeStart j) (S.edgeEnd j)) :
    ∃ k : ℕ, ∑ j ∈ range (2 * S.halfEdges + 1), ramp (S.edgeStart j) (S.edgeEnd j) x = k := by
  refine ⟨∑ j ∈ range (2 * S.halfEdges + 1), if S.edgeEnd j ≤ x then 1 else 0, ?_⟩
  push_cast
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2 * S.halfEdges := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  split_ifs with he
  · exact ramp_of_ge (S.edgeStart_lt j hj') he
  · exact ramp_of_le (S.edgeStart_lt j hj') (not_lt.1 fun hs => h j hj' ⟨hs, not_le.1 he⟩)

theorem frontBase_zero : S.frontBase 0 = π / 2 := by
  have h0 := S.z_pos.le
  rw [frontBase, S.sum_edge_of_le (by linarith [S.close_lt, S.twistEnd_lt, S.twistStart_lt,
    S.twistStart_pos]), ramp_of_le S.twistStart_lt S.twistStart_pos.le]
  ring

theorem frontBase_one :
    S.frontBase 1 = S.frontBase 0 + 2 * π * (S.degree - (S.halfEdges + 1)) := by
  rw [frontBase_zero, frontBase, ramp_of_ge S.twistStart_lt
    (by linarith [S.twistEnd_lt, S.close_lt_one]),
    sum_eq_card_nsmul (b := (1 : ℝ)) fun j hj => ramp_of_ge
      (S.edgeStart_lt j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
      (S.edge_mem (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).2.le]
  simp
  ring

/-- The ramps between the visits at a time after the first `i` of them. -/
theorem sum_visit_of_mem {x : ℝ} {i : ℕ} (hi : i ≤ S.lastVisit) (hlo : S.z i ≤ x)
    (hhi : i < S.lastVisit → x ≤ S.z (i + 1)) :
    ∑ k ∈ range S.lastVisit, ramp (S.z k) (S.z (k + 1)) x =
      i + if i < S.lastVisit then (x - S.z i) / (S.z (i + 1) - S.z i) else 0 := by
  have hbefore : ∀ k ∈ range i, ramp (S.z k) (S.z (k + 1)) x = 1 := fun k hk => by
    simp only [Finset.mem_range] at hk
    exact ramp_of_ge (S.z_lt k (by omega)) ((S.z_le (by omega) hi).trans hlo)
  rcases hi.eq_or_lt with rfl | h
  · simp [sum_eq_card_nsmul hbefore]
  · rw [if_pos h, ← sum_subset (range_subset_range.2 (show i + 1 ≤ S.lastVisit from h))
      fun k hk hk' => ?_, sum_range_succ, sum_eq_card_nsmul hbefore,
      ramp_of_mem (S.z_lt i h) ⟨hlo, hhi h⟩]
    · simp
    · simp only [Finset.mem_range] at hk hk'
      exact ramp_of_le (S.z_lt k hk) ((hhi h).trans (S.z_le (by omega) hk.le))

/-- The twist before the first visit. -/
theorem twistBase_of_le {x : ℝ} (hx : x ∈ Icc 0 (S.z 0)) :
    S.twistBase x = -(π / 4) + π / 4 * (x / S.z 0) := by
  have h1 := (S.z_mem (Nat.zero_le S.lastVisit)).2
  rw [twistBase, ramp_of_mem S.z_pos hx, sum_eq_zero fun i hi => ramp_of_le
    (S.z_lt i (Finset.mem_range.1 hi)) (hx.2.trans (S.z_le i.zero_le (Finset.mem_range.1 hi).le)),
    ramp_of_le S.z_lt_twistStart (hx.2.trans (S.z_le (Nat.zero_le _) le_rfl)),
    ramp_of_le S.twistEnd_lt (by linarith [hx.2, S.twistStart_lt])]
  simp

/-- The twist between two visits, and after the last. -/
theorem twistBase_of_ge {x : ℝ} {i : ℕ} (hi : i ≤ S.lastVisit) (hlo : S.z i ≤ x)
    (hhi : i < S.lastVisit → x ≤ S.z (i + 1)) :
    S.twistBase x =
      2 * π * (i + if i < S.lastVisit then (x - S.z i) / (S.z (i + 1) - S.z i) else 0) +
        π * ramp (S.z S.lastVisit) S.twistStart x + 3 * π / 4 * ramp S.twistEnd S.close x := by
  rw [twistBase, ramp_of_ge S.z_pos ((S.z_le i.zero_le hi).trans hlo),
    S.sum_visit_of_mem hi hlo hhi]
  ring

theorem twistBase_one : S.twistBase 1 = S.twistBase 0 + 2 * π * (S.lastVisit + 1) := by
  have h1 := (S.z_mem le_rfl).2
  have h2 := S.close_lt_one
  rw [S.twistBase_of_ge le_rfl (by linarith [S.twistStart_lt, S.twistEnd_lt])
    (fun h => absurd h (lt_irrefl _)), S.twistBase_of_le ⟨le_rfl, S.z_pos.le⟩,
    ramp_of_ge S.z_lt_twistStart (by linarith [S.twistStart_lt, S.twistEnd_lt]),
    ramp_of_ge S.twistEnd_lt h2.le, if_neg (lt_irrefl _)]
  ring

theorem continuous_frontBase : Continuous S.frontBase :=
  ((continuous_const.add (continuous_const.mul (continuous_ramp _ _))).sub
    (continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_ramp _ _)))

theorem continuous_twistBase : Continuous S.twistBase :=
  (((continuous_const.add (continuous_const.mul (continuous_ramp _ _))).add
    (continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_ramp _ _))).add
    (continuous_const.mul (continuous_ramp _ _))).add
      (continuous_const.mul (continuous_ramp _ _))

theorem continuous_front : Continuous S.front :=
  continuous_shiftExtend S.continuous_frontBase S.frontBase_one

/-- The front angle gains the degree less half the visits, in turns, in a period. -/
theorem front_add_one (x : ℝ) :
    S.front (x + 1) = S.front x + 2 * π * (S.degree - (S.halfEdges + 1)) :=
  shiftExtend_add_one x

theorem front_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : S.front x = S.frontBase x :=
  shiftExtend_of_mem S.frontBase_one hx

theorem twist_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : S.twist x = S.twistBase x :=
  shiftExtend_of_mem S.twistBase_one hx

/-- On the first edge the front angle only turns in the twist interval. -/
theorem front_of_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ S.edgeStart 0) :
    S.front x = π / 2 + (2 * S.degree - 1) * π * ramp S.twistStart S.twistEnd x := by
  rw [S.front_of_mem ⟨hx, by linarith [S.edgeStart_lt 0 (Nat.zero_le _),
    (S.edge_mem (Nat.zero_le _)).2]⟩, frontBase, S.sum_edge_of_le hx']
  ring

/-- In the interval of a later edge the front angle turns back by half a turn. -/
theorem front_of_mem_edge {x : ℝ} {j : ℕ} (hj : j ≤ 2 * S.halfEdges)
    (hx : x ∈ Icc (S.edgeStart j) (S.edgeEnd j)) :
    S.front x =
      π / 2 + π * (2 * S.degree - 1 - j - (x - S.edgeStart j) /
        (S.edgeEnd j - S.edgeStart j)) := by
  have h1 := (S.edge_mem hj).1
  have h2 := S.twistStart_pos
  have h3 := S.twistStart_lt
  have h4 := S.twistEnd_lt
  rw [S.front_of_mem ⟨by linarith [hx.1], hx.2.trans (S.edge_mem hj).2.le⟩, frontBase,
    ramp_of_ge h3 (by linarith [hx.1]), S.sum_edge_of_mem hj hx]
  ring

theorem isTwistLift_twist : IsTwistLift S.lastVisit S.z S.twist where
  continuous := continuous_shiftExtend S.continuous_twistBase S.twistBase_one
  add_one := shiftExtend_add_one
  start := by
    rw [S.twist_of_mem ⟨le_rfl, zero_le_one⟩, S.twistBase_of_le ⟨le_rfl, S.z_pos.le⟩]
    simp
    constructor <;> linarith [pi_pos]
  value i hi := by
    have hz := S.z_mem hi
    have := S.close_lt_one
    have := S.twistStart_lt
    have := S.twistEnd_lt
    rw [S.twist_of_mem ⟨hz.1.le, by linarith [hz.2]⟩,
      S.twistBase_of_ge hi le_rfl fun h => (S.z_lt i h).le,
      ramp_of_le S.z_lt_twistStart (S.z_le hi le_rfl),
      ramp_of_le S.twistEnd_lt (by linarith [hz.2])]
    split_ifs <;> ring
  whole x hx k hk := by
    rw [S.twist_of_mem hx] at hk
    rcases lt_or_ge x (S.z 0) with h0 | h0
    · rw [S.twistBase_of_le ⟨hx.1, h0.le⟩] at hk
      have hs : x / S.z 0 ∈ Ico (0 : ℝ) 1 :=
        ⟨div_nonneg hx.1 S.z_pos.le, (div_lt_one S.z_pos).2 h0⟩
      have h1 : (k : ℤ) < 0 := by exact_mod_cast (show (k : ℝ) < 0 by nlinarith [pi_pos, hs.2])
      have h2 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by
        nlinarith [pi_pos, hs.1])
      omega
    classical
    obtain ⟨i, ⟨hi, hlo⟩, hmax⟩ : ∃ i, (i ≤ S.lastVisit ∧ S.z i ≤ x) ∧
        ∀ m, i < m → m ≤ S.lastVisit → x < S.z m :=
      ⟨Nat.findGreatest (fun i => S.z i ≤ x) S.lastVisit,
        ⟨Nat.findGreatest_le _, Nat.findGreatest_spec (P := fun i => S.z i ≤ x)
          (Nat.zero_le _) h0⟩,
        fun m hm hm' => not_le.1 (Nat.findGreatest_is_greatest hm hm')⟩
    rcases hlo.eq_or_lt with e | hlo'
    · exact ⟨i, hi, e.symm⟩
    exfalso
    rw [S.twistBase_of_ge hi hlo fun h => (hmax _ (by omega) h).le] at hk
    have hp := pi_pos
    by_cases h : i < S.lastVisit
    · have hx1 := hmax _ (Nat.lt_succ_self i) h
      rw [if_pos h, ramp_of_le S.z_lt_twistStart (hx1.le.trans (S.z_le h le_rfl)),
        ramp_of_le S.twistEnd_lt (by linarith [hx1, (S.z_mem (show i + 1 ≤ S.lastVisit from h)).2,
          S.twistStart_lt])] at hk
      have hs0 := div_pos (sub_pos.2 hlo') (sub_pos.2 (S.z_lt i h))
      have hs1 := (div_lt_one (sub_pos.2 (S.z_lt i h))).2 (sub_lt_sub_right hx1 _)
      have h1 : (i : ℤ) < k := by exact_mod_cast (show (i : ℝ) < k by nlinarith)
      have h2 : k < i + 1 := by exact_mod_cast (show (k : ℝ) < i + 1 by nlinarith)
      omega
    · obtain rfl : i = S.lastVisit := by omega
      rw [if_neg h, add_zero] at hk
      have ha : 0 < ramp (S.z S.lastVisit) S.twistStart x := by
        rw [ramp]
        exact lt_max_of_lt_right (lt_min one_pos
          (div_pos (sub_pos.2 hlo') (sub_pos.2 S.z_lt_twistStart)))
      have ha' : ramp (S.z S.lastVisit) S.twistStart x ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      have hb : 0 ≤ ramp S.twistEnd S.close x := le_max_left _ _
      have hb' : ramp S.twistEnd S.close x ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h1 : (S.lastVisit : ℤ) < k := by
        exact_mod_cast (show (S.lastVisit : ℝ) < k by nlinarith)
      have h2 : k < (S.lastVisit : ℤ) + 1 := by
        exact_mod_cast (show (k : ℝ) < S.lastVisit + 1 by nlinarith)
      omega

/-- The back angle gains the visits less in a period. -/
theorem back_add_one (x : ℝ) :
    S.back (x + 1) = S.back x +
      2 * π * (S.degree - (S.halfEdges + 1) - (S.lastVisit + 1)) := by
  simp only [back, S.front_add_one, S.isTwistLift_twist.add_one]
  ring

theorem continuous_back : Continuous S.back :=
  S.continuous_front.sub S.isTwistLift_twist.continuous


/-- The half turns of the front angle in the twist interval. -/
def twistSteps : ℕ := (2 * (S.degree : ℤ) - 1).natAbs

/-- The times in the twist interval at which the front strip is level. -/
def twistCrossing (l : ℕ) : ℝ :=
  S.twistStart + (S.twistEnd - S.twistStart) * ((2 * l + 1) / (2 * S.twistSteps))

theorem twistSteps_cast :
    (S.degree = 0 ∧ S.twistSteps = 1) ∨
      (0 < S.degree ∧ (S.twistSteps : ℝ) = 2 * S.degree - 1) := by
  rcases S.degree.eq_zero_or_pos with h | h
  · exact .inl ⟨h, by simp [twistSteps, h]⟩
  · refine .inr ⟨h, ?_⟩
    have e : (S.twistSteps : ℤ) = 2 * (S.degree : ℤ) - 1 := Int.natAbs_of_nonneg (by omega)
    exact_mod_cast e

theorem twistSteps_pos : 0 < S.twistSteps := by
  have := Int.natAbs_pos.2 (show (2 * (S.degree : ℤ) - 1) ≠ 0 by omega)
  exact this

theorem twistCrossing_mem {l : ℕ} (hl : l < S.twistSteps) :
    S.twistCrossing l ∈ Ioo S.twistStart S.twistEnd := by
  have hr : (0 : ℝ) < S.twistSteps := Nat.cast_pos.2 S.twistSteps_pos
  have h1 : (l : ℝ) + 1 ≤ S.twistSteps := by exact_mod_cast hl
  have hw := sub_pos.2 S.twistStart_lt
  have hlt : (2 * (l : ℝ) + 1) / (2 * S.twistSteps) < 1 :=
    (div_lt_one (by positivity)).2 (by linarith)
  have hpos : 0 < (2 * (l : ℝ) + 1) / (2 * S.twistSteps) := by positivity
  constructor <;> simp only [twistCrossing] <;> nlinarith

/-- An angle that is a share of half turns on from upright is level at the half-way marks. -/
private theorem sin_eq_zero_iff_half {t : ℝ} :
    sin (π / 2 + π * t) = 0 ↔ ∃ k : ℤ, t = k + 1 / 2 := by
  rw [add_comm, sin_add_pi_div_two, Real.cos_eq_zero_iff]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  have := mul_left_cancel₀ pi_ne_zero (show π * t = π * (k + 1 / 2) by rw [h]; ring)
  linarith

/-- On the first edge the front strip is level at the crossings in the twist interval only. -/
theorem sin_front_eq_zero_iff_of_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ S.edgeStart 0) :
    sin (S.front x) = 0 ↔ ∃ l < S.twistSteps, x = S.twistCrossing l := by
  have hw := sub_pos.2 S.twistStart_lt
  have hr : (0 : ℝ) < S.twistSteps := Nat.cast_pos.2 S.twistSteps_pos
  rw [S.front_of_le hx hx', show (2 * (S.degree : ℝ) - 1) * π * ramp S.twistStart S.twistEnd x =
    π * ((2 * S.degree - 1) * ramp S.twistStart S.twistEnd x) by ring, sin_eq_zero_iff_half]
  constructor
  · rintro ⟨k, hk⟩
    have hmem : x ∈ Ioo S.twistStart S.twistEnd := by
      by_contra hcon
      have hno : ∀ m : ℤ, (m : ℝ) ≠ k + 1 / 2 := fun m e => by
        have : ((2 * m : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
        have : (2 * m : ℤ) = 2 * k + 1 := by exact_mod_cast this
        omega
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hcon
      rcases hcon with h | h
      · rw [ramp_of_le S.twistStart_lt h] at hk
        exact hno 0 (by simpa using hk)
      · rw [ramp_of_ge S.twistStart_lt h] at hk
        exact hno (2 * S.degree - 1) (by push_cast; linarith)
    rw [ramp_of_mem S.twistStart_lt (Ioo_subset_Icc_self hmem)] at hk
    set s := (x - S.twistStart) / (S.twistEnd - S.twistStart) with hs
    have hs0 : 0 < s := div_pos (sub_pos.2 hmem.1) hw
    have hs1 : s < 1 := (div_lt_one hw).2 (by linarith [hmem.2])
    have hx2 : x = S.twistStart + (S.twistEnd - S.twistStart) * s := by
      rw [hs, mul_div_cancel₀ _ hw.ne']; ring
    obtain ⟨l, hl⟩ : ∃ l : ℕ, s * S.twistSteps = l + 1 / 2 := by
      rcases S.twistSteps_cast with ⟨hd, hr1⟩ | ⟨hd, hr1⟩
      · refine ⟨0, ?_⟩
        simp only [hd, hr1, Nat.cast_zero, Nat.cast_one] at hk ⊢
        have h1 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith)
        have h2 : -2 < k := by exact_mod_cast (show (-2 : ℝ) < k by linarith)
        obtain rfl : k = -1 := by omega
        push_cast at hk
        linarith
      · rw [← hr1] at hk
        have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith)
        obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = l := ⟨k.toNat, by omega⟩
        exact ⟨l, by push_cast at hk; linarith⟩
    refine ⟨l, ?_, ?_⟩
    · exact_mod_cast (show (l : ℝ) < S.twistSteps by nlinarith)
    · rw [twistCrossing, hx2, eq_div_iff hr.ne' |>.2 hl]
      ring
  · rintro ⟨l, hl, rfl⟩
    rw [ramp_of_mem S.twistStart_lt (Ioo_subset_Icc_self (S.twistCrossing_mem hl)), twistCrossing,
      add_sub_cancel_left, mul_div_cancel_left₀ _ hw.ne']
    rcases S.twistSteps_cast with ⟨hd, hr1⟩ | ⟨hd, hr1⟩
    · obtain rfl : l = 0 := by omega
      exact ⟨-1, by simp [hd, hr1]; norm_num⟩
    · exact ⟨l, by rw [← hr1]; field_simp; push_cast; ring⟩

/-- Where the front strip is level in the twist interval it is on the right and on the left in
turn, starting on the right, or once on the left if there is no extra turn. -/
theorem cos_front_twistCrossing {l : ℕ} (hl : l < S.twistSteps) :
    cos (S.front (S.twistCrossing l)) = if S.degree = 0 then 1 else (-1) ^ (l + 1) := by
  have hm := S.twistCrossing_mem hl
  rw [S.front_of_le (by linarith [S.twistStart_pos, hm.1])
      (by linarith [hm.2, S.twistEnd_lt, S.close_lt]),
    ramp_of_mem S.twistStart_lt (Ioo_subset_Icc_self hm), twistCrossing, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (sub_pos.2 S.twistStart_lt).ne']
  rcases S.twistSteps_cast with ⟨hd, hr1⟩ | ⟨hd, hr1⟩
  · obtain rfl : l = 0 := by omega
    rw [if_pos hd, hd, hr1]
    norm_num
    rw [show π / 2 + -(π * (1 / 2)) = 0 by ring, cos_zero]
  · have hr : (2 * (S.degree : ℝ) - 1) ≠ 0 := by
      rw [← hr1]; exact_mod_cast S.twistSteps_pos.ne'
    rw [if_neg hd.ne', hr1, ← cos_nat_mul_pi]
    congr 1
    field_simp
    push_cast
    ring

/-- The front strip is level once on each later edge, half-way along its interval. -/
theorem sin_front_eq_zero_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    sin (S.front x) = 0 ↔ (∃ l < S.twistSteps, x = S.twistCrossing l) ∨
      ∃ j ≤ 2 * S.halfEdges, x = (S.edgeStart j + S.edgeEnd j) / 2 := by
  rcases le_or_gt x (S.edgeStart 0) with h | h
  · rw [S.sin_front_eq_zero_iff_of_le hx.1 h, or_iff_left]
    rintro ⟨j, hj, rfl⟩
    rcases j.eq_zero_or_pos with rfl | hj0
    · linarith [S.edgeStart_lt 0 hj]
    · linarith [S.edgeEnd_le_edgeStart hj0 hj, S.edgeStart_lt 0 (Nat.zero_le _),
        S.edgeStart_lt j hj]
  rw [or_iff_right (fun ⟨l, hl, e⟩ => by
    linarith [(S.twistCrossing_mem hl).2, S.twistEnd_lt, S.close_lt])]
  by_cases hin : ∃ j ≤ 2 * S.halfEdges, x ∈ Ioo (S.edgeStart j) (S.edgeEnd j)
  · obtain ⟨j, hj, hxj⟩ := hin
    rw [S.front_of_mem_edge hj (Ioo_subset_Icc_self hxj), sin_eq_zero_iff_half]
    have hw := sub_pos.2 (S.edgeStart_lt j hj)
    set s := (x - S.edgeStart j) / (S.edgeEnd j - S.edgeStart j) with hs
    have hs0 : 0 < s := div_pos (sub_pos.2 hxj.1) hw
    have hs1 : s < 1 := (div_lt_one hw).2 (by linarith [hxj.2])
    constructor
    · rintro ⟨k, hk⟩
      have h1 : k < 2 * (S.degree : ℤ) - 1 - j := by
        exact_mod_cast (show (k : ℝ) < 2 * S.degree - 1 - j by linarith)
      have h2 : 2 * (S.degree : ℤ) - 3 - j < k := by
        exact_mod_cast (show 2 * (S.degree : ℝ) - 3 - j < k by linarith)
      obtain rfl : k = 2 * (S.degree : ℤ) - 2 - j := by omega
      have : s = 1 / 2 := by push_cast at hk; linarith
      rw [hs, div_eq_iff hw.ne'] at this
      exact ⟨j, hj, by linarith⟩
    · rintro ⟨i, hi, rfl⟩
      obtain rfl : i = j := by
        rcases lt_trichotomy i j with e | e | e
        · linarith [S.edgeEnd_le_edgeStart e hj, S.edgeStart_lt i hi, hxj.1]
        · exact e
        · linarith [S.edgeEnd_le_edgeStart e hi, S.edgeStart_lt i hi, hxj.2]
      refine ⟨2 * (S.degree : ℤ) - 2 - i, ?_⟩
      rw [show s = 1 / 2 by rw [hs, div_eq_iff hw.ne']; ring]
      push_cast
      ring
  · push Not at hin
    obtain ⟨k, hk⟩ := S.exists_sum_edge_eq hin
    rw [S.front_of_mem hx, frontBase, hk, ramp_of_ge S.twistStart_lt
      (by linarith [S.twistEnd_lt, S.close_lt]), show π / 2 + (2 * (S.degree : ℝ) - 1) * π * 1 -
        π * k = π / 2 + π * (2 * S.degree - 1 - k) by ring, sin_eq_zero_iff_half]
    refine iff_of_false (fun ⟨m, e⟩ => ?_) fun ⟨j, hj, e⟩ => hin j hj ⟨?_, ?_⟩
    · have : ((2 * (2 * (S.degree : ℤ) - 1 - k) : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have : 2 * (2 * (S.degree : ℤ) - 1 - k) = 2 * m + 1 := by exact_mod_cast this
      omega
    · linarith [S.edgeStart_lt j hj]
    · linarith [S.edgeStart_lt j hj]

/-- On the later edges in turn the front strip is on the right and on the left. -/
theorem cos_front_edge {j : ℕ} (hj : j ≤ 2 * S.halfEdges) :
    cos (S.front ((S.edgeStart j + S.edgeEnd j) / 2)) = (-1) ^ (j + 1) := by
  have hw := sub_pos.2 (S.edgeStart_lt j hj)
  rw [S.front_of_mem_edge hj ⟨by linarith, by linarith⟩,
    show ((S.edgeStart j + S.edgeEnd j) / 2 - S.edgeStart j) /
      (S.edgeEnd j - S.edgeStart j) = 1 / 2 by rw [div_eq_iff hw.ne']; ring,
    ← cos_nat_mul_pi, ← cos_add_int_mul_two_pi (_ * π) (S.degree - (j + 1))]
  congr 1
  push_cast
  ring


/-- From the last visit on, the twist is that of the last visit and the two ramps after it. -/
theorem back_of_ge {x : ℝ} (hx : S.z S.lastVisit ≤ x) (hx' : x ≤ 1) :
    S.back x = S.front x - 2 * π * S.lastVisit - π * ramp (S.z S.lastVisit) S.twistStart x -
      3 * π / 4 * ramp S.twistEnd S.close x := by
  rw [back, S.twist_of_mem ⟨(S.z_mem le_rfl).1.le.trans hx, hx'⟩,
    S.twistBase_of_ge le_rfl hx fun h => absurd h (lt_irrefl _), if_neg (lt_irrefl _)]
  ring

/-- Between two visits the back angle falls by one turn from upright. -/
theorem back_of_mem_visit {x : ℝ} {i : ℕ} (hi : i < S.lastVisit)
    (hx : x ∈ Icc (S.z i) (S.z (i + 1))) :
    S.back x = π / 2 - 2 * π * (i + (x - S.z i) / (S.z (i + 1) - S.z i)) := by
  have h1 := (S.z_mem hi.le).1
  have h2 := (S.z_mem (show i + 1 ≤ S.lastVisit from hi)).2
  have h3 := S.twistStart_lt
  have h4 := S.twistEnd_lt
  have h5 := S.close_lt_one
  rw [back, S.front_of_le (by linarith [hx.1]) (by linarith [hx.2, S.close_lt]),
    ramp_of_le h3 (by linarith [hx.2]), S.twist_of_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    S.twistBase_of_ge hi.le hx.1 (fun _ => hx.2), if_pos hi,
    ramp_of_le S.z_lt_twistStart (hx.2.trans (S.z_le hi le_rfl)),
    ramp_of_le h4 (by linarith [hx.2])]
  ring

/-- The back strip is level twice between two visits, once after the last, opposite to the front
strip in the twist interval, once in the closing interval and once on each later edge. -/
theorem sin_back_eq_zero_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    sin (S.back x) = 0 ↔
      (∃ i < S.lastVisit, x = S.z i + (S.z (i + 1) - S.z i) / 4 ∨
        x = S.z i + 3 * (S.z (i + 1) - S.z i) / 4) ∨
      x = (S.z S.lastVisit + S.twistStart) / 2 ∨ (∃ l < S.twistSteps, x = S.twistCrossing l) ∨
      x = S.twistEnd + 2 * (S.close - S.twistEnd) / 3 ∨
      ∃ j ≤ 2 * S.halfEdges,
        x = S.edgeStart j + 3 * (S.edgeEnd j - S.edgeStart j) / 4 := by
  have hp := pi_pos
  have o1 := S.z_lt_twistStart
  have o2 := S.twistStart_lt
  have o3 := S.twistEnd_lt
  have o4 := S.close_lt
  -- where the times of the five kinds lie
  have q1 : ∀ i < S.lastVisit, S.z i < S.z i + (S.z (i + 1) - S.z i) / 4 ∧
      S.z i + 3 * (S.z (i + 1) - S.z i) / 4 < S.z (i + 1) ∧
      S.z i + (S.z (i + 1) - S.z i) / 4 < S.z i + 3 * (S.z (i + 1) - S.z i) / 4 ∧
      S.z (i + 1) ≤ S.z S.lastVisit := fun i hi => by
    have := S.z_lt i hi
    exact ⟨by linarith, by linarith, by linarith, S.z_le hi le_rfl⟩
  have q2 : ∀ l < S.twistSteps, S.twistStart < S.twistCrossing l ∧
      S.twistCrossing l < S.twistEnd := fun l hl => S.twistCrossing_mem hl
  have q3 : ∀ j ≤ 2 * S.halfEdges, S.close < S.edgeStart j ∧
      S.edgeStart j < S.edgeStart j + 3 * (S.edgeEnd j - S.edgeStart j) / 4 ∧
      S.edgeStart j + 3 * (S.edgeEnd j - S.edgeStart j) / 4 < S.edgeEnd j := fun j hj => by
    have := S.edgeStart_lt j hj
    exact ⟨(S.edge_mem hj).1, by linarith, by linarith⟩
  rcases lt_or_ge x (S.z 0) with h0 | h0
  · refine iff_of_false (ne_of_gt ?_) ?_
    · have h1 := (S.z_mem (Nat.zero_le S.lastVisit)).2
      rw [back, S.front_of_le hx.1 (by linarith), ramp_of_le o2 (by linarith),
        S.twist_of_mem hx, S.twistBase_of_le ⟨hx.1, h0.le⟩]
      have hs : x / S.z 0 ∈ Ico (0 : ℝ) 1 :=
        ⟨div_nonneg hx.1 S.z_pos.le, (div_lt_one S.z_pos).2 h0⟩
      exact sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2])
    · have h1 := S.z_le (Nat.zero_le S.lastVisit) le_rfl
      rintro (⟨i, hi, rfl | rfl⟩ | rfl | ⟨l, hl, rfl⟩ | rfl | ⟨j, hj, rfl⟩)
      · linarith [S.z_le i.zero_le hi.le, q1 i hi]
      · linarith [S.z_le i.zero_le hi.le, q1 i hi]
      · linarith
      · linarith [q2 l hl]
      · linarith
      · linarith [q3 j hj]
  rcases lt_or_ge x (S.z S.lastVisit) with hn | hn
  · classical
    obtain ⟨i, hi, hlo, hhi⟩ : ∃ i < S.lastVisit, S.z i ≤ x ∧ x ≤ S.z (i + 1) := by
      let i := Nat.findGreatest (fun i => S.z i ≤ x) S.lastVisit
      have hs : S.z i ≤ x := Nat.findGreatest_spec (P := fun i => S.z i ≤ x) (Nat.zero_le _) h0
      have hi : i < S.lastVisit :=
        (Nat.findGreatest_le _).lt_of_ne fun e => by simp only [i, e] at hs; linarith
      refine ⟨i, hi, hs, le_of_lt (not_le.1 ?_)⟩
      exact Nat.findGreatest_is_greatest (P := fun i => S.z i ≤ x) (Nat.lt_succ_self i) hi
    rw [S.back_of_mem_visit hi ⟨hlo, hhi⟩]
    have hw := sub_pos.2 (S.z_lt i hi)
    set s := (x - S.z i) / (S.z (i + 1) - S.z i) with hs
    have hx2 : x = S.z i + (S.z (i + 1) - S.z i) * s := by
      rw [hs, mul_div_cancel₀ _ hw.ne']; ring
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 hlo) hw.le
    have hs1 : s ≤ 1 := (div_le_one hw).2 (by linarith)
    rw [show π / 2 - 2 * π * (i + s) = π / 2 + π * (-(2 * (i + s))) by ring, sin_eq_zero_iff_half]
    constructor
    · rintro ⟨k, hk⟩
      have h1 : k < -2 * (i : ℤ) := by
        exact_mod_cast (show (k : ℝ) < -2 * i by linarith)
      have h2 : -2 * (i : ℤ) - 3 < k := by
        exact_mod_cast (show -2 * (i : ℝ) - 3 < k by linarith)
      refine .inl ⟨i, hi, ?_⟩
      rcases (show k = -2 * (i : ℤ) - 1 ∨ k = -2 * (i : ℤ) - 2 by omega) with rfl | rfl <;>
        push_cast at hk
      · refine .inl (hx2.trans ?_)
        rw [show s = 1 / 4 by linarith]
        ring
      · refine .inr (hx2.trans ?_)
        rw [show s = 3 / 4 by linarith]
        ring
    · rintro (⟨m, hm, e⟩ | e | ⟨l, hl, e⟩ | e | ⟨j, hj, e⟩)
      · obtain rfl : m = i := by
          rcases lt_trichotomy m i with c | c | c
          · rcases e with e | e <;> linarith [q1 m hm, S.z_le (show m + 1 ≤ i from c) hi.le]
          · exact c
          · rcases e with e | e <;> linarith [q1 m hm, S.z_le (show i + 1 ≤ m from c) hm.le]
        rcases e with e | e
        · refine ⟨-2 * (m : ℤ) - 1, ?_⟩
          rw [show s = 1 / 4 by rw [hs, div_eq_iff hw.ne']; linarith]
          push_cast
          ring
        · refine ⟨-2 * (m : ℤ) - 2, ?_⟩
          rw [show s = 3 / 4 by rw [hs, div_eq_iff hw.ne']; linarith]
          push_cast
          ring
      · linarith
      · linarith [q2 l hl]
      · linarith
      · linarith [q3 j hj]
  rw [or_iff_right (fun ⟨i, hi, e⟩ => by rcases e with e | e <;> linarith [q1 i hi]),
    S.back_of_ge hn hx.2]
  rcases le_or_gt x (S.edgeStart 0) with he | he
  · rw [S.front_of_le hx.1 he]
    rcases le_or_gt x S.twistStart with hb | hb
    · rw [ramp_of_le o2 hb, ramp_of_mem o1 ⟨hn, hb⟩, ramp_of_le o3 (hb.trans o2.le)]
      set s := (x - S.z S.lastVisit) / (S.twistStart - S.z S.lastVisit) with hs
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      rw [show π / 2 + (2 * (S.degree : ℝ) - 1) * π * 0 - 2 * π * S.lastVisit - π * s -
        3 * π / 4 * 0 = π / 2 + π * (-(2 * S.lastVisit + s)) by ring, sin_eq_zero_iff_half]
      constructor
      · rintro ⟨k, hk⟩
        have h1 : k < -2 * (S.lastVisit : ℤ) := by
          exact_mod_cast (show (k : ℝ) < -2 * S.lastVisit by linarith)
        have h2 : -2 * (S.lastVisit : ℤ) - 2 < k := by
          exact_mod_cast (show -2 * (S.lastVisit : ℝ) - 2 < k by linarith)
        obtain rfl : k = -2 * (S.lastVisit : ℤ) - 1 := by omega
        push_cast at hk
        have : s = 1 / 2 := by linarith
        rw [hs, div_eq_iff (by linarith)] at this
        exact .inl (by linarith)
      · rintro (e | ⟨l, hl, e⟩ | e | ⟨j, hj, e⟩)
        · refine ⟨-2 * (S.lastVisit : ℤ) - 1, ?_⟩
          rw [show s = 1 / 2 by rw [hs, div_eq_iff (by linarith)]; linarith]
          push_cast
          ring
        · linarith [q2 l hl]
        · linarith
        · linarith [q3 j hj]
    rcases le_or_gt x S.twistEnd with hc | hc
    · rw [ramp_of_ge o1 hb.le, ramp_of_le o3 hc, show π / 2 + (2 * (S.degree : ℝ) - 1) * π *
        ramp S.twistStart S.twistEnd x - 2 * π * S.lastVisit - π * 1 - 3 * π / 4 * 0 =
          π / 2 + (2 * (S.degree : ℝ) - 1) * π * ramp S.twistStart S.twistEnd x +
            ((-(2 * S.lastVisit + 1) : ℤ) : ℝ) * π by push_cast; ring, sin_add_int_mul_pi,
        ← S.front_of_le hx.1 he, mul_eq_zero, or_iff_right (zpow_ne_zero _ (by norm_num)),
        S.sin_front_eq_zero_iff_of_le hx.1 he]
      refine ⟨fun h => .inr (.inl h), ?_⟩
      rintro (e | h | e | ⟨j, hj, e⟩)
      · linarith
      · exact h
      · linarith
      · linarith [q3 j hj]
    · rw [ramp_of_ge o1 (by linarith), ramp_of_ge o2 hc.le]
      rcases le_or_gt x S.close with hk | hk
      · rw [ramp_of_mem o3 ⟨hc.le, hk⟩]
        set s := (x - S.twistEnd) / (S.close - S.twistEnd) with hs
        have hs0 : 0 < s := div_pos (by linarith) (by linarith)
        have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        rw [show π / 2 + (2 * (S.degree : ℝ) - 1) * π * 1 - 2 * π * S.lastVisit - π * 1 -
          3 * π / 4 * s = π / 2 + π * (2 * (S.degree - S.lastVisit - 1) - 3 / 4 * s) by ring,
          sin_eq_zero_iff_half]
        constructor
        · rintro ⟨k, hk'⟩
          have h1 : k < 2 * ((S.degree : ℤ) - S.lastVisit - 1) := by
            exact_mod_cast (show (k : ℝ) < 2 * (S.degree - S.lastVisit - 1) by linarith)
          have h2 : 2 * ((S.degree : ℤ) - S.lastVisit - 1) - 2 < k := by
            exact_mod_cast (show 2 * ((S.degree : ℝ) - S.lastVisit - 1) - 2 < k by linarith)
          obtain rfl : k = 2 * ((S.degree : ℤ) - S.lastVisit - 1) - 1 := by omega
          push_cast at hk'
          have : s = 2 / 3 := by linarith
          rw [hs, div_eq_iff (by linarith)] at this
          exact .inr (.inr (.inl (by linarith)))
        · rintro (e | ⟨l, hl, e⟩ | e | ⟨j, hj, e⟩)
          · linarith
          · linarith [q2 l hl]
          · refine ⟨2 * ((S.degree : ℤ) - S.lastVisit - 1) - 1, ?_⟩
            rw [show s = 2 / 3 by rw [hs, div_eq_iff (by linarith)]; linarith]
            push_cast
            ring
          · linarith [q3 j hj]
      · rw [ramp_of_ge o3 hk.le, show π / 2 + (2 * (S.degree : ℝ) - 1) * π * 1 -
          2 * π * S.lastVisit - π * 1 - 3 * π / 4 * 1 =
            π / 2 + π * (2 * (S.degree - S.lastVisit - 1) - 3 / 4) by ring, sin_eq_zero_iff_half]
        refine iff_of_false (fun ⟨k, hk'⟩ => ?_) ?_
        · have : ((4 * k + 2 : ℤ) : ℝ) =
              ((8 * ((S.degree : ℤ) - S.lastVisit - 1) - 3 : ℤ) : ℝ) := by push_cast; linarith
          have : 4 * k + 2 = 8 * ((S.degree : ℤ) - S.lastVisit - 1) - 3 := by exact_mod_cast this
          omega
        · rintro (e | ⟨l, hl, e⟩ | e | ⟨j, hj, e⟩)
          · linarith
          · linarith [q2 l hl]
          · linarith
          · rcases j.eq_zero_or_pos with rfl | hj0
            · linarith [q3 0 hj]
            · linarith [q3 j hj, S.edgeEnd_le_edgeStart hj0 hj,
                S.edgeStart_lt 0 (Nat.zero_le _)]
  rw [or_iff_right (show x ≠ _ by linarith),
    or_iff_right (fun ⟨l, hl, e⟩ => by linarith [q2 l hl]),
    or_iff_right (show x ≠ _ by linarith), ramp_of_ge o1 (by linarith),
    ramp_of_ge o3 (by linarith)]
  by_cases hin : ∃ j ≤ 2 * S.halfEdges, x ∈ Ioo (S.edgeStart j) (S.edgeEnd j)
  · obtain ⟨j, hj, hxj⟩ := hin
    rw [S.front_of_mem_edge hj (Ioo_subset_Icc_self hxj)]
    have hw := sub_pos.2 (S.edgeStart_lt j hj)
    set s := (x - S.edgeStart j) / (S.edgeEnd j - S.edgeStart j) with hs
    have hs0 : 0 < s := div_pos (sub_pos.2 hxj.1) hw
    have hs1 : s < 1 := (div_lt_one hw).2 (by linarith [hxj.2])
    rw [show π / 2 + π * (2 * S.degree - 1 - j - s) - 2 * π * S.lastVisit - π * 1 -
      3 * π / 4 * 1 = π / 2 + π * (2 * (S.degree - S.lastVisit - 1) - j - 3 / 4 - s) by ring,
      sin_eq_zero_iff_half]
    constructor
    · rintro ⟨k, hk⟩
      have h1 : k < 2 * ((S.degree : ℤ) - S.lastVisit - 1) - j - 1 := by
        exact_mod_cast (show (k : ℝ) < 2 * (S.degree - S.lastVisit - 1) - j - 1 by linarith)
      have h2 : 2 * ((S.degree : ℤ) - S.lastVisit - 1) - j - 3 < k := by
        exact_mod_cast (show 2 * ((S.degree : ℝ) - S.lastVisit - 1) - j - 3 < k by linarith)
      obtain rfl : k = 2 * ((S.degree : ℤ) - S.lastVisit - 1) - j - 2 := by omega
      push_cast at hk
      have : s = 3 / 4 := by linarith
      rw [hs, div_eq_iff hw.ne'] at this
      exact ⟨j, hj, by linarith⟩
    · rintro ⟨i, hi, e⟩
      obtain rfl : i = j := by
        rcases lt_trichotomy i j with c | c | c
        · linarith [q3 i hi, S.edgeEnd_le_edgeStart c hj, hxj.1]
        · exact c
        · linarith [q3 i hi, S.edgeEnd_le_edgeStart c hi, hxj.2]
      refine ⟨2 * ((S.degree : ℤ) - S.lastVisit - 1) - i - 2, ?_⟩
      rw [show s = 3 / 4 by rw [hs, div_eq_iff hw.ne']; linarith]
      push_cast
      ring
  · push Not at hin
    obtain ⟨k, hk⟩ := S.exists_sum_edge_eq hin
    rw [S.front_of_mem hx, frontBase, hk, ramp_of_ge o2 (by linarith),
      show π / 2 + (2 * (S.degree : ℝ) - 1) * π * 1 - π * k - 2 * π * S.lastVisit - π * 1 -
        3 * π / 4 * 1 = π / 2 + π * (2 * (S.degree - S.lastVisit - 1) - k - 3 / 4) by ring,
      sin_eq_zero_iff_half]
    refine iff_of_false (fun ⟨m, e⟩ => ?_) fun ⟨j, hj, e⟩ => hin j hj ⟨?_, ?_⟩
    · have : ((4 * m + 2 : ℤ) : ℝ) =
          ((8 * ((S.degree : ℤ) - S.lastVisit - 1) - 4 * k - 3 : ℤ) : ℝ) := by
        push_cast; linarith
      have : 4 * m + 2 = 8 * ((S.degree : ℤ) - S.lastVisit - 1) - 4 * (k : ℤ) - 3 := by
        exact_mod_cast this
      omega
    · linarith [q3 j hj]
    · linarith [q3 j hj]

/-- Between two visits the back strip is first on the left and then on the right. -/
theorem cos_back_visit {i : ℕ} (hi : i < S.lastVisit) :
    cos (S.back (S.z i + (S.z (i + 1) - S.z i) / 4)) = 1 ∧
      cos (S.back (S.z i + 3 * (S.z (i + 1) - S.z i) / 4)) = -1 := by
  have hw := sub_pos.2 (S.z_lt i hi)
  constructor
  · rw [S.back_of_mem_visit hi ⟨by linarith, by linarith⟩, add_sub_cancel_left,
      show (S.z (i + 1) - S.z i) / 4 / (S.z (i + 1) - S.z i) = 1 / 4 by field_simp,
      show π / 2 - 2 * π * (i + 1 / 4) = 0 - (i : ℝ) * (2 * π) by ring, cos_sub_nat_mul_two_pi,
      cos_zero]
  · rw [S.back_of_mem_visit hi ⟨by linarith, by linarith⟩, add_sub_cancel_left,
      show 3 * (S.z (i + 1) - S.z i) / 4 / (S.z (i + 1) - S.z i) = 3 / 4 by field_simp,
      show π / 2 - 2 * π * (i + 3 / 4) = -π - (i : ℝ) * (2 * π) by ring, cos_sub_nat_mul_two_pi,
      cos_neg, cos_pi]

/-- After the last visit and in the closing interval the back strip is on the left. -/
theorem cos_back_last_close :
    cos (S.back ((S.z S.lastVisit + S.twistStart) / 2)) = 1 ∧
      cos (S.back (S.twistEnd + 2 * (S.close - S.twistEnd) / 3)) = 1 := by
  have o1 := S.z_lt_twistStart
  have o2 := S.twistStart_lt
  have o3 := S.twistEnd_lt
  have o4 := S.close_lt
  have h1 := S.close_lt_one
  have h0 := (S.z_mem le_rfl).1
  constructor
  · rw [S.back_of_ge (by linarith) (by linarith), S.front_of_le (by linarith) (by linarith),
      ramp_of_le o2 (by linarith), ramp_of_mem o1 ⟨by linarith, by linarith⟩,
      ramp_of_le o3 (by linarith),
      show ((S.z S.lastVisit + S.twistStart) / 2 - S.z S.lastVisit) /
        (S.twistStart - S.z S.lastVisit) = 1 / 2 by rw [div_eq_iff (by linarith)]; ring,
      show π / 2 + (2 * (S.degree : ℝ) - 1) * π * 0 - 2 * π * S.lastVisit - π * (1 / 2) -
        3 * π / 4 * 0 = 0 - (S.lastVisit : ℝ) * (2 * π) by ring, cos_sub_nat_mul_two_pi, cos_zero]
  · rw [S.back_of_ge (by linarith) (by linarith), S.front_of_le (by linarith) (by linarith),
      ramp_of_ge o2 (by linarith), ramp_of_ge o1 (by linarith),
      ramp_of_mem o3 ⟨by linarith, by linarith⟩,
      show (S.twistEnd + 2 * (S.close - S.twistEnd) / 3 - S.twistEnd) / (S.close - S.twistEnd) =
        2 / 3 by rw [div_eq_iff (by linarith)]; ring,
      show π / 2 + (2 * (S.degree : ℝ) - 1) * π * 1 - 2 * π * S.lastVisit - π * 1 -
        3 * π / 4 * (2 / 3) =
          0 + (((S.degree : ℤ) - S.lastVisit - 1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      cos_add_int_mul_two_pi, cos_zero]

/-- In the twist interval the back strip is opposite to the front strip. -/
theorem cos_back_twistCrossing {l : ℕ} (hl : l < S.twistSteps) :
    cos (S.back (S.twistCrossing l)) = -cos (S.front (S.twistCrossing l)) := by
  obtain ⟨h1, h2⟩ := S.twistCrossing_mem hl
  have h3 := S.z_lt_twistStart
  rw [S.back_of_ge (by linarith) (by linarith [S.twistEnd_lt, S.close_lt_one]),
    ramp_of_ge h3 h1.le, ramp_of_le S.twistEnd_lt h2.le,
    show S.front (S.twistCrossing l) - 2 * π * S.lastVisit - π * 1 - 3 * π / 4 * 0 =
      S.front (S.twistCrossing l) - π - (S.lastVisit : ℝ) * (2 * π) by ring,
    cos_sub_nat_mul_two_pi, cos_sub_pi]

/-- On a later edge the back strip is on the same side as the front strip. -/
theorem cos_back_edge {j : ℕ} (hj : j ≤ 2 * S.halfEdges) :
    cos (S.back (S.edgeStart j + 3 * (S.edgeEnd j - S.edgeStart j) / 4)) = (-1) ^ (j + 1) := by
  have hw := sub_pos.2 (S.edgeStart_lt j hj)
  have h1 := (S.edge_mem hj).1
  have h2 := (S.edge_mem hj).2
  have h3 := S.z_lt_twistStart
  have h4 := S.twistStart_lt
  have h5 := S.twistEnd_lt
  rw [S.back_of_ge (by linarith) (by linarith),
    S.front_of_mem_edge hj ⟨by linarith, by linarith⟩, add_sub_cancel_left,
    ramp_of_ge h3 (by linarith), ramp_of_ge h5 (by linarith),
    show 3 * (S.edgeEnd j - S.edgeStart j) / 4 / (S.edgeEnd j - S.edgeStart j) = 3 / 4 by
      field_simp, ← cos_nat_mul_pi,
    ← cos_add_int_mul_two_pi (_ * π) ((S.degree : ℤ) - S.lastVisit - (j + 1) - 1)]
  congr 1
  push_cast
  ring

end GermSchedule

end Canon.Flyping
