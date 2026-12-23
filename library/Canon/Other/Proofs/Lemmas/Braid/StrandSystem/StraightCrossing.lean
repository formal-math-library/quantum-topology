import Canon.Other.Proofs.Lemmas.Analysis.WindowCutoff
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Labels
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A closed braid with one straight crossing

Near the middle of the layer of a positive letter the strands of the closed word are replaced by
two that keep their heights `1` and `-1` and whose radii are those of straight lines in the plane,
with the velocities towards the axis that the strands of the word have there. The changed system
still sweeps out a link that projects to the closure diagram of the word, with the same labels.

## Main definitions

* `Canon.BraidWord.straightSystem`: the changed strand system.

## Main results

* `Canon.BraidWord.exists_labelsPositions_straightSystem`
* `Canon.BraidWord.straightSystem_front`, `Canon.BraidWord.straightSystem_back`: the two strands.
-/

noncomputable section

open Set Function Filter
open Real (smoothTransition)
open scoped Topology ContDiff Real

namespace Canon.BraidWord

open BraidGroup StrandSystem

variable {n : ℕ} (w : BraidWord n) (c₀ : Fin w.length)

/-- The middle time of a layer. -/
def middleTime : ℝ := (c₀ : ℕ) + 1 / 2

/-- The turn of the plane, in radians, from the middle of a layer to a time. -/
def middleTurn (u : ℝ) : ℝ := 2 * π * ((u - middleTime w c₀) / ((w.length : ℝ) + 1))

/-- The slope of the crossing lines against the radius. -/
def lineSlope : ℝ := ((w.length : ℝ) + 1) / π

/-- A cut-off that is one near the middle of a layer and vanishes outside its middle quarter. -/
def middleBump (u : ℝ) : ℝ := windowProfile ((u - middleTime w c₀) / (1 / 8))

/-- The minus logarithm of the distance from the axis along a line of slope `m` through the
crossing point, cut off away from the middle of the layer. -/
def straightRadius (m u : ℝ) : ℝ :=
  ((w.get c₀).1 : ℕ) + 3 / 2 +
    Real.log (middleBump w c₀ u * (Real.cos (middleTurn w c₀ u) - m * Real.sin (middleTurn w c₀ u))
      + (1 - middleBump w c₀ u))

/-- Outside the middle quarter the cut-off vanishes. -/
lemma middleBump_eq_zero {u : ℝ} (h : 1 / 8 ≤ |u - middleTime w c₀|) : middleBump w c₀ u = 0 :=
  windowProfile_eq_zero (by norm_num) h

/-- Close to the middle the cut-off is one. -/
lemma middleBump_eq_one {u : ℝ} (h : |u - middleTime w c₀| ≤ 1 / 16) : middleBump w c₀ u = 1 := by
  refine windowProfile.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), div_le_iff₀ (by norm_num)]
  show |u - middleTime w c₀| ≤ 1 / 2 * (1 / 8)
  linarith

/-- Inside the middle quarter the cut-off is positive. -/
lemma middleBump_pos {u : ℝ} (h : |u - middleTime w c₀| < 1 / 8) : 0 < middleBump w c₀ u := by
  refine windowProfile.pos_of_mem_ball ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
    div_lt_iff₀ (by norm_num)]
  show |u - middleTime w c₀| < 1 * (1 / 8)
  linarith

/-- The cut-off has its values between zero and one. -/
lemma middleBump_mem (u : ℝ) : middleBump w c₀ u ∈ Icc (0 : ℝ) 1 :=
  ⟨windowProfile.nonneg, windowProfile.le_one⟩

/-- The cut-off is smooth. -/
lemma contDiff_middleBump : ContDiff ℝ ∞ (middleBump w c₀) :=
  windowProfile.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The slope of the crossing lines is positive. -/
lemma lineSlope_pos : 0 < lineSlope w := div_pos (by positivity) Real.pi_pos

/-- The turn of the plane within the window is small. -/
lemma abs_middleTurn_le {u : ℝ} (h : |u - middleTime w c₀| ≤ 1 / 8) :
    |middleTurn w c₀ u| ≤ 2 / 5 ∧ lineSlope w * |middleTurn w c₀ u| ≤ 1 / 4 := by
  have hL : (2 : ℝ) ≤ (w.length : ℝ) + 1 := by
    have : (1 : ℝ) ≤ w.length := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (by
      intro h0; exact absurd c₀.isLt (by omega)))
    linarith
  have hπ := Real.pi_lt_d2
  have hπ' := Real.pi_pos
  have e : |middleTurn w c₀ u| = 2 * π * |u - middleTime w c₀| / ((w.length : ℝ) + 1) := by
    rw [middleTurn, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      abs_of_pos (by linarith : (0 : ℝ) < (w.length : ℝ) + 1)]
    ring
  rw [e, lineSlope]
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (u - middleTime w c₀)]
  · rw [show ((w.length : ℝ) + 1) / π * (2 * π * |u - middleTime w c₀| / ((w.length : ℝ) + 1)) =
      2 * |u - middleTime w c₀| by field_simp]
    linarith

/-- The argument of the logarithm in the straight radius. -/
lemma straightArg_mem {m : ℝ} (hm : |m| ≤ lineSlope w) (u : ℝ) :
    middleBump w c₀ u * (Real.cos (middleTurn w c₀ u) - m * Real.sin (middleTurn w c₀ u)) +
      (1 - middleBump w c₀ u) ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
  obtain ⟨h0, h1⟩ := middleBump_mem w c₀ u
  rcases le_or_gt (1 / 8) |u - middleTime w c₀| with h | h
  · rw [middleBump_eq_zero w c₀ h]
    norm_num
  obtain ⟨ht, hs⟩ := abs_middleTurn_le w c₀ h.le
  have hcos : 1 - middleTurn w c₀ u ^ 2 / 2 ≤ Real.cos (middleTurn w c₀ u) :=
    Real.one_sub_sq_div_two_le_cos
  have hsin : |m * Real.sin (middleTurn w c₀ u)| ≤ 1 / 4 := by
    rw [abs_mul]
    exact (mul_le_mul hm Real.abs_sin_le_abs (abs_nonneg _) (lineSlope_pos w).le).trans hs
  have hsq : middleTurn w c₀ u ^ 2 ≤ 4 / 25 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (middleTurn w c₀ u)]
  obtain ⟨s1, s2⟩ := abs_le.1 hsin
  constructor <;> nlinarith [Real.cos_le_one (middleTurn w c₀ u)]

/-- The straight radius is smooth. -/
lemma contDiff_straightRadius {m : ℝ} (hm : |m| ≤ lineSlope w) :
    ContDiff ℝ ∞ (straightRadius w c₀ m) := by
  have ht : ContDiff ℝ ∞ (middleTurn w c₀) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const _)
  exact contDiff_const.add ((((contDiff_middleBump w c₀).mul
    ((Real.contDiff_cos.comp ht).sub (contDiff_const.mul (Real.contDiff_sin.comp ht)))).add
      (contDiff_const.sub (contDiff_middleBump w c₀))).log
    fun u => by
      have := (straightArg_mem w c₀ hm u).1
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) this))

/-- The straight radius stays within one of the crossing. -/
lemma straightRadius_mem {m : ℝ} (hm : |m| ≤ lineSlope w) (u : ℝ) :
    straightRadius w c₀ m u ∈
      Icc (((w.get c₀).1 : ℕ) + 1 / 2 : ℝ) (((w.get c₀).1 : ℕ) + 2) := by
  obtain ⟨h1, h2⟩ := straightArg_mem w c₀ hm u
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h1
  simp only [straightRadius]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hpos
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
    norm_num at this
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    linarith

/-- The position of a strand when one crossing is straight. -/
def straightPoint (p : Fin n) (u : ℝ) : ℝ × ℝ :=
  (track w).point p u +
    if p = frontStrand w c₀ then
      middleBump w c₀ u • ((straightRadius w c₀ (lineSlope w) u, (1 : ℝ)) - (track w).point p u)
    else if p = backStrand w c₀ then
      middleBump w c₀ u • ((straightRadius w c₀ (-lineSlope w) u, (-1 : ℝ)) - (track w).point p u)
    else 0

/-- The other strands are not changed. -/
lemma straightPoint_of_ne {p : Fin n} (h₁ : p ≠ frontStrand w c₀) (h₂ : p ≠ backStrand w c₀)
    (u : ℝ) : straightPoint w c₀ p u = (track w).point p u := by
  simp [straightPoint, h₁, h₂]

/-- Outside the middle quarter of the layer nothing is changed. -/
lemma straightPoint_of_far (p : Fin n) {u : ℝ} (h : 1 / 8 ≤ |u - middleTime w c₀|) :
    straightPoint w c₀ p u = (track w).point p u := by
  simp [straightPoint, middleBump_eq_zero w c₀ h]

/-- The two strands of a letter differ. -/
lemma frontStrand_ne_backStrand : frontStrand w c₀ ≠ backStrand w c₀ := by
  simp only [frontStrand, backStrand, (posAbove w c₀).symm.injective.ne_iff]
  cases (w.get c₀).2 <;> simp [left_ne_right, (left_ne_right _).symm]

/-- The changed front strand as a mixture. -/
lemma straightPoint_front (u : ℝ) : straightPoint w c₀ (frontStrand w c₀) u =
    ((1 - middleBump w c₀ u) * strandX w (frontStrand w c₀) u +
        middleBump w c₀ u * straightRadius w c₀ (lineSlope w) u,
      (1 - middleBump w c₀ u) * -strandY w (frontStrand w c₀) u + middleBump w c₀ u) := by
  simp only [straightPoint, if_true, track]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

/-- The changed back strand as a mixture. -/
lemma straightPoint_back (u : ℝ) : straightPoint w c₀ (backStrand w c₀) u =
    ((1 - middleBump w c₀ u) * strandX w (backStrand w c₀) u +
        middleBump w c₀ u * straightRadius w c₀ (-lineSlope w) u,
      (1 - middleBump w c₀ u) * -strandY w (backStrand w c₀) u - middleBump w c₀ u) := by
  simp only [straightPoint, if_neg (frontStrand_ne_backStrand w c₀).symm, if_true, track]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

variable {w c₀}

/-- The sides of the strands in the layer of a positive letter. -/
lemma strandX_layer (hpos : (w.get c₀).2 = true) {v : ℝ} (h₀ : 0 ≤ v) (h₁ : v ≤ 1) :
    strandX w (frontStrand w c₀) ((c₀ : ℕ) + v) = ((w.get c₀).1 : ℕ) + 2 - smoothTransition v ∧
    strandX w (backStrand w c₀) ((c₀ : ℕ) + v) = ((w.get c₀).1 : ℕ) + 1 + smoothTransition v ∧
    ∀ p, p ≠ frontStrand w c₀ → p ≠ backStrand w c₀ → ∃ q : ℕ,
      q ≠ ((w.get c₀).1 : ℕ) ∧ q ≠ ((w.get c₀).1 : ℕ) + 1 ∧
        strandX w p ((c₀ : ℕ) + v) = (q : ℝ) + 1 := by
  have e : ∀ p, strandX w p ((c₀ : ℕ) + v) = _ := fun p =>
    ((strand_in_layer w c₀ p h₀ h₁).1).trans (strandX_singleton _ _ _)
  refine ⟨?_, ?_, fun p hf hb => ⟨posAbove w c₀ p, ?_, ?_, ?_⟩⟩
  · rw [e, frontStrand, hpos]
    simp [left, right, Equiv.swap_apply_right]
    ring
  · rw [e, backStrand, hpos]
    simp [left, right, Equiv.swap_apply_left]
  all_goals
    simp only [frontStrand, backStrand, hpos, if_true, ne_eq, Equiv.eq_symm_apply] at hf hb
  · exact fun h => hb (Fin.ext (by simpa [left] using h))
  · exact fun h => hf (Fin.ext (by simpa [right] using h))
  · rw [e, Equiv.swap_apply_of_ne_of_ne hb hf]
    simp

variable (w c₀) in
/-- A time within the window lies in the layer. -/
lemma exists_layer {u : ℝ} (h : |u - middleTime w c₀| ≤ 1 / 8) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ u = (c₀ : ℕ) + v := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp only [middleTime] at h1 h2
  exact ⟨u - (c₀ : ℕ), by linarith, by linarith, by ring⟩

/-- Strands of the changed track are equally far to the side only in the middle of a layer, where
they cross. -/
lemma straightPoint_fst_eq_imp (hpos : (w.get c₀).2 = true) {a b : Fin n} {u : ℝ} (hne : a ≠ b)
    (h : (straightPoint w c₀ a u).1 = (straightPoint w c₀ b u).1) :
    ∃ j : Fin w.length, u = j + 1 / 2 ∧ ((a = frontStrand w j ∧ b = backStrand w j) ∨
      (a = backStrand w j ∧ b = frontStrand w j)) := by
  rcases le_or_gt (1 / 8) |u - middleTime w c₀| with hu | hu
  · rw [straightPoint_of_far w c₀ a hu, straightPoint_of_far w c₀ b hu] at h
    exact strandX_eq_imp w hne h
  obtain ⟨v, hv₀, hv₁, huv⟩ := exists_layer w c₀ hu.le
  obtain ⟨hF, hB, hO⟩ := strandX_layer hpos hv₀ hv₁
  set i : ℝ := ((((w.get c₀).1 : ℕ)) : ℝ)
  have hS : smoothTransition v ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  obtain ⟨χ0, χ1⟩ := middleBump_mem w c₀ u
  have hc := lineSlope_pos w
  have hm : |lineSlope w| ≤ lineSlope w ∧ |-lineSlope w| ≤ lineSlope w := by
    simp [abs_of_pos hc]
  obtain ⟨f1, f2⟩ := straightRadius_mem w c₀ hm.1 u
  obtain ⟨g1, g2⟩ := straightRadius_mem w c₀ hm.2 u
  -- the two strands of the letter stay in their own range
  have hin : ∀ p, (p = frontStrand w c₀ ∨ p = backStrand w c₀) →
      (straightPoint w c₀ p u).1 ∈ Icc (i + 1 / 2) (i + 2) := by
    rintro p (rfl | rfl)
    · rw [straightPoint_front, huv, hF, ← huv]
      constructor <;> nlinarith [hS.1, hS.2]
    · rw [straightPoint_back, huv, hB, ← huv]
      constructor <;> nlinarith [hS.1, hS.2]
  have hout : ∀ p q, (p = frontStrand w c₀ ∨ p = backStrand w c₀) →
      ¬(q = frontStrand w c₀ ∨ q = backStrand w c₀) →
        (straightPoint w c₀ p u).1 ≠ (straightPoint w c₀ q u).1 := fun p q hp hq => by
    simp only [not_or] at hq
    obtain ⟨k, k1, k2, hk⟩ := hO q hq.1 hq.2
    obtain ⟨l1, l2⟩ := hin p hp
    have hqX : (straightPoint w c₀ q u).1 = (k : ℝ) + 1 := by
      rw [straightPoint_of_ne w c₀ hq.1 hq.2, huv]
      exact hk
    rw [hqX]
    rcases Nat.lt_or_gt_of_ne k1 with hlt | hlt
    · have : (k : ℝ) + 1 ≤ (((w.get c₀).1 : ℕ) : ℝ) := by exact_mod_cast hlt
      intro e; linarith
    · have : (((w.get c₀).1 : ℕ) : ℝ) + 2 ≤ (k : ℝ) := by
        exact_mod_cast (show ((w.get c₀).1 : ℕ) + 2 ≤ k by omega)
      intro e; linarith
  by_cases ha : a = frontStrand w c₀ ∨ a = backStrand w c₀
  swap
  · by_cases hb : b = frontStrand w c₀ ∨ b = backStrand w c₀
    · exact absurd h.symm (hout b a hb ha)
    simp only [not_or] at ha hb
    rw [straightPoint_of_ne w c₀ ha.1 ha.2, straightPoint_of_ne w c₀ hb.1 hb.2] at h
    exact strandX_eq_imp w hne h
  by_cases hb : b = frontStrand w c₀ ∨ b = backStrand w c₀
  swap
  · exact absurd h (hout a b ha hb)
  have hab : (a = frontStrand w c₀ ∧ b = backStrand w c₀) ∨
      (a = backStrand w c₀ ∧ b = frontStrand w c₀) := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd rfl hne, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, absurd rfl hne]
  refine ⟨c₀, ?_, hab⟩
  by_contra hmid
  -- off the middle the radii differ
  have heq : (straightPoint w c₀ (frontStrand w c₀) u).1 =
      (straightPoint w c₀ (backStrand w c₀) u).1 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, h.symm]
  rw [straightPoint_front, straightPoint_back] at heq
  simp only at heq
  rw [huv, hF, hB, ← huv] at heq
  have hχ := middleBump_pos w c₀ hu
  obtain ⟨a1, -⟩ := straightArg_mem w c₀ hm.1 u
  obtain ⟨b1, -⟩ := straightArg_mem w c₀ hm.2 u
  have hL : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
  have hθ := (abs_middleTurn_le w c₀ hu.le).1
  obtain ⟨t1, t2⟩ := abs_le.1 hθ
  have hπ := Real.pi_gt_three
  have hmid' : v - 1 / 2 = u - middleTime w c₀ := by rw [middleTime, huv]; ring
  rcases lt_or_gt_of_ne (show v ≠ 1 / 2 from fun e => hmid (by rw [huv, e])) with hlt | hlt
  · have hs : smoothTransition v ≤ 1 / 2 :=
      (Real.smoothTransition.monotone hlt.le).trans_eq smoothTransition_half
    have hneg : middleTurn w c₀ u < 0 := by
      rw [middleTurn, ← hmid']
      exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith) hL)
    have hsin : Real.sin (middleTurn w c₀ u) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith)
    have hlog : straightRadius w c₀ (-lineSlope w) u < straightRadius w c₀ (lineSlope w) u := by
      refine add_lt_add_right (Real.log_lt_log (lt_of_lt_of_le (by norm_num) b1) ?_) _
      nlinarith [mul_pos hc (neg_pos.2 hsin)]
    nlinarith
  · have hs : 1 / 2 ≤ smoothTransition v :=
      smoothTransition_half.ge.trans (Real.smoothTransition.monotone hlt.le)
    have hposθ : 0 < middleTurn w c₀ u := by
      rw [middleTurn, ← hmid']
      exact mul_pos (by positivity) (div_pos (by linarith) hL)
    have hsin : 0 < Real.sin (middleTurn w c₀ u) :=
      Real.sin_pos_of_pos_of_lt_pi hposθ (by linarith)
    have hlog : straightRadius w c₀ (lineSlope w) u < straightRadius w c₀ (-lineSlope w) u := by
      refine add_lt_add_right (Real.log_lt_log (lt_of_lt_of_le (by norm_num) a1) ?_) _
      nlinarith [mul_pos hc hsin]
    nlinarith

/-- The middle of the layer, as written in the lemmas on strands. -/
lemma middleTime_middle : |(((c₀ : ℕ) : ℝ) + 1 / 2) - middleTime w c₀| = 0 := by
  simp [middleTime]

/-- The middle of another layer is far from that of the letter. -/
lemma middle_far {j : Fin w.length} (hj : j ≠ c₀) {u : ℝ}
    (hu : |u - ((j : ℕ) + 1 / 2)| ≤ 1 / 2) : 1 / 8 ≤ |u - middleTime w c₀| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  rcases Nat.lt_or_gt_of_ne (fun e : (j : ℕ) = c₀ => hj (Fin.ext e)) with h | h
  · have : ((j : ℕ) : ℝ) + 1 ≤ (c₀ : ℕ) := by exact_mod_cast h
    rw [abs_sub_comm, middleTime]
    exact le_trans (by linarith) (le_abs_self _)
  · have : ((c₀ : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    rw [middleTime]
    exact le_trans (by linarith) (le_abs_self _)

/-- In the middle of each layer the sides of the strands are those of the word. -/
lemma straightPoint_fst_middle (hpos : (w.get c₀).2 = true) (j : Fin w.length) (p : Fin n) :
    (straightPoint w c₀ p ((j : ℕ) + 1 / 2)).1 = strandX w p ((j : ℕ) + 1 / 2) := by
  rcases eq_or_ne j c₀ with rfl | hj
  · obtain ⟨hF, hB, -⟩ := strandX_layer (v := 1 / 2) hpos (by norm_num) (by norm_num)
    rw [smoothTransition_half] at hF hB
    have hb : middleBump w j ((j : ℕ) + 1 / 2) = 1 :=
      middleBump_eq_one w j (by rw [middleTime_middle]; norm_num)
    have ht : middleTurn w j ((j : ℕ) + 1 / 2) = 0 := by simp [middleTurn, middleTime]
    have hr : ∀ m, straightRadius w j m ((j : ℕ) + 1 / 2) = (((w.get j).1 : ℕ) : ℝ) + 3 / 2 :=
      fun m => by rw [straightRadius, hb, ht]; simp
    by_cases hf : p = frontStrand w j
    · rw [hf, straightPoint_front, hb, hF, hr]
      ring
    by_cases hb' : p = backStrand w j
    · rw [hb', straightPoint_back, hb, hB, hr]
      ring
    rw [straightPoint_of_ne w j hf hb']
    rfl
  · rw [straightPoint_of_far w c₀ p (middle_far hj (by simp))]
    rfl

/-- The changed strands stay apart. -/
lemma straightPoint_injective (hpos : (w.get c₀).2 = true) (u : ℝ) :
    Injective fun p => straightPoint w c₀ p u := by
  intro a b h
  by_contra hne
  obtain ⟨j, rfl, hab⟩ := straightPoint_fst_eq_imp hpos hne (congrArg Prod.fst h)
  rcases eq_or_ne j c₀ with rfl | hj
  · have hb : middleBump w j ((j : ℕ) + 1 / 2) = 1 :=
      middleBump_eq_one w j (by rw [middleTime_middle]; norm_num)
    have h2 := congrArg Prod.snd h
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [straightPoint_front, straightPoint_back, hb] at h2 <;> norm_num at h2
  · have hfar := middle_far hj (u := ((j : ℕ) : ℝ) + 1 / 2) (by simp)
    simp only [straightPoint_of_far w c₀ _ hfar] at h
    exact hne ((track w).injective _ h)

variable (w c₀) in
/-- The changed strands move smoothly. -/
lemma contDiff_straightPoint (p : Fin n) : ContDiff ℝ ∞ (straightPoint w c₀ p) := by
  have hc := lineSlope_pos w
  unfold straightPoint
  refine ((track w).contDiff p).add ?_
  split_ifs
  · exact (contDiff_middleBump w c₀).smul
      (((contDiff_straightRadius w c₀ (by rw [abs_of_pos hc])).prodMk contDiff_const).sub
        ((track w).contDiff p))
  · exact (contDiff_middleBump w c₀).smul
      (((contDiff_straightRadius w c₀ (by rw [abs_neg, abs_of_pos hc])).prodMk contDiff_const).sub
        ((track w).contDiff p))
  · exact contDiff_const

variable (w c₀) in
/-- The track of the word with a straight crossing at a positive letter. -/
def straightTrack (hpos : (w.get c₀).2 = true) : Track n where
  perm := (track w).perm
  len := (track w).len
  point := straightPoint w c₀
  len_nonneg := (track w).len_nonneg
  contDiff := contDiff_straightPoint w c₀
  injective := straightPoint_injective hpos
  before p t ht := by
    rw [straightPoint_of_far w c₀ p ?_, (track w).before p t ht]
    rw [abs_sub_comm, middleTime]
    exact le_trans (by linarith [(Nat.cast_nonneg (c₀ : ℕ) : (0 : ℝ) ≤ _)]) (le_abs_self _)
  after p t ht := by
    rw [straightPoint_of_far w c₀ p ?_, (track w).after p t ht]
    have hlt : ((c₀ : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast c₀.isLt
    change (w.length : ℝ) ≤ t at ht
    rw [middleTime]
    exact le_trans (by linarith) (le_abs_self _)

variable (w c₀) in
/-- The strand system of the closed word with a straight crossing at a positive letter. -/
def straightSystem (hpos : (w.get c₀).2 = true) : StrandSystem n :=
  (straightTrack w c₀ hpos).close (w.length + 1) w.length_le_succ w.succ_length_pos

/-- In the first unit of time the changed system runs along the changed track. -/
lemma straightSystem_point (hpos : (w.get c₀).2 = true) (p : Fin n) {φ : ℝ}
    (hφ : φ ∈ Ico (0 : ℝ) 1) : (straightSystem w c₀ hpos).point p φ =
      straightPoint w c₀ p (φ * ((w.length : ℝ) + 1)) := by
  simp [straightSystem, straightTrack, Track.close, repeatPoint,
    Int.floor_eq_zero_iff.2 hφ, Int.fract_eq_self.2 hφ]

/-- The front strand runs straight in the middle of the layer. -/
lemma straightSystem_front (hpos : (w.get c₀).2 = true) {φ : ℝ}
    (h : |φ * ((w.length : ℝ) + 1) - middleTime w c₀| ≤ 1 / 16) :
    (straightSystem w c₀ hpos).point (frontStrand w c₀) φ =
      (((w.get c₀).1 : ℕ) + 3 / 2 +
        Real.log (Real.cos (middleTurn w c₀ (φ * ((w.length : ℝ) + 1))) -
          lineSlope w * Real.sin (middleTurn w c₀ (φ * ((w.length : ℝ) + 1)))), 1) := by
  have hφ : φ ∈ Ico (0 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have hlt : ((c₀ : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast c₀.isLt
    have h0 : (0 : ℝ) ≤ (c₀ : ℕ) := Nat.cast_nonneg _
    simp only [middleTime] at h1 h2
    have hL : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
    exact ⟨(mul_nonneg_iff_of_pos_right hL).1 (by linarith),
      (mul_lt_iff_lt_one_left hL).1 (by linarith)⟩
  rw [straightSystem_point hpos _ hφ, straightPoint_front, straightRadius,
    middleBump_eq_one w c₀ h]
  simp

/-- The back strand runs straight in the middle of the layer. -/
lemma straightSystem_back (hpos : (w.get c₀).2 = true) {φ : ℝ}
    (h : |φ * ((w.length : ℝ) + 1) - middleTime w c₀| ≤ 1 / 16) :
    (straightSystem w c₀ hpos).point (backStrand w c₀) φ =
      (((w.get c₀).1 : ℕ) + 3 / 2 +
        Real.log (Real.cos (middleTurn w c₀ (φ * ((w.length : ℝ) + 1))) +
          lineSlope w * Real.sin (middleTurn w c₀ (φ * ((w.length : ℝ) + 1)))), -1) := by
  have hφ : φ ∈ Ico (0 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have hlt : ((c₀ : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast c₀.isLt
    have h0 : (0 : ℝ) ≤ (c₀ : ℕ) := Nat.cast_nonneg _
    simp only [middleTime] at h1 h2
    have hL : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
    exact ⟨(mul_nonneg_iff_of_pos_right hL).1 (by linarith),
      (mul_lt_iff_lt_one_left hL).1 (by linarith)⟩
  rw [straightSystem_point hpos _ hφ, straightPoint_back, straightRadius,
    middleBump_eq_one w c₀ h]
  simp

/-- The time in `[0, 1)` of the middle of a layer. -/
def middleAngle (w : BraidWord n) (j : Fin w.length) : ℝ :=
  middleTime w j / ((w.length : ℝ) + 1)

/-- The middle angle in units of the track. -/
lemma middleAngle_mul (j : Fin w.length) :
    middleAngle w j * ((w.length : ℝ) + 1) = middleTime w j :=
  div_mul_cancel₀ _ (by positivity)

/-- The middle angles lie in the first unit of time. -/
lemma middleAngle_mem (j : Fin w.length) : middleAngle w j ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨div_pos (by simp only [middleTime]; positivity) (by positivity), ?_⟩
  rw [middleAngle, div_lt_one (by positivity), middleTime]
  have : ((j : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast j.isLt
  linarith

/-- In the middle of each layer the strands move to the side as in the word. -/
lemma hasDerivAt_straightPoint (hpos : (w.get c₀).2 = true) (j : Fin w.length) :
    HasDerivAt (fun u => (straightPoint w c₀ (frontStrand w j) u).1)
        (if (w.get j).2 then -2 else 2) ((j : ℕ) + 1 / 2) ∧
      HasDerivAt (fun u => (straightPoint w c₀ (backStrand w j) u).1)
        (if (w.get j).2 then 2 else -2) ((j : ℕ) + 1 / 2) := by
  rcases eq_or_ne j c₀ with rfl | hj
  · have key : ∀ m, HasDerivAt (fun u => straightRadius w j m u)
        (-m * (2 * π / ((w.length : ℝ) + 1))) ((j : ℕ) + 1 / 2) := by
      intro m
      set u₀ : ℝ := (j : ℕ) + 1 / 2
      have ht : HasDerivAt (middleTurn w j) (2 * π / ((w.length : ℝ) + 1)) u₀ :=
        ((((hasDerivAt_id u₀).sub_const (middleTime w j)).div_const _).const_mul (2 * π))
          |>.congr_deriv (by ring)
      have h0 : middleTurn w j u₀ = 0 := by simp [middleTurn, middleTime, u₀]
      have hd : HasDerivAt (fun u => Real.cos (middleTurn w j u) - m * Real.sin (middleTurn w j u))
          (-m * (2 * π / ((w.length : ℝ) + 1))) u₀ := by
        refine (ht.cos.sub (ht.sin.const_mul m)).congr_deriv ?_
        simp [h0]
      have hl := (hd.log (by simp [h0])).const_add ((((w.get j).1 : ℕ) : ℝ) + 3 / 2)
      refine (hl.congr_of_eventuallyEq ?_).congr_deriv (by simp [h0])
      filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt).eventually_lt_const
        (show |u₀ - middleTime w j| < 1 / 16 by rw [middleTime_middle]; norm_num)] with u hu
      simp only [Pi.sub_apply, id] at hu
      rw [straightRadius, middleBump_eq_one w j hu.le]
      simp
    have hev : ∀ᶠ u in 𝓝 (((j : ℕ) : ℝ) + 1 / 2), middleBump w j u = 1 := by
      filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt).eventually_lt_const
        (show |((j : ℕ) : ℝ) + 1 / 2 - middleTime w j| < 1 / 16 by
          rw [middleTime_middle]; norm_num)] with u hu
      exact middleBump_eq_one w j hu.le
    have hL : ((w.length : ℝ) + 1) ≠ 0 := by positivity
    rw [hpos, if_pos rfl, if_pos rfl]
    constructor
    · refine ((key (lineSlope w)).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [hev] with u hu
        simp [straightPoint_front, hu]
      · rw [lineSlope]; field_simp
    · refine ((key (-lineSlope w)).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [hev] with u hu
        simp [straightPoint_back, hu]
      · rw [lineSlope]; field_simp
  · obtain ⟨h₁, h₂⟩ := hasDerivAt_strandX_middle w j
    have hev : ∀ p, (fun u => (straightPoint w c₀ p u).1) =ᶠ[𝓝 (((j : ℕ) : ℝ) + 1 / 2)]
        strandX w p := fun p => by
      filter_upwards [Metric.ball_mem_nhds ((((j : ℕ) : ℝ) + 1 / 2))
        (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      rw [straightPoint_of_far w c₀ p (middle_far hj hu.le)]
      rfl
    exact ⟨h₁.congr_of_eventuallyEq (hev _), h₂.congr_of_eventuallyEq (hev _)⟩

/-- The link with a straight crossing projects to the closure diagram of the word with the labels
of the closed word, each crossing on the sheets of its two strands. -/
theorem exists_labelsPositions_straightSystem (hpos : (w.get c₀).2 = true) :
    (straightSystem w c₀ hpos).toLink.IsGeneric ∧
      ∃ place, w.closureDiagram.IsProjectionVia (straightSystem w c₀ hpos).toLink place ∧
        w.LabelsPositions (straightSystem w c₀ hpos).toLink place
          (straightSystem w c₀ hpos).componentOf ∧
        ∀ (j : Fin w.length) (b : Bool), (straightSystem w c₀ hpos).IsPlace (place (j, b))
          (middleAngle w j) (if b then frontStrand w j else backStrand w j) := by
  set A := straightSystem w c₀ hpos
  set L : ℝ := (w.length : ℝ) + 1 with hLdef
  have hL : 0 < L := w.succ_length_pos
  have hpt : ∀ p, ∀ φ ∈ Ico (0 : ℝ) 1, A.point p φ = straightPoint w c₀ p (φ * L) :=
    fun p φ hφ => straightSystem_point hpos p hφ
  have hmem : ∀ j, middleAngle w j ∈ Ico (0 : ℝ) 1 := fun j =>
    Ioo_subset_Ico_self (middleAngle_mem j)
  have hfst : ∀ p j, (A.point p (middleAngle w j)).1 = strandX w p ((j : ℕ) + 1 / 2) :=
    fun p j => by
    rw [hpt p _ (hmem j), middleAngle_mul]
    exact straightPoint_fst_middle hpos j p
  have hder : ∀ p (j : Fin w.length) x,
      HasDerivAt (fun u => (straightPoint w c₀ p u).1) x ((j : ℕ) + 1 / 2) →
      deriv (fun s => (A.point p s).1) (middleAngle w j) = x * L := by
    intro p j x hx
    refine HasDerivAt.deriv (((hx.comp_of_eq (middleAngle w j) ((hasDerivAt_id _).mul_const L)
      (by simpa [middleTime] using (middleAngle_mul j).symm)).congr_of_eventuallyEq ?_).congr_deriv
      (by simp))
    filter_upwards [Ioo_mem_nhds (middleAngle_mem j).1 (middleAngle_mem j).2] with s hs
    simp [hpt p s ⟨hs.1.le, hs.2⟩]
  obtain ⟨hg, place, hs, hp⟩ := A.exists_isProjectionVia_closureDiagram w (middleAngle w)
    (frontStrand w) (backStrand w)
    (fun a b hab => div_lt_div_of_pos_right
      (by simpa [middleTime] using hab) hL)
    hmem (frontStrand_ne_backStrand w)
    (fun j => by rw [hfst, hfst, (strand_middle w j).1])
    (fun φ hφ a b hab h => by
      rw [hpt a φ hφ, hpt b φ hφ] at h
      obtain ⟨j, hj, hab'⟩ := straightPoint_fst_eq_imp hpos hab h
      exact ⟨j, (eq_div_iff hL.ne').2 hj, hab'⟩)
    (fun j => by
      rw [hpt _ _ (hmem j), hpt _ _ (hmem j), middleAngle_mul, middleTime]
      rcases eq_or_ne j c₀ with rfl | hj
      · have hb := middleBump_eq_one w j (u := ((j : ℕ) : ℝ) + 1 / 2)
          (by rw [middleTime_middle]; norm_num)
        simp only [straightPoint_front, straightPoint_back, hb]
        norm_num
      · rw [straightPoint_of_far w c₀ _ (middle_far hj (by simp)),
          straightPoint_of_far w c₀ _ (middle_far hj (by simp))]
        exact neg_lt_neg (strand_middle w j).2.1)
    (fun j => by simp only [hfst]; exact (strand_middle w j).2.2)
    (fun j => by
      obtain ⟨h₁, h₂⟩ := hasDerivAt_straightPoint hpos j
      rw [hder _ _ _ h₁, hder _ _ _ h₂]
      cases (w.get j).2 <;> simp <;> linarith)
    (fun j => by
      obtain ⟨h₁, h₂⟩ := hasDerivAt_straightPoint hpos j
      rw [hder _ _ _ h₁, hder _ _ _ h₂]
      cases (w.get j).2 <;> simp [hL]; linarith)
  exact ⟨hg, place, hs,
    w.labelsPositions_of_place A.componentOf w.componentAt_eq_iff
      (fun j b => (hp j b).componentOf_eq.symm), hp⟩

end Canon.BraidWord

end
