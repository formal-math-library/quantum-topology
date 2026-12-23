import Canon.Lemmas.PlaneMap.Cross

/-!
# Directions slightly to the left and to the right of a given direction

For a plane vector `u` and a small positive number `ε`, the vectors `u + ε • quarter u` and
`u - ε • quarter u` point slightly to the left and slightly to the right of `u`.  This file
describes which directions lie between two such vectors, counterclockwise, when `ε` is small:

* between the right side and the left side of `u` lies `u` itself
  (`PlaneMap.ccw3_sideR_self_sideL`) and no direction that is not a positive multiple of `u`
  (`PlaneMap.eventually_not_ccw3_sideR_sideL`);
* between the left side of `u` and the right side of `u'` lie neither `u` nor `u'`, nor any
  direction that does not lie between `u` and `u'` (`PlaneMap.eventually_not_ccw3_sideL_sideR`).
-/

open Filter Topology

namespace PlaneMap

/-- The direction slightly to the left of `u`. -/
def sideL (u : ℝ × ℝ) (ε : ℝ) : ℝ × ℝ := u + ε • quarter u

/-- The direction slightly to the right of `u`. -/
def sideR (u : ℝ × ℝ) (ε : ℝ) : ℝ × ℝ := u - ε • quarter u

theorem sideL_fst (u : ℝ × ℝ) (ε : ℝ) : (sideL u ε).1 = u.1 + ε * -u.2 + ε ^ 2 * 0 := by
  simp only [sideL, quarter, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  ring

theorem sideR_fst (u : ℝ × ℝ) (ε : ℝ) : (sideR u ε).1 = u.1 + ε * u.2 + ε ^ 2 * 0 := by
  simp only [sideR, quarter, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
  ring

theorem cross_sideL_left (u x : ℝ × ℝ) (ε : ℝ) :
    cross (sideL u ε) x = cross u x + ε * -dot u x + ε ^ 2 * 0 := by
  rw [sideL, cross_add_left, cross_smul_left, cross_quarter_left]
  ring

theorem cross_sideR_left (u x : ℝ × ℝ) (ε : ℝ) :
    cross (sideR u ε) x = cross u x + ε * dot u x + ε ^ 2 * 0 := by
  rw [sideR, cross_sub_left, cross_smul_left, cross_quarter_left]
  ring

theorem cross_sideL_right (x u : ℝ × ℝ) (ε : ℝ) :
    cross x (sideL u ε) = cross x u + ε * dot x u + ε ^ 2 * 0 := by
  rw [sideL, cross_add_right, cross_smul_right, cross_quarter_right]
  ring

theorem cross_sideR_right (x u : ℝ × ℝ) (ε : ℝ) :
    cross x (sideR u ε) = cross x u + ε * -dot x u + ε ^ 2 * 0 := by
  rw [sideR, cross_sub_right, cross_smul_right, cross_quarter_right]
  ring

theorem cross_sideL_sideR_self (u : ℝ × ℝ) (ε : ℝ) :
    cross (sideL u ε) (sideR u ε) = -(2 * ε * dot u u) := by
  simp only [sideL, sideR, cross, dot, quarter, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem cross_sideR_sideL (u' u : ℝ × ℝ) (ε : ℝ) :
    cross (sideR u' ε) (sideL u ε) = cross u' u + ε * (2 * dot u u') + ε ^ 2 * -cross u' u := by
  simp only [sideL, sideR, cross, dot, quarter, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The sides of a direction that is not vertical are not vertical, for a small parameter. -/
theorem eventually_side_fst_ne_zero {u : ℝ × ℝ} (hu : u.1 ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (sideL u ε).1 ≠ 0 ∧ (sideR u ε).1 ≠ 0 := by
  filter_upwards [eventually_ne_of_lex (b := -u.2) 0 (Or.inl hu),
    eventually_ne_of_lex (b := u.2) 0 (Or.inl hu)] with ε h1 h2
  rw [sideL_fst, sideR_fst]
  exact ⟨h1, h2⟩

/-- The sides of a direction are not parallel to a given direction, for a small parameter. -/
theorem eventually_cross_side_ne_zero {x u : ℝ × ℝ} (hx : x ≠ 0) (hu : u ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), cross x (sideL u ε) ≠ 0 ∧ cross x (sideR u ε) ≠ 0 := by
  have h : cross x u ≠ 0 ∨ dot x u ≠ 0 := cross_ne_zero_or_dot_ne_zero hx hu
  have h' : cross x u ≠ 0 ∨ -dot x u ≠ 0 := h.imp id neg_ne_zero.2
  filter_upwards [eventually_ne_of_lex 0 h, eventually_ne_of_lex 0 h'] with ε h1 h2
  rw [cross_sideL_right, cross_sideR_right]
  exact ⟨h1, h2⟩

/-- The left side of a direction and the right side of another direction are not parallel, for a
small parameter. -/
theorem eventually_cross_sideL_sideR_ne_zero {u u' : ℝ × ℝ} (hu : u ≠ 0) (hu' : u' ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), cross (sideL u ε) (sideR u' ε) ≠ 0 := by
  have h : cross u' u ≠ 0 ∨ 2 * dot u u' ≠ 0 := by
    rcases cross_ne_zero_or_dot_ne_zero hu' hu with h | h
    · exact Or.inl h
    · rw [dot_comm] at h
      exact Or.inr (mul_ne_zero two_ne_zero h)
  filter_upwards [eventually_ne_of_lex (-cross u' u) h] with ε h1
  rw [cross_comm, neg_ne_zero, cross_sideR_sideL]
  exact h1

/-- A direction lies between its right side and its left side. -/
theorem ccw3_sideR_self_sideL {u : ℝ × ℝ} (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Ccw3 (sideR u ε) u (sideL u ε) := by
  refine Or.inl ⟨?_, ?_⟩
  · rw [cross_sideR_left, cross_self]
    have := mul_pos hε (dot_self_pos hu)
    linarith
  · rw [cross_sideL_right, cross_self]
    have := mul_pos hε (dot_self_pos hu)
    linarith

/-- A direction that is not a positive multiple of `u` does not lie between the right side and the
left side of `u`, for a small parameter. -/
theorem eventually_not_ccw3_sideR_sideL {u x : ℝ × ℝ} (hu : u ≠ 0) (hx : x ≠ 0)
    (hux : ¬ (cross u x = 0 ∧ 0 < dot u x)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ Ccw3 (sideR u ε) x (sideL u ε) := by
  have hC : ∀ᶠ ε in 𝓝[>] (0 : ℝ), cross (sideL u ε) (sideR u ε) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [cross_sideL_sideR_self]
    have := mul_pos (Set.mem_Ioi.1 hε) (dot_self_pos hu)
    linarith
  have hA : cross u x < 0 ∨ (cross u x = 0 ∧ dot u x < 0) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), cross (sideR u ε) x ≤ 0 := by
    intro h
    filter_upwards [eventually_neg_of_lex 0 h] with ε h1
    rw [cross_sideR_left]
    exact h1.le
  have hB : cross x u < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), cross x (sideL u ε) ≤ 0 := by
    intro h
    filter_upwards [eventually_neg_of_lex (b := dot x u) 0 (Or.inl h)] with ε h1
    rw [cross_sideL_right]
    exact h1.le
  rcases lt_trichotomy (cross u x) 0 with h | h | h
  · filter_upwards [hA (Or.inl h), hC] with ε h1 h2
    exact not_ccw3_of_nonpos (Or.inr (Or.inr ⟨h2, h1⟩))
  · have h3 : dot u x < 0 := by
      rcases cross_ne_zero_or_dot_ne_zero hu hx with h4 | h4
      · exact absurd h h4
      · exact lt_of_le_of_ne (not_lt.1 fun h5 => hux ⟨h, h5⟩) h4
    filter_upwards [hA (Or.inr ⟨h, h3⟩), hC] with ε h1 h2
    exact not_ccw3_of_nonpos (Or.inr (Or.inr ⟨h2, h1⟩))
  · have h3 : cross x u < 0 := by
      rw [cross_comm]
      linarith
    filter_upwards [hB h3, hC] with ε h1 h2
    exact not_ccw3_of_nonpos (Or.inr (Or.inl ⟨h1, h2⟩))

/-- The turn from the right side of `u'` to the left side of `u` is a right turn for a small
parameter, if the turn from `u'` to `u` is a right turn or a half turn. -/
theorem eventually_cross_sideR_sideL_nonpos {u u' : ℝ × ℝ}
    (h : cross u' u < 0 ∨ (cross u' u = 0 ∧ dot u u' < 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), cross (sideR u' ε) (sideL u ε) ≤ 0 := by
  have h' : cross u' u < 0 ∨ (cross u' u = 0 ∧ 2 * dot u u' < 0) := by
    rcases h with h | ⟨h, h1⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, by linarith⟩
  filter_upwards [eventually_neg_of_lex (-cross u' u) h'] with ε h1
  rw [cross_sideR_sideL]
  exact h1.le

/-- The turn from the left side of `u` to `x` is a right turn for a small parameter, if the turn
from `u` to `x` is a right turn or no turn at all. -/
theorem eventually_cross_sideL_nonpos {u x : ℝ × ℝ}
    (h : cross u x < 0 ∨ (cross u x = 0 ∧ 0 < dot u x)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), cross (sideL u ε) x ≤ 0 := by
  have h' : cross u x < 0 ∨ (cross u x = 0 ∧ -dot u x < 0) := by
    rcases h with h | ⟨h, h1⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, by linarith⟩
  filter_upwards [eventually_neg_of_lex 0 h'] with ε h1
  rw [cross_sideL_left]
  exact h1.le

/-- The turn from `x` to the right side of `u'` is a right turn for a small parameter, if the turn
from `x` to `u'` is a right turn or no turn at all. -/
theorem eventually_cross_sideR_nonpos {x u' : ℝ × ℝ}
    (h : cross x u' < 0 ∨ (cross x u' = 0 ∧ 0 < dot x u')) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), cross x (sideR u' ε) ≤ 0 := by
  have h' : cross x u' < 0 ∨ (cross x u' = 0 ∧ -dot x u' < 0) := by
    rcases h with h | ⟨h, h1⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, by linarith⟩
  filter_upwards [eventually_neg_of_lex 0 h'] with ε h1
  rw [cross_sideR_right]
  exact h1.le

/-- The direction `u` does not lie between its own left side and the right side of any direction
`u'`, for a small parameter. -/
theorem eventually_not_ccw3_sideL_sideR_left {u u' : ℝ × ℝ} (hu : u ≠ 0) (hu' : u' ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ Ccw3 (sideL u ε) u (sideR u' ε) := by
  have hA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), cross (sideL u ε) u ≤ 0 :=
    eventually_cross_sideL_nonpos (Or.inr ⟨cross_self u, dot_self_pos hu⟩)
  rcases lt_trichotomy (cross u u') 0 with h | h | h
  · filter_upwards [hA, eventually_cross_sideR_nonpos (Or.inl h)] with ε h1 h2
    exact not_ccw3_of_nonpos (Or.inl ⟨h1, h2⟩)
  · have h3 : dot u u' ≠ 0 := by
      rcases cross_ne_zero_or_dot_ne_zero hu hu' with h4 | h4
      · exact absurd h h4
      · exact h4
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · have h5 : cross u' u = 0 := by rw [cross_comm, h, neg_zero]
      filter_upwards [hA, eventually_cross_sideR_sideL_nonpos (Or.inr ⟨h5, h4⟩)] with ε h1 h2
      exact not_ccw3_of_nonpos (Or.inr (Or.inr ⟨h2, h1⟩))
    · filter_upwards [hA, eventually_cross_sideR_nonpos (Or.inr ⟨h, h4⟩)] with ε h1 h2
      exact not_ccw3_of_nonpos (Or.inl ⟨h1, h2⟩)
  · have h5 : cross u' u < 0 := by
      rw [cross_comm]
      linarith
    filter_upwards [hA, eventually_cross_sideR_sideL_nonpos (Or.inl h5)] with ε h1 h2
    exact not_ccw3_of_nonpos (Or.inr (Or.inr ⟨h2, h1⟩))

/-- The direction `u'` does not lie between the left side of any direction `u` and its own right
side, for a small parameter. -/
theorem eventually_not_ccw3_sideL_sideR_right {u u' : ℝ × ℝ} (hu : u ≠ 0) (hu' : u' ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ Ccw3 (sideL u ε) u' (sideR u' ε) := by
  have hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), cross u' (sideR u' ε) ≤ 0 :=
    eventually_cross_sideR_nonpos (Or.inr ⟨cross_self u', dot_self_pos hu'⟩)
  rcases lt_trichotomy (cross u u') 0 with h | h | h
  · filter_upwards [eventually_cross_sideL_nonpos (Or.inl h), hB] with ε h1 h2
    exact not_ccw3_of_nonpos (Or.inl ⟨h1, h2⟩)
  · have h3 : dot u u' ≠ 0 := by
      rcases cross_ne_zero_or_dot_ne_zero hu hu' with h4 | h4
      · exact absurd h h4
      · exact h4
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · have h5 : cross u' u = 0 := by rw [cross_comm, h, neg_zero]
      filter_upwards [hB, eventually_cross_sideR_sideL_nonpos (Or.inr ⟨h5, h4⟩)] with ε h1 h2
      exact not_ccw3_of_nonpos (Or.inr (Or.inl ⟨h1, h2⟩))
    · filter_upwards [eventually_cross_sideL_nonpos (Or.inr ⟨h, h4⟩), hB] with ε h1 h2
      exact not_ccw3_of_nonpos (Or.inl ⟨h1, h2⟩)
  · have h5 : cross u' u < 0 := by
      rw [cross_comm]
      linarith
    filter_upwards [hB, eventually_cross_sideR_sideL_nonpos (Or.inl h5)] with ε h1 h2
    exact not_ccw3_of_nonpos (Or.inr (Or.inl ⟨h1, h2⟩))

/-- A direction `x` that does not lie between `u` and `u'` does not lie between the left side of
`u` and the right side of `u'` either, for a small parameter, if no two of the three directions
`u`, `u'`, `x` are positive multiples of each other. -/
theorem eventually_not_ccw3_sideL_sideR {u u' x : ℝ × ℝ} (hu : u ≠ 0) (hu' : u' ≠ 0) (hx : x ≠ 0)
    (h0 : ¬ Ccw3 u x u') (hux : ¬ (cross u x = 0 ∧ 0 < dot u x))
    (hu'x : ¬ (cross u' x = 0 ∧ 0 < dot u' x)) (huu' : ¬ (cross u u' = 0 ∧ 0 < dot u u')) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ Ccw3 (sideL u ε) x (sideR u' ε) := by
  have hn : 0 < dot u u := dot_self_pos hu
  have hn' : 0 < dot u' u' := dot_self_pos hu'
  have I1 : dot u u * cross x u' = dot u x * cross u u' - cross u x * dot u u' := by
    unfold cross dot
    ring
  have I2 : dot u' u' * cross u x = dot u' x * cross u u' + cross u' x * dot u u' := by
    unfold cross dot
    ring
  have I3 : dot u u * dot u' x = dot u x * dot u u' + cross u x * cross u u' := by
    unfold cross dot
    ring
  have e1 : cross u' u = -cross u u' := cross_comm u' u
  have e2 : cross u' x = -cross x u' := cross_comm u' x
  -- consequences of the three hypotheses on multiples
  have ha : cross u x = 0 → dot u x < 0 := by
    intro h
    rcases cross_ne_zero_or_dot_ne_zero hu hx with h4 | h4
    · exact absurd h h4
    · exact lt_of_le_of_ne (not_lt.1 fun h5 => hux ⟨h, h5⟩) h4
  have hb : cross x u' = 0 → dot u' x < 0 := by
    intro h
    have h' : cross u' x = 0 := by rw [e2, h, neg_zero]
    rcases cross_ne_zero_or_dot_ne_zero hu' hx with h4 | h4
    · exact absurd h' h4
    · exact lt_of_le_of_ne (not_lt.1 fun h5 => hu'x ⟨h', h5⟩) h4
  have hc : cross u u' = 0 → dot u u' < 0 := by
    intro h
    rcases cross_ne_zero_or_dot_ne_zero hu hu' with h4 | h4
    · exact absurd h h4
    · exact lt_of_le_of_ne (not_lt.1 fun h5 => huu' ⟨h, h5⟩) h4
  -- the two turns that are right turns
  have key : (cross u x < 0 ∧ cross x u' < 0) ∨
      ((cross u' u < 0 ∨ (cross u' u = 0 ∧ dot u u' < 0)) ∧ (cross u x < 0 ∨ cross x u' < 0)) := by
    rcases lt_or_ge 0 (cross u' u) with hpos | hnonpos
    · -- the turn from `u'` to `u` is a left turn
      left
      have hb0 : cross x u' ≤ 0 := not_lt.1 fun h => h0 (Or.inr (Or.inl ⟨h, hpos⟩))
      have ha0 : cross u x ≤ 0 := not_lt.1 fun h => h0 (Or.inr (Or.inr ⟨hpos, h⟩))
      constructor
      · refine lt_of_le_of_ne ha0 fun h => ?_
        have h1 := ha h
        rw [h, zero_mul, sub_zero] at I1
        have h2 : 0 < dot u x * cross u u' := by
          have : cross u u' < 0 := by linarith
          exact mul_pos_of_neg_of_neg h1 this
        have h3 : 0 < dot u u * cross x u' := by linarith
        have h4 : 0 < cross x u' := by
          by_contra h5
          have := mul_nonpos_of_nonneg_of_nonpos hn.le (not_lt.1 h5)
          linarith
        linarith
      · refine lt_of_le_of_ne hb0 fun h => ?_
        have h1 := hb h
        rw [e2, h, neg_zero, zero_mul, add_zero] at I2
        have h2 : 0 < dot u' x * cross u u' := by
          have : cross u u' < 0 := by linarith
          exact mul_pos_of_neg_of_neg h1 this
        have h4 : 0 < cross u x := by
          by_contra h5
          have := mul_nonpos_of_nonneg_of_nonpos hn'.le (not_lt.1 h5)
          linarith
        linarith
    · -- the turn from `u'` to `u` is a right turn or a half turn
      right
      have hC : cross u' u < 0 ∨ (cross u' u = 0 ∧ dot u u' < 0) := by
        rcases lt_or_eq_of_le hnonpos with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hc (by linarith)⟩
      refine ⟨hC, ?_⟩
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      obtain ⟨ha0, hb0⟩ := hcon
      have hcu : 0 ≤ cross u u' := by linarith
      rcases lt_or_eq_of_le ha0 with ha1 | ha1
      · rcases lt_or_eq_of_le hb0 with hb1 | hb1
        · exact h0 (Or.inl ⟨ha1, hb1⟩)
        · have h1 := hb hb1.symm
          rw [e2, ← hb1, neg_zero, zero_mul, add_zero] at I2
          have h2 : dot u' x * cross u u' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1.le hcu
          have h3 : 0 < dot u' u' * cross u x := mul_pos hn' ha1
          linarith
      · have h1 := ha ha1.symm
        rw [← ha1, zero_mul, sub_zero] at I1
        have h2 : dot u x * cross u u' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1.le hcu
        have h3 : 0 ≤ dot u u * cross x u' := mul_nonneg hn.le hb0
        have h4 : dot u x * cross u u' = 0 := by linarith
        have h5 : cross u u' = 0 := by
          rcases mul_eq_zero.1 h4 with h6 | h6
          · exact absurd h6 h1.ne
          · exact h6
        have h6 : cross x u' = 0 := by
          rw [h5, mul_zero] at I1
          rcases mul_eq_zero.1 I1 with h7 | h7
          · exact absurd h7 hn.ne'
          · exact h7
        have h7 := hc h5
        rw [← ha1, zero_mul, add_zero] at I3
        have h8 : 0 < dot u x * dot u u' := mul_pos_of_neg_of_neg h1 h7
        have h9 : 0 < dot u' x := by
          by_contra h10
          have := mul_nonpos_of_nonneg_of_nonpos hn.le (not_lt.1 h10)
          linarith
        exact hu'x ⟨by rw [e2, h6, neg_zero], h9⟩
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · filter_upwards [eventually_cross_sideL_nonpos (Or.inl h1),
      eventually_cross_sideR_nonpos (Or.inl h2)] with ε h3 h4
    exact not_ccw3_of_nonpos (Or.inl ⟨h3, h4⟩)
  · filter_upwards [eventually_cross_sideR_sideL_nonpos h1,
      eventually_cross_sideL_nonpos (Or.inl h2)] with ε h3 h4
    exact not_ccw3_of_nonpos (Or.inr (Or.inr ⟨h3, h4⟩))
  · filter_upwards [eventually_cross_sideR_sideL_nonpos h1,
      eventually_cross_sideR_nonpos (Or.inl h2)] with ε h3 h4
    exact not_ccw3_of_nonpos (Or.inr (Or.inl ⟨h4, h3⟩))

end PlaneMap
