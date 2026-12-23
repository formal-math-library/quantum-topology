import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cross product of plane vectors and the cyclic order of directions

Plane vectors are pairs of real numbers.  This file collects the elementary facts about the cross
product `u.1 * v.2 - u.2 * v.1` of two plane vectors that are used to count how often a vertical
ray crosses the edges of a map drawn in the plane with straight edges.

* `PlaneMap.cross`: the cross product of two plane vectors.
* `PlaneMap.Ccw3`: three directions follow each other counterclockwise.
* `PlaneMap.indCcw3_sub`: the relation between the cyclic positions of four directions that makes
  the count of ray crossings near a vertex independent of the direction of the ray.
* `PlaneMap.eventually_pos_of_lex`: the sign of a quadratic expression in a small positive
  parameter.
-/

open Filter Topology

namespace PlaneMap

/-- The cross product (determinant) of two plane vectors. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The scalar product of two plane vectors. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- The rotation of a plane vector by a quarter turn counterclockwise. -/
def quarter (u : ℝ × ℝ) : ℝ × ℝ := (-u.2, u.1)

/-- The direction pointing straight down. -/
def down : ℝ × ℝ := (0, -1)

theorem cross_self (u : ℝ × ℝ) : cross u u = 0 := by
  unfold cross
  ring

theorem cross_comm (u v : ℝ × ℝ) : cross u v = -cross v u := by
  unfold cross
  ring

theorem cross_add_left (u v w : ℝ × ℝ) : cross (u + v) w = cross u w + cross v w := by
  simp only [cross, Prod.fst_add, Prod.snd_add]
  ring

theorem cross_add_right (u v w : ℝ × ℝ) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross, Prod.fst_add, Prod.snd_add]
  ring

theorem cross_sub_left (u v w : ℝ × ℝ) : cross (u - v) w = cross u w - cross v w := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  ring

theorem cross_sub_right (u v w : ℝ × ℝ) : cross u (v - w) = cross u v - cross u w := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  ring

theorem cross_smul_left (c : ℝ) (u v : ℝ × ℝ) : cross (c • u) v = c * cross u v := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem cross_smul_right (c : ℝ) (u v : ℝ × ℝ) : cross u (c • v) = c * cross u v := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem cross_neg_left (u v : ℝ × ℝ) : cross (-u) v = -cross u v := by
  simp only [cross, Prod.fst_neg, Prod.snd_neg]
  ring

theorem cross_neg_right (u v : ℝ × ℝ) : cross u (-v) = -cross u v := by
  simp only [cross, Prod.fst_neg, Prod.snd_neg]
  ring

theorem cross_down_right (u : ℝ × ℝ) : cross u down = -u.1 := by
  simp only [cross, down]
  ring

theorem cross_down_left (u : ℝ × ℝ) : cross down u = u.1 := by
  simp only [cross, down]
  ring

theorem cross_quarter_left (u v : ℝ × ℝ) : cross (quarter u) v = -dot u v := by
  simp only [cross, dot, quarter]
  ring

theorem cross_quarter_right (u v : ℝ × ℝ) : cross u (quarter v) = dot u v := by
  simp only [cross, dot, quarter]
  ring

theorem dot_comm (u v : ℝ × ℝ) : dot u v = dot v u := by
  unfold dot
  ring

theorem dot_add_right (u v w : ℝ × ℝ) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

theorem dot_smul_right (c : ℝ) (u v : ℝ × ℝ) : dot u (c • v) = c * dot u v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem dot_quarter_self (u : ℝ × ℝ) : dot u (quarter u) = 0 := by
  simp only [dot, quarter]
  ring

theorem cross_quarter_self (u : ℝ × ℝ) : cross u (quarter u) = dot u u :=
  cross_quarter_right u u

theorem dot_self_pos {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < dot u u := by
  have h : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hu (Prod.ext hcon.1 hcon.2)
  unfold dot
  rcases h with h | h
  · nlinarith [sq_nonneg u.2, mul_self_pos.2 h]
  · nlinarith [sq_nonneg u.1, mul_self_pos.2 h]

/-- Lagrange's identity: two nonzero plane vectors cannot have both cross product and scalar
product equal to zero. -/
theorem cross_sq_add_dot_sq (u v : ℝ × ℝ) :
    cross u v ^ 2 + dot u v ^ 2 = dot u u * dot v v := by
  unfold cross dot
  ring

theorem cross_ne_zero_or_dot_ne_zero {u v : ℝ × ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    cross u v ≠ 0 ∨ dot u v ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  have h := cross_sq_add_dot_sq u v
  rw [hcon.1, hcon.2] at h
  have h1 := mul_pos (dot_self_pos hu) (dot_self_pos hv)
  norm_num at h
  rcases h with h | h
  · exact (dot_self_pos hu).ne' h
  · exact (dot_self_pos hv).ne' h

/-- A vector is recovered from its cross product and its scalar product with a fixed vector. -/
theorem dot_self_smul (u v : ℝ × ℝ) :
    dot u u • v = dot u v • u + cross u v • quarter u := by
  refine Prod.ext ?_ ?_
  · simp only [cross, dot, quarter, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    ring
  · simp only [cross, dot, quarter, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    ring

/-- The Grassmann–Plücker relation between the six cross products of four plane vectors. -/
theorem cross_mul_cross (a b c d : ℝ × ℝ) :
    cross a b * cross c d - cross a c * cross b d + cross a d * cross b c = 0 := by
  unfold cross
  ring

/-- The directions `a`, `b`, `c` follow each other counterclockwise: turning counterclockwise from
`a` one meets `b` before `c`.  In terms of cross products, at least two of the three turns from
`a` to `b`, from `b` to `c` and from `c` to `a` are left turns. -/
def Ccw3 (a b c : ℝ × ℝ) : Prop :=
  (0 < cross a b ∧ 0 < cross b c) ∨ (0 < cross b c ∧ 0 < cross c a) ∨
    (0 < cross c a ∧ 0 < cross a b)

theorem ccw3_smul_left {a b c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) : Ccw3 (r • a) b c ↔ Ccw3 a b c := by
  unfold Ccw3
  rw [cross_smul_left, cross_smul_right, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]

theorem ccw3_smul_right {a b c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) : Ccw3 a b (r • c) ↔ Ccw3 a b c := by
  unfold Ccw3
  rw [cross_smul_left, cross_smul_right, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]

theorem ccw3_smul_mid {a b c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) : Ccw3 a (r • b) c ↔ Ccw3 a b c := by
  unfold Ccw3
  rw [cross_smul_left, cross_smul_right, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]

/-- If two of the three turns are not left turns, the three directions do not follow each other
counterclockwise. -/
theorem not_ccw3_of_nonpos {a b c : ℝ × ℝ}
    (h : (cross a b ≤ 0 ∧ cross b c ≤ 0) ∨ (cross b c ≤ 0 ∧ cross c a ≤ 0) ∨
      (cross c a ≤ 0 ∧ cross a b ≤ 0)) : ¬ Ccw3 a b c := by
  unfold Ccw3
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    linarith

open Classical in
/-- The cyclic positions of four directions: for directions `q`, `q'`, `u` in general position,
whether `u` lies between `q` and straight down and whether it lies between `q'` and straight down
differ exactly as whether `u` lies between `q` and `q'` and whether straight down does. -/
theorem indCcw3_sub {q q' u : ℝ × ℝ} (hq : q.1 ≠ 0) (hq' : q'.1 ≠ 0) (hu : u.1 ≠ 0)
    (hqu : cross q u ≠ 0) (hq'u : cross q' u ≠ 0) (hqq' : cross q q' ≠ 0) :
    ((if Ccw3 q u down then 1 else 0 : ℤ) - (if Ccw3 q' u down then 1 else 0)) =
      (if Ccw3 q u q' then 1 else 0) - (if Ccw3 q down q' then 1 else 0) := by
  have e1 : cross u down = -u.1 := cross_down_right u
  have e2 : cross down q = q.1 := cross_down_left q
  have e3 : cross down q' = q'.1 := cross_down_left q'
  have e4 : cross q down = -q.1 := cross_down_right q
  have e5 : cross u q' = -cross q' u := cross_comm u q'
  have e6 : cross q' q = -cross q q' := cross_comm q' q
  have key : cross q u * q'.1 - cross q' u * q.1 - cross q q' * u.1 = 0 := by
    have h := cross_mul_cross q q' u down
    rw [cross_down_right, cross_down_right, cross_down_right] at h
    linarith
  simp only [Ccw3, e1, e2, e3, e4, e5, e6, neg_pos]
  generalize cross q u = x at *
  generalize cross q' u = x' at *
  generalize cross q q' = y at *
  generalize q.1 = a at *
  generalize q'.1 = a' at *
  generalize u.1 = b at *
  rcases lt_or_gt_of_ne hq with h1 | h1 <;> rcases lt_or_gt_of_ne hq' with h2 | h2 <;>
    rcases lt_or_gt_of_ne hu with h3 | h3 <;> rcases lt_or_gt_of_ne hqu with h4 | h4 <;>
    rcases lt_or_gt_of_ne hq'u with h5 | h5 <;> rcases lt_or_gt_of_ne hqq' with h6 | h6 <;>
    simp only [h1, h2, h3, h4, h5, h6, not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h3,
      not_lt_of_gt h4, not_lt_of_gt h5, not_lt_of_gt h6, and_self, and_true, and_false,
      or_self, or_true, or_false, if_true, if_false, sub_self, sub_zero, zero_sub] <;>
    first
      | rfl
      | (exfalso; nlinarith)

/-- A quadratic expression in a small positive parameter has the sign of its first coefficient
that does not vanish: the positive case. -/
theorem eventually_pos_of_lex {a b : ℝ} (c : ℝ) (h : 0 < a ∨ (a = 0 ∧ 0 < b)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε * b + ε ^ 2 * c := by
  rcases h with h | ⟨h, hb⟩
  · have hc : ContinuousAt (fun ε : ℝ => a + ε * b + ε ^ 2 * c) 0 := by fun_prop
    have h0 : (0 : ℝ) < a + 0 * b + 0 ^ 2 * c := by
      rw [zero_mul, zero_pow two_ne_zero, zero_mul, add_zero, add_zero]
      exact h
    exact (hc.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  · subst h
    have hc : ContinuousAt (fun ε : ℝ => b + ε * c) 0 := by fun_prop
    have h0 : (0 : ℝ) < b + 0 * c := by
      rw [zero_mul, add_zero]
      exact hb
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < b + ε * c :=
      (hc.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with ε h2 h3
    have h4 : 0 + ε * b + ε ^ 2 * c = ε * (b + ε * c) := by ring
    rw [h4]
    exact mul_pos h3 h2

/-- A quadratic expression in a small positive parameter has the sign of its first coefficient
that does not vanish: the negative case. -/
theorem eventually_neg_of_lex {a b : ℝ} (c : ℝ) (h : a < 0 ∨ (a = 0 ∧ b < 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), a + ε * b + ε ^ 2 * c < 0 := by
  have h' : 0 < -a ∨ (-a = 0 ∧ 0 < -b) := by
    rcases h with h | ⟨h, hb⟩
    · exact Or.inl (neg_pos.2 h)
    · exact Or.inr ⟨neg_eq_zero.2 h, neg_pos.2 hb⟩
  filter_upwards [eventually_pos_of_lex (-c) h'] with ε hε
  have h4 : -a + ε * -b + ε ^ 2 * -c = -(a + ε * b + ε ^ 2 * c) := by ring
  rw [h4] at hε
  exact neg_pos.1 hε

/-- A quadratic expression in a small positive parameter does not vanish if one of its first two
coefficients does not vanish. -/
theorem eventually_ne_of_lex {a b : ℝ} (c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), a + ε * b + ε ^ 2 * c ≠ 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · filter_upwards [eventually_neg_of_lex c (Or.inl ha)] with ε hε using hε.ne
  · have hb : b ≠ 0 := by
      rcases h with h | h
      · exact absurd ha h
      · exact h
    rcases lt_or_gt_of_ne hb with hb | hb
    · filter_upwards [eventually_neg_of_lex c (Or.inr ⟨ha, hb⟩)] with ε hε using hε.ne
    · filter_upwards [eventually_pos_of_lex c (Or.inr ⟨ha, hb⟩)] with ε hε using hε.ne'
  · filter_upwards [eventually_pos_of_lex c (Or.inl ha)] with ε hε using hε.ne'

open Classical in
/-- The number of times the upward ray from the point `w` near the origin crosses the ray from the
origin in the direction `u`, counted with the sign of the direction of `u`, in terms of the cyclic
order of the directions `w`, `u` and straight down. -/
theorem hitInd_eq {u w : ℝ × ℝ} (hu : u.1 ≠ 0) (hw : w.1 ≠ 0) (huw : cross u w ≠ 0) :
    ((if 0 < u.1 ∧ 0 < w.1 ∧ cross u w < 0 then 1 else 0 : ℤ) -
        (if u.1 < 0 ∧ w.1 < 0 ∧ 0 < cross u w then 1 else 0)) =
      (if Ccw3 w u down then 1 else 0) - (if u.1 < 0 then 1 else 0) := by
  have e1 : cross u down = -u.1 := cross_down_right u
  have e2 : cross down w = w.1 := cross_down_left w
  have e3 : cross w u = -cross u w := cross_comm w u
  simp only [Ccw3, e1, e2, e3, neg_pos]
  generalize cross u w = x at *
  generalize u.1 = b at *
  generalize w.1 = a at *
  rcases lt_or_gt_of_ne hu with h1 | h1 <;> rcases lt_or_gt_of_ne hw with h2 | h2 <;>
    rcases lt_or_gt_of_ne huw with h3 | h3 <;>
    simp only [h1, h2, h3, not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h3, and_self, and_true,
      and_false, or_self, or_true, or_false, if_true, if_false, sub_self,
      sub_zero, zero_sub]

end PlaneMap
