/-
The colouring of the turning trefoil in a plane orthogonal to its axis.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Rule

/-!
# The colouring in a plane orthogonal to the axis

At the three points of a plane the colouring is given by the numbers of half turns past the three
chord angles, which differ from each other by amounts in known ranges.

## Main results

* `SurfaceKnot.TwistSpun.IsPlane.colourShift_eq`;
* `SurfaceKnot.TwistSpun.IsPlane.isAdmissible_before`: just before a curve.
-/

noncomputable section

open Real Set Filter Topology

namespace SurfaceKnot.TwistSpun

/-- The parameters of the three points of the trefoil in a plane, in increasing order. -/
structure IsPlane (r : Fin 3 → ℝ) : Prop where
  lt01 : r 0 < r 1
  lt12 : r 1 < r 2
  sum : r 0 + r 1 + r 2 = 0
  prod : r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = -3

/-- The number of half turns of `φ` past each of the three chord angles of a plane. -/
def halfTurns (φ : ℝ) (r : Fin 3 → ℝ) (j : Fin 3) : ℤ := ⌊(φ - chordAngle (r j)) / π⌋

/-- The flag goes with the plane. -/
def IsFlag (l : Bool) (r : Fin 3 → ℝ) : Prop :=
  (1 < cubic (r 1) → l = true) ∧ (cubic (r 1) < -1 → l = false)

theorem isFlag_decide (r : Fin 3 → ℝ) : IsFlag (decide (1 < cubic (r 1))) r :=
  ⟨fun h => decide_eq_true h, fun h => decide_eq_false fun h' => by linarith⟩

theorem floor_sub_floor_mem {a b : ℝ} {k : ℤ} (h : a - b ∈ Ioo (k : ℝ) (k + 1)) :
    k ≤ ⌊a⌋ - ⌊b⌋ ∧ ⌊a⌋ - ⌊b⌋ ≤ k + 1 := by
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  have e1 : ((k - 1 : ℤ) : ℝ) < ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) := by push_cast; linarith [h.1]
  have e2 : ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith [h.2]
  have e1' : k - 1 < ⌊a⌋ - ⌊b⌋ := by exact_mod_cast e1
  have e2' : ⌊a⌋ - ⌊b⌋ < k + 2 := by exact_mod_cast e2
  omega

namespace IsPlane

variable {r : Fin 3 → ℝ}

theorem third_zero (h : IsPlane r) : thirdLeft (r 0) = r 1 ∧ thirdRight (r 0) = r 2 :=
  thirdLeft_eq h.sum h.prod h.lt12.le

theorem third_one (h : IsPlane r) : thirdLeft (r 1) = r 0 ∧ thirdRight (r 1) = r 2 :=
  thirdLeft_eq (by linarith [h.sum]) (by linarith [h.prod]) (h.lt01.trans h.lt12).le

theorem third_two (h : IsPlane r) : thirdLeft (r 2) = r 0 ∧ thirdRight (r 2) = r 1 :=
  thirdLeft_eq (by linarith [h.sum]) (by linarith [h.prod]) h.lt01.le

theorem mem_zero (h : IsPlane r) : r 0 ∈ Ioo (-2) (-1) := by
  have e : r 1 = -r 0 - r 2 := by linarith [h.sum]
  have h1 := h.lt01; have h2 := h.lt12; have h3 := h.prod
  rw [e] at h1 h2 h3
  constructor <;> nlinarith

theorem mem_two (h : IsPlane r) : r 2 ∈ Ioo 1 2 := by
  have e : r 1 = -r 0 - r 2 := by linarith [h.sum]
  have h1 := h.lt01; have h2 := h.lt12; have h3 := h.prod
  rw [e] at h1 h2 h3
  constructor <;> nlinarith

theorem mem_one (h : IsPlane r) : r 1 ∈ Ioo (-1) 1 := by
  have e : r 0 = -r 1 - r 2 := by linarith [h.sum]
  have h1 := h.lt01; have h2 := h.lt12; have h3 := h.prod
  rw [e] at h1 h3
  constructor <;> nlinarith

theorem cubic_eq (h : IsPlane r) : cubic (r 0) = cubic (r 1) ∧ cubic (r 2) = cubic (r 1) := by
  have h' : r 1 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [h.mem_one.1], by linarith [h.mem_one.2]⟩
  constructor
  · rw [← h.third_one.1, cubic_thirdLeft h']
  · rw [← h.third_one.2, cubic_thirdRight h']

theorem mem_Icc (h : IsPlane r) (i : Fin 3) : r i ∈ Ioo (-2 : ℝ) 2 := by
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta]
  · exact ⟨h.mem_zero.1, by linarith [h.mem_zero.2]⟩
  · exact ⟨by linarith [h.mem_one.1], by linarith [h.mem_one.2]⟩
  · exact ⟨by linarith [h.mem_two.1], h.mem_two.2⟩

/-- Where the three parameters lie, by the value of the cubic. -/
theorem cases_cubic (h : IsPlane r) (hc : cubic (r 1) ^ 2 ≠ 1) :
    (1 < cubic (r 1) ∧ r 1 < 0 ∧ cubicRoot 1 < r 2 ∧ -cubicRoot 2 < r 0 ∧ r 1 < -cubicRoot 4) ∨
    (cubic (r 1) ∈ Ioo (-1) 1 ∧ r 2 ∈ Ioo (cubicRoot 2) (cubicRoot 1) ∧
      -r 0 ∈ Ioo (cubicRoot 2) (cubicRoot 1) ∧ |r 1| < cubicRoot 4) ∨
    (cubic (r 1) < -1 ∧ 0 < r 1 ∧ r 2 < cubicRoot 2 ∧ r 0 < -cubicRoot 1 ∧
      cubicRoot 4 < r 1) := by
  obtain ⟨e0, e2⟩ := h.cubic_eq
  have h0 := h.mem_zero
  have h1 := h.mem_one
  have h2 := h.mem_two
  have c2 := one_lt_cubicRoot_two
  have c1 := c2.trans cubicRoot_two_lt_one
  have c4 := cubicRoot_four_mem
  have e4 : cubic (-cubicRoot 4) = 1 := by rw [cubic_neg, cubic_cubicRoot_four, neg_neg]
  have e20 : cubic (-cubicRoot 2) = 1 := by rw [cubic_neg, cubic_cubicRoot_two, neg_neg]
  have e10 : cubic (-cubicRoot 1) = -1 := by rw [cubic_neg, cubic_cubicRoot_one]
  have m4 : -cubicRoot 4 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [c4.2], by linarith [c4.1]⟩
  have m4' : cubicRoot 4 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [c4.1], c4.2.le⟩
  have p1 : cubic (r 1) < cubic (-cubicRoot 4) ↔ -cubicRoot 4 < r 1 :=
    strictAntiOn_cubic.lt_iff_gt (Ioo_subset_Icc_self h1) m4
  have p1' : cubic (cubicRoot 4) < cubic (r 1) ↔ r 1 < cubicRoot 4 :=
    strictAntiOn_cubic.lt_iff_gt m4' (Ioo_subset_Icc_self h1)
  have q1 : cubic (-cubicRoot 4) < cubic (r 1) ↔ r 1 < -cubicRoot 4 :=
    strictAntiOn_cubic.lt_iff_gt m4 (Ioo_subset_Icc_self h1)
  have q1' : cubic (r 1) < cubic (cubicRoot 4) ↔ cubicRoot 4 < r 1 :=
    strictAntiOn_cubic.lt_iff_gt (Ioo_subset_Icc_self h1) m4'
  have p2 : cubic (r 2) < cubic (cubicRoot 1) ↔ r 2 < cubicRoot 1 :=
    strictMonoOn_cubic.lt_iff_lt h2.1.le c1.le
  have p2' : cubic (cubicRoot 2) < cubic (r 2) ↔ cubicRoot 2 < r 2 :=
    strictMonoOn_cubic.lt_iff_lt c2.le h2.1.le
  have q2 : cubic (cubicRoot 1) < cubic (r 2) ↔ cubicRoot 1 < r 2 :=
    strictMonoOn_cubic.lt_iff_lt c1.le h2.1.le
  have q2' : cubic (r 2) < cubic (cubicRoot 2) ↔ r 2 < cubicRoot 2 :=
    strictMonoOn_cubic.lt_iff_lt h2.1.le c2.le
  have m0 : r 0 ∈ Iic (-1 : ℝ) := h0.2.le
  have p0 : cubic (r 0) < cubic (-cubicRoot 2) ↔ r 0 < -cubicRoot 2 :=
    strictMonoOn_cubic'.lt_iff_lt m0 (mem_Iic.2 (by linarith))
  have p0' : cubic (-cubicRoot 1) < cubic (r 0) ↔ -cubicRoot 1 < r 0 :=
    strictMonoOn_cubic'.lt_iff_lt (mem_Iic.2 (by linarith)) m0
  have q0 : cubic (-cubicRoot 2) < cubic (r 0) ↔ -cubicRoot 2 < r 0 :=
    strictMonoOn_cubic'.lt_iff_lt (mem_Iic.2 (by linarith)) m0
  have q0' : cubic (r 0) < cubic (-cubicRoot 1) ↔ r 0 < -cubicRoot 1 :=
    strictMonoOn_cubic'.lt_iff_lt m0 (mem_Iic.2 (by linarith))
  rw [e4] at p1 q1
  rw [cubic_cubicRoot_four] at p1' q1'
  rw [cubic_cubicRoot_one, e2] at p2 q2
  rw [cubic_cubicRoot_two, e2] at p2' q2'
  rw [e20, e0] at p0 q0
  rw [e10, e0] at p0' q0'
  rcases lt_trichotomy (cubic (r 1)) (-1) with hlo | hlo | hlo
  · exact Or.inr (Or.inr ⟨hlo, c4.1.trans (q1'.1 hlo), q2'.1 hlo, q0'.1 hlo, q1'.1 hlo⟩)
  · exact absurd (by rw [hlo]; norm_num) hc
  rcases lt_trichotomy (cubic (r 1)) 1 with hhi | hhi | hhi
  · exact Or.inr (Or.inl ⟨⟨hlo, hhi⟩, ⟨p2'.1 hlo, p2.1 hhi⟩,
      ⟨by linarith [p0.1 hhi], by linarith [p0'.1 hlo]⟩, abs_lt.2 ⟨p1.1 hhi, p1'.1 hlo⟩⟩)
  · exact absurd (by rw [hhi]; norm_num) hc
  · exact Or.inl ⟨hhi, by linarith [q1.1 hhi, c4.1], q2.1 hhi, q0.1 hhi, q1.1 hhi⟩

theorem gap_eq (h : IsPlane r) :
    chordAngle (r 0) - chordAngle (r 1) = chordGap (r 2) ∧
      chordAngle (r 0) - chordAngle (r 2) = chordGap (r 1) ∧
      chordAngle (r 1) - chordAngle (r 2) = chordGap (r 0) := by
  simp only [chordGap, h.third_zero.1, h.third_zero.2, h.third_one.1, h.third_one.2,
    h.third_two.1, h.third_two.2, and_self]

/-- The differences of the angles, in half turns, by the value of the cubic. -/
theorem gap_range (h : IsPlane r) {l : Bool} (hl : IsFlag l r) (hc : cubic (r 1) ^ 2 ≠ 1) :
    ∃ a b c : ℤ, chordGap (r 2) ∈ Ioo (a * π) ((a + 1) * π) ∧
      chordGap (r 0) ∈ Ioo (b * π) ((b + 1) * π) ∧
      chordGap (r 1) ∈ Ioo (c * π) ((c + 1) * π) ∧
      ((l = true ∧ a = 0 ∧ b = 2 ∧ c = 2) ∨ (a = 1 ∧ b = 1 ∧ c = 3) ∨
        (l = false ∧ a = 2 ∧ b = 0 ∧ c = 2)) := by
  have h0 := h.mem_zero
  have h1 := h.mem_one
  have h2 := h.mem_two
  have a2 : |r 2| = r 2 := abs_of_pos (by linarith [h2.1])
  have a0 : |r 0| = -r 0 := abs_of_neg (by linarith [h0.2])
  rcases h.cases_cubic hc with ⟨hc', e, e2, e0, e1⟩ | ⟨hc', e2, e0, e1⟩ | ⟨hc', e, e2, e0, e1⟩
  · refine ⟨0, 2, 2, ?_, ?_, ?_, Or.inl ⟨hl.1 hc', rfl, rfl, rfl⟩⟩
    · have := chordGap_mem_zero (t := r 2) (by rw [a2]; exact ⟨e2, h2.2⟩)
      simpa using this
    · have := chordGap_mem_two (t := r 0)
        (by rw [a0]; constructor <;> linarith [cubicRoot_four_mem.2, h0.2])
      norm_num; exact this
    · have := chordGap_mem_two (t := r 1)
        (by rw [abs_of_neg e]; constructor <;> linarith [one_lt_cubicRoot_two, h1.1])
      norm_num; exact this
  · refine ⟨1, 1, 3, ?_, ?_, ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · have := chordGap_mem_one (t := r 2) (by rwa [a2])
      norm_num; exact this
    · have := chordGap_mem_one (t := r 0) (by rwa [a0])
      norm_num; exact this
    · have := chordGap_mem_three e1
      norm_num; exact this
  · refine ⟨2, 0, 2, ?_, ?_, ?_, Or.inr (Or.inr ⟨hl.2 hc', rfl, rfl, rfl⟩)⟩
    · have := chordGap_mem_two (t := r 2)
        (by rw [a2]; constructor <;> linarith [cubicRoot_four_mem.2, h2.1])
      norm_num; exact this
    · have := chordGap_mem_zero (t := r 0) (by rw [a0]; constructor <;> linarith [h0.1])
      simpa using this
    · have := chordGap_mem_two (t := r 1)
        (by rw [abs_of_pos e]; constructor <;> linarith [one_lt_cubicRoot_two, h1.2])
      norm_num; exact this

theorem halfTurns_sub (h : IsPlane r) (φ : ℝ) {l : Bool} (hl : IsFlag l r)
    (hc : cubic (r 1) ^ 2 ≠ 1) :
    ∃ a b c : ℤ,
      (φ - chordAngle (r 1)) / π - (φ - chordAngle (r 0)) / π ∈ Ioo (a : ℝ) (a + 1) ∧
      (φ - chordAngle (r 2)) / π - (φ - chordAngle (r 1)) / π ∈ Ioo (b : ℝ) (b + 1) ∧
      (φ - chordAngle (r 2)) / π - (φ - chordAngle (r 0)) / π ∈ Ioo (c : ℝ) (c + 1) ∧
      ((l = true ∧ a = 0 ∧ b = 2 ∧ c = 2) ∨ (a = 1 ∧ b = 1 ∧ c = 3) ∨
        (l = false ∧ a = 2 ∧ b = 0 ∧ c = 2)) := by
  obtain ⟨a, b, c, ha, hb, hc', habc⟩ := h.gap_range hl hc
  obtain ⟨g1, g2, g3⟩ := h.gap_eq
  have key : ∀ {k : ℤ} {x y : ℝ}, x - y ∈ Ioo (k * π) ((k + 1) * π) →
      (φ - y) / π - (φ - x) / π ∈ Ioo (k : ℝ) (k + 1) := fun {k x y} hxy => by
    rw [← sub_div, show φ - y - (φ - x) = x - y by ring, mem_Ioo, lt_div_iff₀ pi_pos,
      div_lt_iff₀ pi_pos]
    exact hxy
  exact ⟨a, b, c, key (g1 ▸ ha), key (g3 ▸ hb), key (g2 ▸ hc'), habc⟩

theorem isAdmissible (h : IsPlane r) (φ : ℝ) {l : Bool} (hl : IsFlag l r)
    (hc : cubic (r 1) ^ 2 ≠ 1) : IsAdmissible l (halfTurns φ r) := by
  obtain ⟨a, b, c, ha, hb, hc', habc⟩ := h.halfTurns_sub φ hl hc
  have A := floor_sub_floor_mem ha
  have B := floor_sub_floor_mem hb
  have C := floor_sub_floor_mem hc'
  simp only [IsAdmissible, halfTurns]
  rcases habc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, A, B, C⟩
  · exact Or.inr (Or.inl ⟨A, B, C⟩)
  · exact Or.inr (Or.inr ⟨rfl, A, B, C⟩)

/-- At a plane through which the curve of the point `j` passes, the count just before it is
admissible too. -/
theorem isAdmissible_before (h : IsPlane r) {φ : ℝ} {j : Fin 3} {m : ℤ}
    (hm : φ - chordAngle (r j) = m * π) {l : Bool} (hl : IsFlag l r)
    (hc : cubic (r 1) ^ 2 ≠ 1) : IsAdmissible l (before (halfTurns φ r) j) := by
  obtain ⟨a, b, c, ha, hb, hc', habc⟩ := h.halfTurns_sub φ hl hc
  have hj : (φ - chordAngle (r j)) / π = m := by rw [hm]; field_simp
  have hjN : halfTurns φ r j = m := by rw [halfTurns, hj, Int.floor_intCast]
  have hle : ∀ {x : ℝ} {k : ℤ}, (m : ℝ) - x ∈ Ioo (k : ℝ) (k + 1) → ⌊x⌋ = m - k - 1 :=
    fun {x k} hx => Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith [hx.1, hx.2])
  have hge : ∀ {x : ℝ} {k : ℤ}, x - (m : ℝ) ∈ Ioo (k : ℝ) (k + 1) → ⌊x⌋ = m + k :=
    fun {x k} hx => Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith [hx.1, hx.2])
  simp only [IsAdmissible, before]
  fin_cases j <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.reduceEq, if_true,
    if_false, halfTurns] at hj hjN ⊢
  · rw [hj] at ha hc'
    rw [hjN, hge ha, hge hc'] at *
    rcases habc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
  · rw [hj] at ha hb
    rw [hjN, hle ha, hge hb] at *
    rcases habc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp <;> omega
  · rw [hj] at hb hc'
    rw [hjN, hle hb, hle hc'] at *
    rcases habc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp

theorem turns_formula (x : ℝ) :
    ⌊(x - π) / (2 * π)⌋ = (⌊x / π⌋ - 1) / 2 ∧ ⌊x / (2 * π)⌋ = ⌊x / π⌋ / 2 := by
  have h : ∀ y : ℝ, ⌊y / 2⌋ = ⌊y⌋ / 2 := fun y => by
    simpa using Int.floor_div_natCast y 2
  constructor
  · rw [show (x - π) / (2 * π) = (x / π - 1) / 2 by field_simp, h, Int.floor_sub_one]
  · rw [show x / (2 * π) = x / π / 2 by field_simp, h]

theorem turns_eq (h : IsPlane r) (φ : ℝ) :
    (turnsPlus (φ, r 0) = (halfTurns φ r 1 - 1) / 2 ∧
        turnsMinus (φ, r 0) = (halfTurns φ r 2 - 1) / 2) ∧
      (turnsPlus (φ, r 1) = (halfTurns φ r 0 - 1) / 2 ∧
        turnsMinus (φ, r 1) = halfTurns φ r 2 / 2) ∧
      (turnsPlus (φ, r 2) = halfTurns φ r 0 / 2 ∧
        turnsMinus (φ, r 2) = halfTurns φ r 1 / 2) := by
  have h0 := h.mem_zero; have h1 := h.mem_one; have h2 := h.mem_two
  simp only [turnsPlus, turnsMinus, deckerPlus, deckerMinus, halfTurns,
    h.third_zero.1, h.third_zero.2, h.third_one.1, h.third_one.2, h.third_two.1, h.third_two.2]
  rw [if_pos (show r 0 < 1 by linarith [h0.2]), if_pos h0.2, if_pos h1.2,
    if_neg (show ¬ r 1 < -1 by linarith [h1.1]), if_neg (show ¬ r 2 < 1 by linarith [h2.1]),
    if_neg (show ¬ r 2 < -1 by linarith [h2.1])]
  simp only [add_zero, ← sub_sub]
  exact ⟨⟨(turns_formula _).1, (turns_formula _).1⟩, ⟨(turns_formula _).1, (turns_formula _).2⟩,
    (turns_formula _).2, (turns_formula _).2⟩

/-- The flag may be replaced by the sign of the middle parameter. -/
theorem shiftOfTurns_decide (h : IsPlane r) {l : Bool} (hl : IsFlag l r)
    (hc : cubic (r 1) ^ 2 ≠ 1) {N : Fin 3 → ℤ}
    (hN : ∀ l', IsFlag l' r → IsAdmissible l' N) :
    shiftOfTurns (decide (r 1 < 0)) ((N 0 - 1) / 2) (N 2 / 2) = planeShift l N 1 := by
  show _ = shiftOfTurns l _ _
  rcases h.cases_cubic hc with ⟨hc', e, -⟩ | ⟨hc', -⟩ | ⟨hc', e, -⟩
  · rw [decide_eq_true e, hl.1 hc']
  · have hl' : ∀ l', IsFlag l' r :=
      fun _ => ⟨fun h' => absurd h' hc'.2.not_gt, fun h' => absurd h' hc'.1.not_gt⟩
    have t := hN true (hl' true)
    have f := hN false (hl' false)
    simp only [IsAdmissible, Bool.true_eq_false, false_and, or_false, true_and,
      Bool.false_eq_true, false_or] at t f
    cases decide (r 1 < 0) <;> cases l <;>
      simp only [shiftOfTurns, Int.even_iff, Bool.false_eq_true, if_false, if_true] <;>
      split_ifs <;> first | rfl | (exfalso; omega)
  · rw [decide_eq_false (not_lt.2 e.le), hl.2 hc']

/-- The colouring at the three points of a plane. -/
theorem colourShift_eq (h : IsPlane r) (φ : ℝ) {l : Bool} (hl : IsFlag l r)
    (hc : cubic (r 1) ^ 2 ≠ 1) (i : Fin 3) :
    colourShift (φ, r i) = planeShift l (halfTurns φ r) i := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := h.turns_eq φ
  rw [colourShift, if_pos (h.mem_Icc i)]
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta]
  · rw [a0, b0, decide_eq_true (show r 0 < 0 by linarith [h.mem_zero.2])]
    rfl
  · rw [a1, b1]
    exact h.shiftOfTurns_decide hl hc fun l' hl' => h.isAdmissible φ hl' hc
  · rw [a2, b2, decide_eq_false (show ¬ r 2 < 0 by linarith [h.mem_two.1])]
    rfl

end IsPlane

end SurfaceKnot.TwistSpun
