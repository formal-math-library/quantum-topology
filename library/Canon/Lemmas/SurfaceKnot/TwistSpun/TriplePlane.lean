/-
The planes in which the turning trefoil has triple points.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Side
import Canon.Lemmas.SurfaceKnot.TwistSpun.Plane

/-!
# The planes of the triple points

Where the cubic is `1` or `-1` and the angle is `π / 4` or `3π / 4` up to half turns, the three
chord angles of the plane are all passed by whole numbers of half turns.  Then the order of the
three heights and the colours next to the points are read off from these numbers.

## Main definitions

* `SurfaceKnot.TwistSpun.tripleRoots`, `SurfaceKnot.TwistSpun.tripleAngle`,
  `SurfaceKnot.TwistSpun.tripleTurns`, `SurfaceKnot.TwistSpun.tripleOrder`: the eight planes.

## Main results

* `SurfaceKnot.TwistSpun.IsPlane.isBelow_iff_planeBelow`: the order of the heights;
* `SurfaceKnot.TwistSpun.IsPlane.sideShift_eq_planeSide`: the colours;
* `SurfaceKnot.TwistSpun.exists_triple_of_isBelow`: there are no other such planes.
-/

noncomputable section

open Real Set

namespace SurfaceKnot.TwistSpun

/-- Whether the point `i` of a plane is below the point `j`, for whole numbers `N` of half turns
past the three chord angles. -/
def planeBelow (N : Fin 3 → ℤ) (i j : Fin 3) : Bool :=
  decide (i ≠ j) && (decide (j < i) == decide (Even (N (-(i + j)))))

/-- The count that belongs to a negative side, for the sign of orientation given by `pos`. -/
def planeCount (pos : Bool) (N : Fin 3 → ℤ) (i j : Fin 3) : ℤ :=
  if planeBelow N i j = true ∧ pos = decide (j = 1) then 1 else 0

/-- The colours on the negative sides at the three points of a plane; the flag says that the
middle parameter is negative. -/
def planeSide (pos l : Bool) (N : Fin 3 → ℤ) : Fin 3 → ZMod 3 :=
  ![shiftOfTurns true ((N 1 - 1) / 2 - planeCount pos N 0 2) ((N 2 - 1) / 2 - planeCount pos N 0 1),
    shiftOfTurns l ((N 0 - 1) / 2 - planeCount pos N 1 2) (N 2 / 2 - planeCount pos N 1 0),
    shiftOfTurns false (N 0 / 2 - planeCount pos N 2 1) (N 1 / 2 - planeCount pos N 2 0)]

/-- The three parameters of the triple points with cubic `1` (`true`) or `-1` (`false`). -/
def tripleRoots (l : Bool) : Fin 3 → ℝ :=
  if l then ![-cubicRoot 2, -cubicRoot 4, cubicRoot 1]
  else ![-cubicRoot 1, cubicRoot 4, cubicRoot 2]

/-- The angles of the triple points. -/
def tripleAngle (l : Bool) (m : Fin 4) : ℝ := (if l then π / 4 else 3 * π / 4) + (m : ℕ) * π

/-- The half turns past the chord angles at the triple points. -/
def tripleTurns (l : Bool) (m : Fin 4) : Fin 3 → ℤ :=
  if l then ![(m : ℕ) - 1, (m : ℕ), (m : ℕ) + 2] else ![(m : ℕ) - 1, (m : ℕ) + 1, (m : ℕ) + 2]

/-- The positions of the bottom, middle and top point at the triple points. -/
def tripleOrder (l : Bool) (m : Fin 4) : Fin 3 → Fin 3 :=
  if l then (if Even (m : ℕ) then ![1, 2, 0] else ![0, 2, 1])
  else (if Even (m : ℕ) then ![1, 0, 2] else ![2, 0, 1])

theorem planeBelow_tripleOrder : ∀ l m a b,
    planeBelow (tripleTurns l m) (tripleOrder l m a) (tripleOrder l m b) = decide (a < b) := by
  decide +kernel

theorem exists_tripleOrder_eq : ∀ l m i, ∃ a, tripleOrder l m a = i := by decide +kernel

theorem eq_tripleOrder_of_planeBelow : ∀ l m i j k, planeBelow (tripleTurns l m) i j = true →
    planeBelow (tripleTurns l m) j k = true →
    i = tripleOrder l m 0 ∧ j = tripleOrder l m 1 ∧ k = tripleOrder l m 2 := by decide +kernel

theorem isPlane_tripleRoots (l : Bool) : IsPlane (tripleRoots l) := by
  obtain ⟨h1, h2⟩ := cubicRoot_relations
  have h4 := cubicRoot_four_mem
  have h21 := one_lt_cubicRoot_two
  rw [h1] at h2
  cases l
  · exact ⟨by simp [tripleRoots]; linarith [h4.1], by simp [tripleRoots]; linarith [h4.2],
      by simp [tripleRoots]; linarith, by simp [tripleRoots]; rw [h1]; linarith⟩
  · exact ⟨by simp [tripleRoots]; linarith [h4.2], by simp [tripleRoots]; linarith [h4.1],
      by simp [tripleRoots]; linarith, by simp [tripleRoots]; rw [h1]; linarith⟩

theorem cubic_tripleRoots (l : Bool) (i : Fin 3) :
    cubic (tripleRoots l i) = if l then 1 else -1 := by
  cases l <;> fin_cases i <;>
    simp [tripleRoots, cubic_neg, cubic_cubicRoot_one, cubic_cubicRoot_two, cubic_cubicRoot_four]

theorem flag_tripleRoots (l : Bool) : l = decide (tripleRoots l 1 < 0) := by
  have h4 := cubicRoot_four_mem
  cases l <;> simp [tripleRoots, h4.1, h4.1.le]

theorem tripleAngle_sub_chordAngle (l : Bool) (m : Fin 4) (j : Fin 3) :
    tripleAngle l m - chordAngle (tripleRoots l j) = tripleTurns l m j * π := by
  cases l <;> fin_cases j <;>
    simp [tripleAngle, tripleRoots, tripleTurns, chordAngle_neg, chordAngle_cubicRoot_one,
      chordAngle_cubicRoot_two, chordAngle_cubicRoot_four] <;> ring

theorem sin_tripleAngle (l : Bool) (m : Fin 4) :
    sin (tripleAngle l m) = (if l then 1 else -1) * cos (tripleAngle l m) := by
  cases l
  · rw [tripleAngle, sin_add_nat_mul_pi, cos_add_nat_mul_pi]
    simp only [Bool.false_eq_true, if_false]
    rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, cos_pi_sub, sin_pi_div_four,
      cos_pi_div_four]
    ring
  · rw [tripleAngle, sin_add_nat_mul_pi, cos_add_nat_mul_pi]
    simp only [if_true]
    rw [sin_pi_div_four, cos_pi_div_four]
    ring

namespace IsPlane

variable {r : Fin 3 → ℝ} {φ : ℝ} {N : Fin 3 → ℤ}

theorem strictMono (h : IsPlane r) : StrictMono r :=
  Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [h.lt01, h.lt12]

theorem pos_iff_planeBelow (h : IsPlane r) (hN : ∀ j, φ - chordAngle (r j) = N j * π)
    (i j k : Fin 3) (hij : i ≠ j) :
    0 < (r i - r j) * cos (φ - chordAngle (r k)) ↔
      (decide (j < i) == decide (Even (N k))) = true := by
  rw [hN k, cos_int_mul_pi]
  rcases Int.even_or_odd (N k) with hk | hk
  · rw [hk.neg_one_zpow, mul_one, sub_pos, h.strictMono.lt_iff_lt]
    simp [hk]
  · rw [hk.neg_one_zpow, mul_neg_one, neg_sub, sub_pos, h.strictMono.lt_iff_lt]
    simp only [Int.not_even_iff_odd.2 hk, decide_false]
    rcases lt_or_gt_of_ne hij with h' | h' <;> simp [h', h'.not_gt]

/-- The order of the heights in a plane with whole numbers of half turns. -/
theorem isBelow_iff_planeBelow (h : IsPlane r) (hN : ∀ j, φ - chordAngle (r j) = N j * π)
    (i j : Fin 3) : IsBelow φ (r i) (r j) ↔ planeBelow N i j = true := by
  have hsin : ∀ k, sin (φ - chordAngle (r k)) = 0 := fun k => by rw [hN k, sin_int_mul_pi]
  have hinj : ∀ a b, r a = r b ↔ a = b := fun a b => h.strictMono.injective.eq_iff
  have hIcc : r i ∈ Icc (-2 : ℝ) 2 := Ioo_subset_Icc_self (h.mem_Icc i)
  obtain ⟨a0, b0⟩ := h.third_zero
  obtain ⟨a1, b1⟩ := h.third_one
  obtain ⟨a2, b2⟩ := h.third_two
  rw [isBelow_iff, and_iff_right hIcc]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, a0, b0, a1, b1, a2, b2, hsin, hinj,
      Fin.reduceEq, false_and, true_and, or_false, false_or, planeBelow, ne_eq, not_true_eq_false,
      not_false_eq_true, decide_false, decide_true, Bool.false_and, Bool.true_and,
      Bool.false_eq_true] <;>
    rw [h.pos_iff_planeBelow hN _ _ _ (by decide)] <;> rfl

theorem sideCount_eq_planeCount (h : IsPlane r) (hN : ∀ j, φ - chordAngle (r j) = N j * π)
    {ε : ℝ} {pos : Bool} (hε : ε = if pos then 1 else -1) (i j : Fin 3) :
    sideCount ε (φ, r i) (r j) = planeCount pos N i j := by
  have hX : deriv trefoilX (r j) = 3 * r j ^ 2 - 3 :=
    (deriv_trefoil_eq (abs_le.2 ⟨(h.mem_Icc j).1.le, (h.mem_Icc j).2.le⟩)).1
  have hs : ε * deriv trefoilX (r j) < 0 ↔ pos = decide (j = 1) := by
    rw [hX, hε]
    have h0 := h.mem_zero; have h1 := h.mem_one; have h2 := h.mem_two
    have s0 : 0 < 3 * r 0 ^ 2 - 3 := by nlinarith [h0.1, h0.2]
    have s1 : 3 * r 1 ^ 2 - 3 < 0 := by nlinarith [h1.1, h1.2]
    have s2 : 0 < 3 * r 2 ^ 2 - 3 := by nlinarith [h2.1, h2.2]
    have key : ∀ {x : ℝ} {b : Bool}, 0 < x ∧ b = false ∨ x < 0 ∧ b = true →
        ((if pos then (1 : ℝ) else -1) * x < 0 ↔ pos = b) := by
      rintro x b (⟨hx, rfl⟩ | ⟨hx, rfl⟩) <;> cases pos <;> simp [hx, hx.le]
    fin_cases j <;> apply key
    exacts [Or.inl ⟨s0, rfl⟩, Or.inr ⟨s1, rfl⟩, Or.inl ⟨s2, rfl⟩]
  simp only [sideCount, planeCount, h.isBelow_iff_planeBelow hN, hs]

/-- The colours next to the points of a plane with whole numbers of half turns. -/
theorem sideShift_eq_planeSide (h : IsPlane r) (hN : ∀ j, φ - chordAngle (r j) = N j * π)
    {ε : ℝ} {pos l : Bool} (hε : ε = if pos then 1 else -1) (hl : l = decide (r 1 < 0))
    (i : Fin 3) : sideShift ε (φ, r i) = planeSide pos l N i := by
  have hH : ∀ j, halfTurns φ r j = N j := fun j => by
    rw [halfTurns, hN j, mul_div_cancel_right₀ _ pi_ne_zero, Int.floor_intCast]
  obtain ⟨⟨p0, q0⟩, ⟨p1, q1⟩, p2, q2⟩ := h.turns_eq φ
  obtain ⟨a0, b0⟩ := h.third_zero
  obtain ⟨a1, b1⟩ := h.third_one
  obtain ⟨a2, b2⟩ := h.third_two
  rw [sideShift, if_pos (h.mem_Icc i)]
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta]
  · rw [p0, q0, a0, b0, h.sideCount_eq_planeCount hN hε, h.sideCount_eq_planeCount hN hε, hH, hH,
      decide_eq_true (show r 0 < 0 by linarith [h.mem_zero.2])]
    rfl
  · rw [p1, q1, a1, b1, h.sideCount_eq_planeCount hN hε, h.sideCount_eq_planeCount hN hε, hH, hH,
      ← hl]
    rfl
  · rw [p2, q2, a2, b2, h.sideCount_eq_planeCount hN hε, h.sideCount_eq_planeCount hN hε, hH, hH,
      decide_eq_false (show ¬ r 2 < 0 by linarith [h.mem_two.1])]
    rfl

/-- The parameters with the cubic of a plane are the three of the plane. -/
theorem exists_eq (h : IsPlane r) {u : ℝ} (hu : cubic u = cubic (r 1)) : ∃ i, u = r i := by
  by_cases he : u = r 1
  · exact ⟨1, he⟩
  · rcases (eq_third he hu).2 with rfl | rfl
    · exact ⟨0, h.third_one.1⟩
    · exact ⟨2, h.third_one.2⟩

end IsPlane

theorem exists_mem_tripleRoots {u : ℝ} {l : Bool} (hu : cubic u = if l then 1 else -1) :
    ∃ i, u = tripleRoots l i :=
  (isPlane_tripleRoots l).exists_eq (hu.trans (cubic_tripleRoots l 1).symm)

/-- The planes with three points over one another are the eight, up to turns of `4π`. -/
theorem exists_triple_of_isBelow {φ t w v : ℝ} (htw : IsBelow φ t w) (hwv : IsBelow φ w v) :
    ∃ l m, ∃ k : ℤ, φ = tripleAngle l m + k * (4 * π) ∧
      t = tripleRoots l (tripleOrder l m 0) ∧ w = tripleRoots l (tripleOrder l m 1) ∧
      v = tripleRoots l (tripleOrder l m 2) := by
  have hzw := htw.2.2
  have hzv := hwv.2.2
  obtain ⟨-, -, -, -, cw, cv, hC, hφ⟩ := triple_condition (φ := φ)
    (fun e => lt_irrefl _ (e ▸ hzw)) (fun e : t = v => by rw [e] at hzw; linarith)
    (fun e => lt_irrefl _ (e ▸ hzv)) htw.1 (htw.1.trans hwv.1) htw.2.1 (htw.2.1.trans hwv.2.1)
  obtain ⟨l, hl⟩ : ∃ l : Bool, cubic t = if l then 1 else -1 := by
    rcases sq_eq_one_iff.1 hC with e | e
    · exact ⟨true, e⟩
    · exact ⟨false, e⟩
  set a : ℝ := if l then π / 4 else 3 * π / 4 with ha
  have hs : sin (φ - a) = 0 := by
    rw [sin_sub, hφ, hl, ha]
    cases l
    · simp only [Bool.false_eq_true, if_false]
      rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, cos_pi_sub, sin_pi_div_four,
        cos_pi_div_four]
      ring
    · simp only [if_true]
      rw [sin_pi_div_four, cos_pi_div_four]
      ring
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
  obtain ⟨m, k, hmk⟩ : ∃ (m : Fin 4) (k : ℤ), n = (m : ℕ) + 4 * k :=
    ⟨⟨(n % 4).toNat, by omega⟩, n / 4, by simp only; omega⟩
  have hk : φ = tripleAngle l m + k * (4 * π) := by
    have e : φ = a + n * π := by linarith
    rw [e, hmk, tripleAngle, ← ha]
    push_cast
    ring
  obtain ⟨i, rfl⟩ := exists_mem_tripleRoots hl
  obtain ⟨j, rfl⟩ := exists_mem_tripleRoots (cw.trans hl)
  obtain ⟨p, rfl⟩ := exists_mem_tripleRoots (cv.trans hl)
  refine ⟨l, m, k, hk, ?_⟩
  have hper : ∀ {x y}, IsBelow φ x y → IsBelow (tripleAngle l m) x y := by
    intro x y hb
    rw [hk] at hb
    exact ⟨hb.1, by
      rw [← (turned_add_period _ x k).1, ← (turned_add_period _ y k).1]; exact hb.2.1, by
      rw [← (turned_add_period _ x k).2, ← (turned_add_period _ y k).2]; exact hb.2.2⟩
  have hP := isPlane_tripleRoots l
  have hN := tripleAngle_sub_chordAngle l m
  obtain ⟨rfl, rfl, rfl⟩ := eq_tripleOrder_of_planeBelow l m i j p
    ((hP.isBelow_iff_planeBelow hN i j).1 (hper htw))
    ((hP.isBelow_iff_planeBelow hN j p).1 (hper hwv))
  exact ⟨rfl, rfl, rfl⟩

/-- The sign of the product of the differences of the parameters, taken from the top down. -/
theorem tripleDiff_sign (l : Bool) (m : Fin 4) :
    (Even (m : ℕ) → (if l then (1 : ℝ) else -1) *
      ((tripleRoots l (tripleOrder l m 1) - tripleRoots l (tripleOrder l m 2)) *
        (tripleRoots l (tripleOrder l m 0) - tripleRoots l (tripleOrder l m 2)) *
        (tripleRoots l (tripleOrder l m 0) - tripleRoots l (tripleOrder l m 1))) < 0) ∧
    (¬ Even (m : ℕ) → 0 < (if l then (1 : ℝ) else -1) *
      ((tripleRoots l (tripleOrder l m 1) - tripleRoots l (tripleOrder l m 2)) *
        (tripleRoots l (tripleOrder l m 0) - tripleRoots l (tripleOrder l m 2)) *
        (tripleRoots l (tripleOrder l m 0) - tripleRoots l (tripleOrder l m 1)))) := by
  have hP := isPlane_tripleRoots l
  generalize hr : tripleRoots l = r at hP
  have h := mul_pos (mul_pos (sub_pos.2 hP.lt01) (sub_pos.2 hP.lt12))
    (sub_pos.2 (hP.lt01.trans hP.lt12))
  constructor <;> intro he <;> cases l <;>
    simp only [tripleOrder, he, if_true, if_false, Bool.false_eq_true, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul] <;>
    linarith

end SurfaceKnot.TwistSpun
