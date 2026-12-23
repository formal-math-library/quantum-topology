/-
Pulling in the four arms of the standard pictures.
-/
import Canon.Lemmas.SharedLemmasB.SkeinPictures.Crossing

/-!
# The arms of the standard pictures

The standard crossing and its smoothings have the same four arms, bands of half-width `1 / 4` along
the two axes.  One move inside the standard ball, which preserves the three pictures, pulls these
arms towards the origin and takes the cross-sections at distance `11 / 4` to the slanted ones in the
planes `y - x = ± 2`, where the faces of the cube of the ribbons lie.

## Main results

* `SharedLemmasB.SkeinPictures.exists_arms_move`: the move.
-/

open Set Skein

noncomputable section

namespace SharedLemmasB.SkeinPictures

/-- The distance by which the point at `(x, y)` is pulled in along the first axis. -/
def armShift (x y : ℝ) : ℝ :=
  max 0 (min 1 (17 - 64 * |y|)) * min (3 / 4 - max (-(1 / 4)) (min (1 / 4) y))
    (min (16 / 17 * max 0 (x - 27 / 16)) (4 * max 0 (3 - x)))

theorem width_mem (y : ℝ) : 3 / 4 - max (-(1 / 4)) (min (1 / 4) y) ∈ Icc (1 / 2 : ℝ) 1 :=
  ⟨by linarith [max_le (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4) (min_le_left (1 / 4) y)],
    by linarith [le_max_left (-(1 / 4 : ℝ)) (min (1 / 4) y)]⟩

theorem armShift_nonneg (x y : ℝ) : 0 ≤ armShift x y :=
  mul_nonneg (le_max_left _ _) (le_min (by linarith [(width_mem y).1]) (le_min (by positivity)
    (by positivity)))

theorem armShift_le (x y : ℝ) :
    armShift x y ≤ min (16 / 17 * max 0 (x - 27 / 16)) (4 * max 0 (3 - x)) :=
  (mul_le_of_le_one_left (le_min (by linarith [(width_mem y).1]) (le_min (by positivity)
    (by positivity))) (max_le zero_le_one (min_le_left _ _))).trans (min_le_right _ _)

theorem armShift_eq_zero {x y : ℝ} (h : x ≤ 27 / 16 ∨ 3 ≤ x ∨ 17 / 64 ≤ |y|) :
    armShift x y = 0 := by
  rcases h with h | h | h
  · refine le_antisymm ((armShift_le x y).trans ((min_le_left _ _).trans ?_)) (armShift_nonneg x y)
    rw [max_eq_left (by linarith), mul_zero]
  · refine le_antisymm ((armShift_le x y).trans ((min_le_right _ _).trans ?_)) (armShift_nonneg x y)
    rw [max_eq_left (by linarith), mul_zero]
  · rw [armShift, max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul]

theorem armShift_sub_le (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    armShift x y - 16 / 17 * t ≤ armShift (x - t) y := by
  have h1 : max 0 (x - 27 / 16) - t ≤ max 0 (x - t - 27 / 16) :=
    sub_le_iff_le_add.2 (max_le (by positivity) (by linarith [le_max_right 0 (x - t - 27 / 16)]))
  have h2 : max 0 (3 - x) ≤ max 0 (3 - (x - t)) := max_le_max le_rfl (by linarith)
  have h3 : min (3 / 4 - max (-(1 / 4)) (min (1 / 4) y))
      (min (16 / 17 * max 0 (x - 27 / 16)) (4 * max 0 (3 - x))) - 16 / 17 * t ≤
      min (3 / 4 - max (-(1 / 4)) (min (1 / 4) y))
      (min (16 / 17 * max 0 (x - t - 27 / 16)) (4 * max 0 (3 - (x - t)))) := by
    rw [sub_le_iff_le_add, ← min_add_add_right, ← min_add_add_right]
    exact min_le_min (by linarith) (min_le_min (by linarith) (by linarith))
  have h4 : max 0 (min 1 (17 - 64 * |y|)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h5 := mul_le_mul_of_nonneg_left h3 (le_max_left 0 (min 1 (17 - 64 * |y|)))
  rw [armShift, armShift]
  nlinarith

/-- The amount on the band. -/
theorem armShift_of_mem {x y : ℝ} (h : |y| ≤ 1 / 4) : armShift x y =
    min (3 / 4 - y) (min (16 / 17 * max 0 (x - 27 / 16)) (4 * max 0 (3 - x))) := by
  have h1 := abs_le.1 h
  rw [armShift, min_eq_left (by linarith : (1 : ℝ) ≤ 17 - 64 * |y|), max_eq_right zero_le_one,
    one_mul, min_eq_right h1.2, max_eq_right h1.1]

/-- The points of the band inside the cross-section at `11 / 4` stay inside its image. -/
theorem sub_armShift_le_iff {x y : ℝ} (h : |y| ≤ 1 / 4) :
    x - armShift x y ≤ 2 + y ↔ x ≤ 11 / 4 := by
  have h1 := (abs_le.1 h).1
  rw [armShift_of_mem h]
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · linarith [min_le_left (3 / 4 - y) (min (16 / 17 * max 0 (x - 27 / 16)) (4 * max 0 (3 - x)))]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_min (by linarith) (le_min ?_ (by linarith [le_max_right 0 (3 - x)]))
    rcases le_total x (27 / 16) with h3 | h3
    · linarith [le_max_left 0 (x - 27 / 16)]
    · linarith [le_max_right 0 (x - 27 / 16)]

/-- The direction towards the origin. -/
def inward : EuclideanSpace ℝ (Fin 3) := !₂[-1, 0, 0]

theorem add_inward (p : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    p + a • inward = !₂[p 0 - a, p 1, p 2] := by
  ext k
  fin_cases k <;> simp [inward]
  ring

/-- The amount by which the points are pulled in. -/
def armPush (p : EuclideanSpace ℝ (Fin 3)) : ℝ := tent (p 2) * armShift (p 0) (p 1)

theorem continuous_armPush : Continuous armPush := by
  unfold armPush armShift tent
  fun_prop

/-- Pulling in one arm. -/
theorem isMoveIn_armPush : IsMoveIn standardBall fun p => p + armPush p • inward := by
  refine isMoveIn_push isCompact_ball continuous_armPush (fun p hp => ?_) fun p t ht => ?_
  · by_contra h
    have hne := mul_ne_zero_iff.1 h
    have h2 : |p 2| < 1 := by
      by_contra hv
      exact hne.1 (max_eq_left (by linarith))
    have h3 := not_imp_not.2 (armShift_eq_zero (x := p 0) (y := p 1)) hne.2
    push Not at h3
    exact hp (mem_interior_ball (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith) (by linarith))
  · rw [add_inward]
    change _ < tent (p 2) * armShift (p 0 - t) (p 1)
    rw [armPush]
    have h1 := tent_mem (p 2)
    have h4 := mul_le_mul_of_nonneg_left (armShift_sub_le (p 0) (p 1) ht.le) h1.1
    nlinarith [h1.2]

/-- The upper band of the standard crossing. -/
def overBand : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 1| ≤ 1 / 4 ∧ p 2 = hill (p 0)}

/-- The lower band of the standard crossing. -/
def underBand : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 0| ≤ 1 / 4 ∧ p 2 = -hill (p 1)}

/-- On the first arm the pictures are the band of half-width `1 / 4` or empty. -/
theorem mem_pictures_iff {p : EuclideanSpace ℝ (Fin 3)} (h0 : 27 / 16 ≤ p 0)
    (h1 : |p 1| ≤ 17 / 64) :
    (p ∈ overBand ↔ |p 1| ≤ 1 / 4 ∧ p 2 = 0) ∧ p ∉ underBand ∧
    (p ∈ zeroSmoothing ↔ |p 1| ≤ 1 / 4 ∧ p 2 = 0) ∧
    (p ∈ inftySmoothing ↔ |p 1| ≤ 1 / 4 ∧ p 2 = 0) := by
  have h2 := abs_le.1 h1
  have h3 : |p 0| = p 0 := abs_of_nonneg (by linarith)
  have h4 : smoothAbs (p 0 + p 1) = p 0 + p 1 := by
    rw [smoothAbs_eq_abs (by nlinarith), abs_of_nonneg (by linarith)]
  have h5 : smoothAbs (p 1 - p 0) = p 0 - p 1 := by
    rw [smoothAbs_eq_abs (by nlinarith), abs_of_nonpos (by linarith), neg_sub]
  have h6 : |p 1 - p 0| = p 0 - p 1 := by rw [abs_of_nonpos (by linarith), neg_sub]
  have h7 : |p 0 + p 1| = p 0 + p 1 := abs_of_nonneg (by linarith)
  have h8 : |2 * p 1| ≤ 1 / 2 ↔ |p 1| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    constructor <;> intro <;> linarith
  refine ⟨?_, fun h => ?_, ?_, ?_⟩
  · change |p 1| ≤ 1 / 4 ∧ p 2 = hill (p 0) ↔ _
    rw [hill_of_one_le (by linarith)]
  · linarith [h.1]
  · change p 2 = 0 ∧ |(|p 1 - p 0|) - smoothAbs (p 0 + p 1)| ≤ 1 / 2 ↔ _
    rw [h4, h6, ← h8, ← abs_neg, and_comm]
    ring_nf
  · change p 2 = 0 ∧ |(|p 0 + p 1|) - smoothAbs (p 1 - p 0)| ≤ 1 / 2 ↔ _
    rw [h5, h7, ← h8, and_comm]
    ring_nf

/-- Pulling in one arm preserves the pictures. -/
theorem armPush_mem_iff (p : EuclideanSpace ℝ (Fin 3)) :
    (p + armPush p • inward ∈ overBand ↔ p ∈ overBand) ∧
    (p + armPush p • inward ∈ underBand ↔ p ∈ underBand) ∧
    (p + armPush p • inward ∈ zeroSmoothing ↔ p ∈ zeroSmoothing) ∧
    (p + armPush p • inward ∈ inftySmoothing ↔ p ∈ inftySmoothing) := by
  by_cases h0 : armPush p = 0
  · simp [h0]
  have h1 := not_imp_not.2 (armShift_eq_zero (x := p 0) (y := p 1)) (mul_ne_zero_iff.1 h0).2
  push Not at h1
  have h2 : armPush p ≤ 16 / 17 * (p 0 - 27 / 16) := by
    refine (mul_le_of_le_one_left (armShift_nonneg _ _) (tent_mem _).2).trans
      ((armShift_le _ _).trans ((min_le_left _ _).trans_eq ?_))
    rw [max_eq_right (by linarith)]
  obtain ⟨a1, a2, a3, a4⟩ := mem_pictures_iff h1.1.le h1.2.2.le
  obtain ⟨b1, b2, b3, b4⟩ := mem_pictures_iff (p := !₂[p 0 - armPush p, p 1, p 2])
    (by simp only [Matrix.cons_val]; linarith) h1.2.2.le
  rw [add_inward]
  exact ⟨b1.trans a1.symm, iff_of_false b2 a2, b3.trans a3.symm, b4.trans a4.symm⟩

/-! ### The symmetries of the pictures -/

theorem turn_mem_overBand {p : EuclideanSpace ℝ (Fin 3)} : turn p ∈ overBand ↔ p ∈ overBand := by
  change |-p 1| ≤ 1 / 4 ∧ p 2 = hill (-p 0) ↔ _
  rw [abs_neg, hill_neg]
  rfl

theorem turn_mem_underBand {p : EuclideanSpace ℝ (Fin 3)} :
    turn p ∈ underBand ↔ p ∈ underBand := by
  change |-p 0| ≤ 1 / 4 ∧ p 2 = -hill (-p 1) ↔ _
  rw [abs_neg, hill_neg]
  rfl

theorem turn_mem_zeroSmoothing {p : EuclideanSpace ℝ (Fin 3)} :
    turn p ∈ zeroSmoothing ↔ p ∈ zeroSmoothing := by
  change p 2 = 0 ∧ |(|(turn p) 1 - (turn p) 0|) - smoothAbs ((turn p) 0 + (turn p) 1)| ≤ 1 / 2 ↔ _
  rw [turn_add, turn_sub, abs_neg, smoothAbs_neg]
  rfl

theorem turn_mem_inftySmoothing {p : EuclideanSpace ℝ (Fin 3)} :
    turn p ∈ inftySmoothing ↔ p ∈ inftySmoothing := by
  change p 2 = 0 ∧ |(|(turn p) 0 + (turn p) 1|) - smoothAbs ((turn p) 1 - (turn p) 0)| ≤ 1 / 2 ↔ _
  rw [turn_add, turn_sub, abs_neg, smoothAbs_neg]
  rfl

theorem swap_mem_overBand {p : EuclideanSpace ℝ (Fin 3)} : swap p ∈ overBand ↔ p ∈ underBand := by
  change |p 0| ≤ 1 / 4 ∧ -p 2 = hill (p 1) ↔ _
  rw [neg_eq_iff_eq_neg]
  rfl

theorem swap_mem_underBand {p : EuclideanSpace ℝ (Fin 3)} : swap p ∈ underBand ↔ p ∈ overBand := by
  change |p 1| ≤ 1 / 4 ∧ -p 2 = -hill (p 0) ↔ _
  rw [neg_inj]
  rfl

theorem swap_mem_zeroSmoothing {p : EuclideanSpace ℝ (Fin 3)} :
    swap p ∈ zeroSmoothing ↔ p ∈ zeroSmoothing := by
  change -p 2 = 0 ∧ |(|(swap p) 1 - (swap p) 0|) - smoothAbs ((swap p) 0 + (swap p) 1)| ≤ 1 / 2 ↔ _
  rw [swap_add, swap_sub, abs_neg, neg_eq_zero]
  rfl

theorem swap_mem_inftySmoothing {p : EuclideanSpace ℝ (Fin 3)} :
    swap p ∈ inftySmoothing ↔ p ∈ inftySmoothing := by
  change -p 2 = 0 ∧ |(|(swap p) 0 + (swap p) 1|) - smoothAbs ((swap p) 1 - (swap p) 0)| ≤ 1 / 2 ↔ _
  rw [swap_add, swap_sub, smoothAbs_neg, neg_eq_zero]
  rfl

/-! ### The four arms together -/

/-- The image of the cross-section at `11 / 4`. -/
theorem armPush_section {y : ℝ} (h : |y| ≤ 1 / 4) : armPush !₂[11 / 4, y, 0] = 3 / 4 - y := by
  have h1 := (abs_le.1 h).1
  change tent 0 * armShift (11 / 4) y = _
  rw [armShift_of_mem h, show tent 0 = 1 by simp [tent], one_mul,
    max_eq_right (by norm_num), max_eq_right (by norm_num)]
  norm_num
  linarith

/-- **Pulling in the arms**: a move that preserves the bands of the standard crossing and its two
smoothings, and takes the cross-sections of the arms at distance `11 / 4` to slanted ones. -/
theorem exists_arms_move : ∃ f, IsMoveIn standardBall f ∧
    (∀ p, (f p ∈ overBand ↔ p ∈ overBand) ∧ (f p ∈ underBand ↔ p ∈ underBand) ∧
      (f p ∈ zeroSmoothing ↔ p ∈ zeroSmoothing) ∧ (f p ∈ inftySmoothing ↔ p ∈ inftySmoothing)) ∧
    (∀ p ∈ overBand, |(f p) 1 - (f p) 0| ≤ 2 ↔ |p 0| ≤ 11 / 4) ∧
    (∀ p ∈ underBand, |(f p) 1 - (f p) 0| ≤ 2 ↔ |p 1| ≤ 11 / 4) ∧
    ∀ e y : ℝ, |e| = 1 → |y| ≤ 1 / 4 → f !₂[e * (11 / 4), y, 0] = !₂[e * 2 + y, y, 0] ∧
      f !₂[y, e * (11 / 4), 0] = !₂[y, e * 2 + y, 0] := by
  obtain ⟨g, hg, hg0, hgc⟩ := isMoveIn_armPush.exists_double (e := turn) (c := fun p => p 0)
    turn_turn turn_preimage_ball (fun p => rfl) fun p hp => by
      rw [armPush, armShift_eq_zero (.inl (by linarith)), mul_zero, zero_smul, add_zero]
  have hgfix : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0| ≤ 27 / 16 ∨ 17 / 64 ≤ |p 1| → g p = p := by
    have h1 : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0| ≤ 27 / 16 ∨ 17 / 64 ≤ |p 1| → 0 ≤ p 0 →
        g p = p := fun p hp h => by
      rw [hg0 p h, armPush, armShift_eq_zero, mul_zero, zero_smul, add_zero]
      exact hp.imp (le_abs_self _).trans .inr
    intro p hp
    rcases le_total 0 (p 0) with h | h
    · exact h1 p hp h
    · rw [← turn_turn p, hgc, h1 (turn p) (by simpa using hp) (by simpa using h)]
  have hgO : ∀ p ∈ overBand, |(g p) 1 - (g p) 0| ≤ 2 ↔ |p 0| ≤ 11 / 4 := by
    have h1 : ∀ p ∈ overBand, 0 ≤ p 0 →
        (|(p + armPush p • inward) 1 - (p + armPush p • inward) 0| ≤ 2 ↔ |p 0| ≤ 11 / 4) := by
      intro p hp h
      have h1 := abs_le.1 hp.1
      rw [add_inward, abs_of_nonneg h]
      change |p 1 - (p 0 - armPush p)| ≤ 2 ↔ _
      rcases le_or_gt (p 0) (27 / 16) with h2 | h2
      · rw [armPush, armShift_eq_zero (.inl h2), mul_zero, sub_zero]
        exact iff_of_true (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
      · have h3 := (armShift_le (p 0) (p 1)).trans (min_le_left _ _)
        rw [max_eq_right (by linarith)] at h3
        rw [armPush, hp.2, hill_of_one_le (by rw [abs_of_nonneg h]; linarith),
          show tent 0 = 1 by simp [tent], one_mul, ← sub_armShift_le_iff hp.1, abs_le]
        exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩
    exact fun p hp => mem_iff_of_comm turn_turn (fun p => rfl) hg0 hgc (S := overBand)
      (T := {p | |p 1 - p 0| ≤ 2}) (U := {p | |p 0| ≤ 11 / 4}) h1 (fun p hp h => by
        change |(turn _) 1 - (turn _) 0| ≤ 2 ↔ |-p 0| ≤ 11 / 4
        rw [turn_sub, abs_neg, abs_neg, h1 p (turn_mem_overBand.1 hp) h]) hp
  have hc : ∀ p : EuclideanSpace ℝ (Fin 3), |(swap p) 0| - |(swap p) 1| = -(|p 0| - |p 1|) :=
    fun p => (neg_sub _ _).symm
  obtain ⟨f, hf, hf0, hfc⟩ := hg.exists_double (e := swap) (c := fun p => |p 0| - |p 1|)
    swap_swap swap_preimage_ball hc fun p hp => hgfix p <| by
      rcases le_total |p 1| (17 / 64) with h | h
      · exact .inl (by linarith)
      · exact .inr h
  have hgU : ∀ p ∈ underBand, 0 ≤ |p 0| - |p 1| →
      |(g p) 1 - (g p) 0| ≤ 2 ∧ |p 1| ≤ 11 / 4 := fun p hp h => by
    have h1 := hp.1
    rw [hgfix p (.inl (by linarith))]
    exact ⟨(abs_sub _ _).trans (by linarith), by linarith⟩
  refine ⟨f, hf, fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun e y he hy => ?_⟩
  · have key : ∀ {X : Set (EuclideanSpace ℝ (Fin 3))}, (∀ p, turn p ∈ X ↔ p ∈ X) →
        (∀ p, p + armPush p • inward ∈ X ↔ p ∈ X) → ∀ p, g p ∈ X ↔ p ∈ X := fun h1 h2 p =>
      mem_iff_of_comm turn_turn (fun p => rfl) hg0 hgc (S := univ) (fun p _ _ => h2 p)
        (fun p _ _ => by rw [h1, h1, h2]) (mem_univ p)
    have g1 := key (fun p => turn_mem_overBand) fun p => (armPush_mem_iff p).1
    have g2 := key (fun p => turn_mem_underBand) fun p => (armPush_mem_iff p).2.1
    have g3 := key (fun p => turn_mem_zeroSmoothing) fun p => (armPush_mem_iff p).2.2.1
    have g4 := key (fun p => turn_mem_inftySmoothing) fun p => (armPush_mem_iff p).2.2.2
    have key' : ∀ {X Y : Set (EuclideanSpace ℝ (Fin 3))}, (∀ p, swap p ∈ X ↔ p ∈ Y) →
        (∀ p, g p ∈ X ↔ p ∈ X) → (∀ p, g p ∈ Y ↔ p ∈ Y) → (f p ∈ X ↔ p ∈ X) := fun h1 h2 h3 =>
      mem_iff_of_comm swap_swap hc hf0 hfc (S := univ) (fun p _ _ => h2 p)
        (fun p _ _ => by rw [h1, h1, h3]) (mem_univ p)
    exact ⟨key' (fun p => swap_mem_overBand) g1 g2, key' (fun p => swap_mem_underBand) g2 g1,
      key' (fun p => swap_mem_zeroSmoothing) g3 g3, key' (fun p => swap_mem_inftySmoothing) g4 g4⟩
  · refine mem_iff_of_comm swap_swap hc hf0 hfc (S := overBand) (T := {p | |p 1 - p 0| ≤ 2})
      (U := {p | |p 0| ≤ 11 / 4}) (fun p hp _ => hgO p hp) (fun p hp h => ?_) hp
    obtain ⟨h1, h2⟩ := hgU p (swap_mem_overBand.1 hp) h
    change |(swap (g p)) 1 - (swap (g p)) 0| ≤ 2 ↔ |p 1| ≤ 11 / 4
    rw [swap_sub, abs_neg]
    exact iff_of_true h1 h2
  · refine mem_iff_of_comm swap_swap hc hf0 hfc (S := underBand) (T := {p | |p 1 - p 0| ≤ 2})
      (U := {p | |p 1| ≤ 11 / 4}) (fun p hp h => ?_) (fun p hp h => ?_) hp
    · exact iff_of_true (hgU p hp h).1 (hgU p hp h).2
    · change |(swap (g p)) 1 - (swap (g p)) 0| ≤ 2 ↔ |p 0| ≤ 11 / 4
      rw [swap_sub, abs_neg]
      exact hgO p (swap_mem_underBand.1 hp)
  · have h1 : g !₂[e * (11 / 4), y, 0] = !₂[e * 2 + y, y, 0] := by
      rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
      · rw [one_mul, one_mul, hg0 _ (by norm_num), armPush_section hy, add_inward]
        ext k
        fin_cases k <;> simp
        ring
      · have h2 : (!₂[-1 * (11 / 4), y, 0] : EuclideanSpace ℝ (Fin 3)) =
            turn !₂[11 / 4, -y, 0] := by simp
        rw [h2, hgc, hg0 _ (by norm_num), armPush_section (by rwa [abs_neg]), add_inward]
        ext k
        fin_cases k <;> simp
        ring
    have h2 : f !₂[e * (11 / 4), y, 0] = !₂[e * 2 + y, y, 0] := by
      rw [hf0 _ ?_, h1]
      change 0 ≤ |e * (11 / 4)| - |y|
      rw [abs_mul, he]
      norm_num
      linarith
    have h3 : (!₂[y, e * (11 / 4), 0] : EuclideanSpace ℝ (Fin 3)) =
        swap !₂[e * (11 / 4), y, 0] := by simp
    exact ⟨h2, by rw [h3, hfc, h2]; simp⟩

end SharedLemmasB.SkeinPictures

end
