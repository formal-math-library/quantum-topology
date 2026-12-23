/-
The standard smoothing with two caps moved onto the caps with corners.
-/
import Canon.Lemmas.SharedLemmasB.SkeinPictures.Crossing

/-!
# The `0`-smoothing of the smooth pictures and the caps of the ribbons

In the plane of the `0`-smoothing let `s = x + y` and `q = y - x`.  The smoothing consists of the
points with `| |q| - smoothAbs s | ≤ 1 / 2`.  A move along the lines of constant `s` takes it to two
caps with one corner each, and a move along diagonal lines then gives each cap two corners: the
points with `| max (2 - |q|) (|s| / 2) - max 1 (|q| / 2) | ≤ 1 / 4`.

## Main results

* `SharedLemmasB.SkeinPictures.exists_cap_move`, `SharedLemmasB.SkeinPictures.exists_corner_move`
* `SharedLemmasB.SkeinPictures.exists_zero_move`: the two moves together.
-/

open Set Skein

noncomputable section

namespace SharedLemmasB.SkeinPictures

/-! ### One corner -/

/-- Half the height of the rounded absolute value over the absolute value. -/
def bend (s : ℝ) : ℝ := (smoothAbs s - |s|) / 2

theorem bend_mem (s : ℝ) : bend s ∈ Icc (0 : ℝ) (1 / 2) := by
  have h1 := abs_le_smoothAbs s
  have h2 := smoothAbs_le s
  rw [bend]
  exact ⟨by linarith, by linarith⟩

theorem bend_eq_zero {s : ℝ} (h : 3 / 2 ≤ |s|) : bend s = 0 := by
  rw [bend, smoothAbs_eq_abs_of_le h, sub_self, zero_div]

theorem smoothAbs_eq_add_bend (s : ℝ) : smoothAbs s = |s| + 2 * bend s := by
  rw [bend]
  ring

/-- The cut-off that is `1` for `|s| ≤ 5 / 2` and vanishes for `4 ≤ |s|`. -/
def fade (s : ℝ) : ℝ := max 0 (min 1 (8 / 3 - 2 / 3 * |s|))

theorem fade_mem (s : ℝ) : fade s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The change of `q` at the point with the values `q` and `s`. -/
def capShift (q s : ℝ) : ℝ :=
  min (2 * max q 0) (max (1 - q / 2 - bend s) (max (-2 * bend s) (-max 0 (4 - q))))

theorem capShift_of_nonpos {q : ℝ} (h : q ≤ 0) (s : ℝ) : capShift q s = 0 := by
  rw [capShift, max_eq_right h, mul_zero]
  exact min_eq_left (le_max_of_le_left (by linarith [(bend_mem s).2]))

theorem capShift_sub_le (q s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    capShift q s - t / 2 ≤ capShift (q + t) s := by
  refine le_min ?_ ?_
  · have h1 := min_le_left (2 * max q 0)
      (max (1 - q / 2 - bend s) (max (-2 * bend s) (-max 0 (4 - q))))
    have h2 : max q 0 ≤ max (q + t) 0 := max_le_max (by linarith) le_rfl
    rw [capShift]
    linarith
  · rw [sub_le_iff_le_add]
    refine (min_le_right _ _).trans (max_le ?_ (max_le ?_ ?_))
    · linarith [le_max_left (1 - (q + t) / 2 - bend s) (max (-2 * bend s) (-max 0 (4 - (q + t))))]
    · linarith [(le_max_left (-2 * bend s) (-max 0 (4 - (q + t)))).trans
        (le_max_right (1 - (q + t) / 2 - bend s) _)]
    · have h : max 0 (4 - (q + t)) ≤ max 0 (4 - q) := max_le_max le_rfl (by linarith)
      linarith [(le_max_right (-2 * bend s) (-max 0 (4 - (q + t)))).trans
        (le_max_right (1 - (q + t) / 2 - bend s) _)]

/-- Far from the corner nothing is changed. -/
theorem capShift_eq_zero {q s : ℝ} (hq : 2 ≤ q) (hs : 3 / 2 ≤ |s|) : capShift q s = 0 := by
  have e : max (1 - q / 2 - bend s) (max (-2 * bend s) (-max 0 (4 - q))) = 0 := by
    rw [bend_eq_zero hs, mul_zero]
    exact le_antisymm (max_le (by linarith) (max_le le_rfl (neg_nonpos.2 (le_max_left _ _))))
      (le_max_of_le_right (le_max_left _ _))
  rw [capShift, e]
  exact min_eq_right (by positivity)

/-- Far from the origin nothing is changed. -/
theorem capShift_of_four_le {q : ℝ} (h : 4 ≤ q) (s : ℝ) : capShift q s = 0 := by
  have h1 := (bend_mem s).1
  have e : max (1 - q / 2 - bend s) (max (-2 * bend s) (-max 0 (4 - q))) = 0 := by
    rw [max_eq_left (by linarith : 4 - q ≤ 0), neg_zero]
    exact le_antisymm (max_le (by linarith) (max_le (by linarith) le_rfl))
      (le_max_of_le_right (le_max_right _ _))
  rw [capShift, e]
  exact min_eq_right (by positivity)

/-- The change on the smoothing. -/
theorem capShift_of_mem {q s : ℝ} (h : |q - smoothAbs s| ≤ 1 / 2) :
    capShift q s = max (1 - q / 2 - bend s) (-2 * bend s) := by
  have h1 := abs_le.1 h
  have h2 := one_le_smoothAbs s
  obtain ⟨h3, h3'⟩ := bend_mem s
  have h4 : -max 0 (4 - q) ≤ -2 * bend s := by
    rcases le_total (3 / 2) |s| with hs | hs
    · rw [bend_eq_zero hs, mul_zero]
      exact neg_nonpos.2 (le_max_left _ _)
    · have := smoothAbs_le s
      linarith [le_max_right 0 (4 - q)]
  rw [capShift, max_eq_left h4, max_eq_left (by linarith : 0 ≤ q)]
  exact min_eq_right (max_le (by linarith) (by linarith))

/-- The direction of growing `q`. -/
def across : EuclideanSpace ℝ (Fin 3) := !₂[-1 / 2, 1 / 2, 0]

/-- The amount by which the points are pushed in this direction. -/
def capPush (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  tent (p 2) * fade (p 0 + p 1) * capShift (p 1 - p 0) (p 0 + p 1)

theorem continuous_capPush : Continuous capPush := by
  have hh : Continuous smoothAbs := contDiff_smoothAbs.continuous
  unfold capPush capShift fade tent bend
  fun_prop

/-- Giving one of the caps a corner. -/
theorem isMoveIn_capPush : IsMoveIn standardBall fun p => p + capPush p • across := by
  refine isMoveIn_push isCompact_ball continuous_capPush (fun p hp => ?_) fun p t ht => ?_
  · by_contra h
    have hne := mul_ne_zero_iff.1 h
    have hne' := mul_ne_zero_iff.1 hne.1
    have h2 : |p 2| < 1 := by
      by_contra hv
      exact hne'.1 (max_eq_left (by linarith))
    have hs : |p 0 + p 1| < 4 := by
      by_contra hv
      exact hne'.2 (max_eq_left ((min_le_right _ _).trans (by linarith)))
    have hq0 : 0 < p 1 - p 0 := by
      by_contra hv
      exact hne.2 (capShift_of_nonpos (by linarith) _)
    have hq1 : p 1 - p 0 < 4 := by
      by_contra hv
      exact hne.2 (capShift_of_four_le (by linarith) _)
    have h3 : |p 0 + p 1| + (p 1 - p 0) < 6 := by
      rcases le_total (3 / 2) |p 0 + p 1| with h | h
      · have : p 1 - p 0 < 2 := by
          by_contra hv
          exact hne.2 (capShift_eq_zero (by linarith) h)
        linarith
      · linarith
    have h4 := le_abs_self (p 0 + p 1)
    have h5 := neg_le_abs (p 0 + p 1)
    exact hp (mem_interior_ball (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith))
  · have e0 : (p + t • across) 0 = p 0 - t / 2 := by simp [across]; ring
    have e1 : (p + t • across) 1 = p 1 + t / 2 := by simp [across]; ring
    have e2 : (p + t • across) 2 = p 2 := by simp [across]
    simp only [capPush, e0, e1, e2]
    rw [show p 1 + t / 2 - (p 0 - t / 2) = p 1 - p 0 + t by ring,
      show p 0 - t / 2 + (p 1 + t / 2) = p 0 + p 1 by ring]
    have h1 := tent_mem (p 2)
    have h2 := fade_mem (p 0 + p 1)
    have h3 : tent (p 2) * fade (p 0 + p 1) ≤ 1 := mul_le_one₀ h1.2 h2.1 h2.2
    have h4 := mul_le_mul_of_nonneg_left (capShift_sub_le (p 1 - p 0) (p 0 + p 1) ht.le)
      (mul_nonneg h1.1 h2.1)
    nlinarith

/-- The amount on the smoothing. -/
theorem capPush_of_mem {p : EuclideanSpace ℝ (Fin 3)} (h2 : p 2 = 0)
    (h : |(p 1 - p 0) - smoothAbs (p 0 + p 1)| ≤ 1 / 2) :
    capPush p = max (1 - (p 1 - p 0) / 2 - bend (p 0 + p 1)) (-2 * bend (p 0 + p 1)) := by
  rw [capPush, h2, show tent 0 = 1 by simp [tent], one_mul]
  rcases le_total |p 0 + p 1| (5 / 2) with hs | hs
  · rw [capShift_of_mem h, fade, min_eq_left (by linarith), max_eq_right zero_le_one, one_mul]
  · have h3 := (abs_le.1 h).1
    have h4 := abs_le_smoothAbs (p 0 + p 1)
    rw [capShift_eq_zero (by linarith) (by linarith), mul_zero, bend_eq_zero (by linarith),
      mul_zero, max_eq_right (by linarith)]

/-- The level of a point of the smoothing after the change. -/
theorem cap_level {q s d : ℝ} (h : |q - smoothAbs s| ≤ 1 / 2)
    (hd : d = max (1 - q / 2 - bend s) (-2 * bend s)) : 0 ≤ q + d ∧
      max (2 - (q + d)) 0 + |s| / 2 - max 1 ((q + d) / 2) = (smoothAbs s - q) / 2 := by
  have h1 := smoothAbs_eq_add_bend s
  have h2 := (abs_le.1 h).1
  have h3 := one_le_smoothAbs s
  have h4 := bend_mem s
  rcases le_total (1 - q / 2 - bend s) (-2 * bend s) with h5 | h5
  · rw [max_eq_right h5] at hd
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left h5] at hd
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    exact ⟨by linarith [h4.2], by linarith⟩

/-- The point of the smoothing that is changed to a given point. -/
theorem cap_level_inv {q s d : ℝ} (h : |max (2 - q) 0 + |s| / 2 - max 1 (q / 2)| ≤ 1 / 4)
    (hd : d = max (2 - q) 0 - 2 * bend s) : 0 ≤ q - d ∧ |q - d - smoothAbs s| ≤ 1 / 2 ∧
      max (1 - (q - d) / 2 - bend s) (-2 * bend s) = d := by
  have h1 := smoothAbs_eq_add_bend s
  have h3 := one_le_smoothAbs s
  have h2 := abs_le.1 h
  rcases le_total 2 q with h5 | h5
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)] at h2
    rw [max_eq_right (by linarith)] at hd
    rw [max_eq_right (by linarith)]
    exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h2
    rw [max_eq_left (by linarith)] at hd
    rw [max_eq_left (by linarith)]
    exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- **The first move of the `0`-smoothing**: each cap gets a corner. -/
theorem exists_cap_move : ∃ f, IsMoveIn standardBall f ∧
    f '' zeroSmoothing = {p | p 2 = 0 ∧ |max (2 - |p 1 - p 0|) 0 + |p 0 + p 1| / 2 -
      max 1 (|p 1 - p 0| / 2)| ≤ 1 / 4} ∧
    ∀ p : EuclideanSpace ℝ (Fin 3), 2 ≤ |p 1 - p 0| → 3 / 2 ≤ |p 0 + p 1| → f p = p := by
  obtain ⟨f, hf, h0, hc⟩ := isMoveIn_capPush.exists_double (e := swap) (c := fun p => p 1 - p 0)
    swap_swap swap_preimage_ball swap_sub fun p hp => by
      rw [capPush, capShift_of_nonpos hp, mul_zero, zero_smul, add_zero]
  have hG : ∀ (p : EuclideanSpace ℝ (Fin 3)) (a : ℝ), p + a • across =
      !₂[p 0 - a / 2, p 1 + a / 2, p 2] := fun p a => by
    ext k
    fin_cases k <;> simp [across] <;> ring
  refine ⟨f, hf, image_eq_of_comm (e := swap) swap_swap hc (C := {p | 0 ≤ p 1 - p 0})
    (fun p hp => ⟨by simp [hp.1], by rw [swap_add, swap_sub, abs_neg]; exact hp.2⟩)
    (fun p hp => ⟨by simp [hp.1], by rw [swap_add, swap_sub, abs_neg]; exact hp.2⟩)
    (fun p => (le_total 0 (p 1 - p 0)).imp id fun h =>
      (neg_nonneg.2 h).trans_eq (swap_sub p).symm) ?_, fun p hp hs => ?_⟩
  · ext p
    constructor
    · rintro ⟨p, ⟨⟨h2, h⟩, h3⟩, rfl⟩
      replace h3 : 0 ≤ p 1 - p 0 := h3
      rw [abs_of_nonneg h3] at h
      obtain ⟨h4, h5⟩ := cap_level h rfl
      rw [← capPush_of_mem h2 h] at h4 h5
      have hq : p 1 + capPush p / 2 - (p 0 - capPush p / 2) = p 1 - p 0 + capPush p := by ring
      have hs : p 0 - capPush p / 2 + (p 1 + capPush p / 2) = p 0 + p 1 := by ring
      rw [h0 p h3, hG]
      refine ⟨⟨h2, ?_⟩, h4.trans_eq hq.symm⟩
      simp only [Matrix.cons_val]
      rw [hq, hs, abs_of_nonneg h4, h5, abs_div, abs_of_pos (zero_lt_two' ℝ), abs_sub_comm]
      linarith
    · rintro ⟨⟨h2, h⟩, h3⟩
      replace h3 : 0 ≤ p 1 - p 0 := h3
      rw [abs_of_nonneg h3] at h
      set d := max (2 - (p 1 - p 0)) 0 - 2 * bend (p 0 + p 1) with hd
      obtain ⟨h4, h5, h6⟩ := cap_level_inv h hd
      let x : EuclideanSpace ℝ (Fin 3) := !₂[p 0 + d / 2, p 1 - d / 2, 0]
      have hq : x 1 - x 0 = p 1 - p 0 - d := by
        change p 1 - d / 2 - (p 0 + d / 2) = _
        ring
      have hs : x 0 + x 1 = p 0 + p 1 := by
        change p 0 + d / 2 + (p 1 - d / 2) = _
        ring
      refine ⟨x, ⟨⟨rfl, by rwa [hq, hs, abs_of_nonneg h4]⟩, h4.trans_eq hq.symm⟩, ?_⟩
      rw [h0 x (hq ▸ h4), hG, capPush_of_mem rfl (by rwa [hq, hs]), hq, hs, h6]
      ext k
      fin_cases k <;> simp [x, h2]
  · have hfix : ∀ p : EuclideanSpace ℝ (Fin 3), 2 ≤ |p 1 - p 0| → 3 / 2 ≤ |p 0 + p 1| →
        0 ≤ p 1 - p 0 → f p = p := fun p hp hs h => by
      rw [h0 p h, capPush, capShift_eq_zero (by rwa [abs_of_nonneg h] at hp) hs, mul_zero,
        zero_smul, add_zero]
    rcases le_total 0 (p 1 - p 0) with h | h
    · exact hfix p hp hs h
    · rw [← swap_swap p, hc, hfix (swap p) (by rwa [swap_sub, abs_neg]) (by rwa [swap_add])
        (by rw [swap_sub]; linarith)]

/-! ### Two corners -/

/-- The change along the diagonal at the point with the values `2 - q = x` and `s / 2 = y`. -/
def cornerShift (x y : ℝ) : ℝ := max 0 (min (min x y) ((2 - max x y) / 2))

theorem cornerShift_eq_zero {x y : ℝ} (h : x ≤ 0 ∨ y ≤ 0 ∨ 2 ≤ x ∨ 2 ≤ y) :
    cornerShift x y = 0 := by
  refine max_eq_left ?_
  rcases h with h | h | h | h
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans h)
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans h)
  · exact (min_le_right _ _).trans (by linarith [le_max_left x y])
  · exact (min_le_right _ _).trans (by linarith [le_max_right x y])

theorem cornerShift_sub_le (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    cornerShift x y - t / 2 ≤ cornerShift (x + t) (y + t) := by
  rw [cornerShift, cornerShift, min_add_add_right, max_add_add_right, sub_le_iff_le_add]
  refine max_le (add_nonneg (le_max_left _ _) (by positivity)) ?_
  rw [← sub_le_iff_le_add]
  refine (le_min ?_ ?_).trans (le_max_right _ _)
  · linarith [min_le_left (min x y) ((2 - max x y) / 2)]
  · linarith [min_le_right (min x y) ((2 - max x y) / 2)]

theorem cornerShift_eq_min {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 5 / 4) :
    cornerShift x y = min x y := by
  have h1 : min x y ≤ (2 - max x y) / 2 := by
    rcases le_total x y with h2 | h2
    · rw [min_eq_left h2, max_eq_right h2]
      linarith
    · rw [min_eq_right h2, max_eq_left h2]
      linarith
  rw [cornerShift, min_eq_left h1, max_eq_right (le_min hx hy)]

/-- The change of the caps with one corner. -/
theorem corner_level {q s m : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s)
    (h : |max (2 - q) 0 + s / 2 - max 1 (q / 2)| ≤ 1 / 4)
    (hm : m = cornerShift (2 - q) (s / 2)) : 0 ≤ q - m ∧ 0 ≤ s + 2 * m ∧
      |max (2 - (q - m)) ((s + 2 * m) / 2) - max 1 ((q - m) / 2)| ≤ 1 / 4 := by
  rcases le_total 2 q with h2 | h2
  · rw [cornerShift_eq_zero (.inl (by linarith))] at hm
    subst hm
    rw [max_eq_right (by linarith)] at h
    rw [mul_zero, add_zero, sub_zero, max_eq_right (by linarith)]
    exact ⟨hq, hs, by rwa [zero_add] at h⟩
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h
    have h1 := abs_le.1 h
    rw [cornerShift_eq_min (by linarith) (by linarith) (by linarith)] at hm
    rcases le_total (2 - q) (s / 2) with h3 | h3
    · rw [min_eq_left h3] at hm
      subst hm
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · rw [min_eq_right h3] at hm
      subst hm
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      exact ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The point of the caps with one corner that is changed to a given point. -/
theorem corner_level_inv {q s m : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s)
    (h : |max (2 - q) (s / 2) - max 1 (q / 2)| ≤ 1 / 4)
    (hm : m = max 0 (min (2 - q) (s / 2)) / 2) : 0 ≤ q + m ∧ 0 ≤ s - 2 * m ∧
      |max (2 - (q + m)) 0 + (s - 2 * m) / 2 - max 1 ((q + m) / 2)| ≤ 1 / 4 ∧
      cornerShift (2 - (q + m)) ((s - 2 * m) / 2) = m := by
  rcases le_total 2 q with h2 | h2
  · rw [min_eq_left (by linarith), max_eq_left (by linarith), zero_div] at hm
    subst hm
    rw [max_eq_right (by linarith)] at h
    rw [mul_zero, add_zero, sub_zero, max_eq_right (by linarith), zero_add]
    exact ⟨hq, hs, h, cornerShift_eq_zero (.inl (by linarith))⟩
  · rw [max_eq_left (a := (1 : ℝ)) (by linarith)] at h
    have h1 := abs_le.1 h
    rw [max_eq_right (le_min (by linarith) (by linarith))] at hm
    rcases le_total (2 - q) (s / 2) with h3 | h3
    · rw [max_eq_right h3] at h1
      rw [min_eq_left h3] at hm
      subst hm
      rw [max_eq_left (by linarith), max_eq_left (by linarith),
        cornerShift_eq_min (by linarith) (by linarith) (by linarith), min_eq_left (by linarith)]
      exact ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
    · rw [max_eq_left h3] at h1
      rw [min_eq_right h3] at hm
      subst hm
      rw [max_eq_left (by linarith), max_eq_left (by linarith),
        cornerShift_eq_min (by linarith) (by linarith) (by linarith), min_eq_right (by linarith)]
      exact ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- The direction along the diagonal. -/
def slant : EuclideanSpace ℝ (Fin 3) := !₂[3 / 2, 1 / 2, 0]

/-- The amount by which the points are pushed along the diagonal. -/
def cornerPush (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  tent (p 2) * cornerShift (2 - (p 1 - p 0)) ((p 0 + p 1) / 2)

theorem continuous_cornerPush : Continuous cornerPush := by
  unfold cornerPush cornerShift tent
  fun_prop

/-- Giving one half of a cap its second corner. -/
theorem isMoveIn_cornerPush : IsMoveIn standardBall fun p => p + cornerPush p • slant := by
  refine isMoveIn_push isCompact_ball continuous_cornerPush (fun p hp => ?_) fun p t ht => ?_
  · by_contra h
    have hne := mul_ne_zero_iff.1 h
    have h2 : |p 2| < 1 := by
      by_contra hv
      exact hne.1 (max_eq_left (by linarith))
    have h3 := not_imp_not.2 (cornerShift_eq_zero (x := 2 - (p 1 - p 0)) (y := (p 0 + p 1) / 2))
      hne.2
    push Not at h3
    exact hp (mem_interior_ball (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith))
  · have e0 : (p + t • slant) 0 = p 0 + 3 * t / 2 := by simp [slant]; ring
    have e1 : (p + t • slant) 1 = p 1 + t / 2 := by simp [slant]; ring
    have e2 : (p + t • slant) 2 = p 2 := by simp [slant]
    simp only [cornerPush, e0, e1, e2]
    rw [show 2 - (p 1 + t / 2 - (p 0 + 3 * t / 2)) = 2 - (p 1 - p 0) + t by ring,
      show (p 0 + 3 * t / 2 + (p 1 + t / 2)) / 2 = (p 0 + p 1) / 2 + t by ring]
    have h1 := tent_mem (p 2)
    have h4 := mul_le_mul_of_nonneg_left
      (cornerShift_sub_le (2 - (p 1 - p 0)) ((p 0 + p 1) / 2) ht.le) h1.1
    nlinarith [h1.2]

/-- The reflection that exchanges the halves of the caps. -/
def flip : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := swap.trans turn

@[simp] theorem flip_apply (p : EuclideanSpace ℝ (Fin 3)) : flip p = !₂[-p 1, -p 0, -p 2] := rfl

theorem flip_flip (p : EuclideanSpace ℝ (Fin 3)) : flip (flip p) = p := by
  ext k
  fin_cases k <;> simp

theorem flip_preimage_ball : flip ⁻¹' standardBall = standardBall := by
  change swap ⁻¹' (turn ⁻¹' standardBall) = _
  rw [turn_preimage_ball, swap_preimage_ball]

theorem flip_add (p : EuclideanSpace ℝ (Fin 3)) : (flip p) 0 + (flip p) 1 = -(p 0 + p 1) := by
  simp

theorem flip_sub (p : EuclideanSpace ℝ (Fin 3)) : (flip p) 1 - (flip p) 0 = p 1 - p 0 := by
  simp
  ring

/-- **The second move of the `0`-smoothing**: each cap gets its second corner. -/
theorem exists_corner_move : ∃ f, IsMoveIn standardBall f ∧
    f '' {p | p 2 = 0 ∧ |max (2 - |p 1 - p 0|) 0 + |p 0 + p 1| / 2 -
      max 1 (|p 1 - p 0| / 2)| ≤ 1 / 4} =
      {p | p 2 = 0 ∧ |max (2 - |p 1 - p 0|) (|p 0 + p 1| / 2) - max 1 (|p 1 - p 0| / 2)| ≤ 1 / 4} ∧
    ∀ p : EuclideanSpace ℝ (Fin 3), 2 ≤ |p 1 - p 0| → f p = p := by
  obtain ⟨g, hg, hg0, hgc⟩ := isMoveIn_cornerPush.exists_double (e := flip)
    (c := fun p => p 0 + p 1) flip_flip flip_preimage_ball flip_add fun p hp => by
      rw [cornerPush, cornerShift_eq_zero (.inr (.inl (by linarith))), mul_zero, zero_smul,
        add_zero]
  have hgfix : ∀ p : EuclideanSpace ℝ (Fin 3), p 1 - p 0 ≤ 0 ∨ 2 ≤ p 1 - p 0 → g p = p := by
    have h1 : ∀ p : EuclideanSpace ℝ (Fin 3), p 1 - p 0 ≤ 0 ∨ 2 ≤ p 1 - p 0 → 0 ≤ p 0 + p 1 →
        g p = p := fun p hp h => by
      rw [hg0 p h, cornerPush, cornerShift_eq_zero, mul_zero, zero_smul, add_zero]
      exact hp.symm.imp (by intro; linarith) fun h => .inr (.inl (by linarith))
    intro p hp
    rcases le_total 0 (p 0 + p 1) with h | h
    · exact h1 p hp h
    · rw [← flip_flip p, hgc, h1 (flip p) (by rwa [flip_sub]) (by rw [flip_add]; linarith)]
  obtain ⟨f, hf, hf0, hfc⟩ := hg.exists_double (e := swap) (c := fun p => p 1 - p 0)
    swap_swap swap_preimage_ball swap_sub fun p hp => hgfix p (.inl hp)
  have hG : ∀ (p : EuclideanSpace ℝ (Fin 3)) (a : ℝ), p + a • slant =
      !₂[p 0 + 3 * a / 2, p 1 + a / 2, p 2] := fun p a => by
    ext k
    fin_cases k <;> simp [slant] <;> ring
  refine ⟨f, hf, image_eq_of_comm (e := swap) swap_swap hfc (C := {p | 0 ≤ p 1 - p 0})
    (fun p hp => ⟨by simp [hp.1], by rw [swap_add, swap_sub, abs_neg]; exact hp.2⟩)
    (fun p hp => ⟨by simp [hp.1], by rw [swap_add, swap_sub, abs_neg]; exact hp.2⟩)
    (fun p => (le_total 0 (p 1 - p 0)).imp id fun h =>
      (neg_nonneg.2 h).trans_eq (swap_sub p).symm) ?_, fun p hp => ?_⟩
  · rw [image_congr fun p hp => hf0 p hp.2]
    refine image_eq_of_comm (e := flip) flip_flip hgc (C := {p | 0 ≤ p 0 + p 1})
      (fun p hp => ⟨⟨by simp [hp.1.1], by rw [flip_add, flip_sub, abs_neg]; exact hp.1.2⟩,
        hp.2.trans_eq (flip_sub p).symm⟩)
      (fun p hp => ⟨⟨by simp [hp.1.1], by rw [flip_add, flip_sub, abs_neg]; exact hp.1.2⟩,
        hp.2.trans_eq (flip_sub p).symm⟩)
      (fun p => (le_total 0 (p 0 + p 1)).imp id fun h =>
        (neg_nonneg.2 h).trans_eq (flip_add p).symm) ?_
    ext p
    constructor
    · rintro ⟨p, ⟨⟨⟨h2, h⟩, hq⟩, hs⟩, rfl⟩
      replace hq : 0 ≤ p 1 - p 0 := hq
      replace hs : 0 ≤ p 0 + p 1 := hs
      have hm : cornerPush p = cornerShift (2 - (p 1 - p 0)) ((p 0 + p 1) / 2) := by
        rw [cornerPush, h2, show tent 0 = 1 by simp [tent], one_mul]
      rw [abs_of_nonneg hq, abs_of_nonneg hs] at h
      obtain ⟨h4, h5, h6⟩ := corner_level hq hs h hm
      have hq' : p 1 + cornerPush p / 2 - (p 0 + 3 * cornerPush p / 2) =
        p 1 - p 0 - cornerPush p := by ring
      have hs' : p 0 + 3 * cornerPush p / 2 + (p 1 + cornerPush p / 2) =
        p 0 + p 1 + 2 * cornerPush p := by ring
      rw [hg0 p hs, hG]
      refine ⟨⟨⟨h2, ?_⟩, h4.trans_eq hq'.symm⟩, h5.trans_eq hs'.symm⟩
      simp only [Matrix.cons_val]
      rwa [hq', hs', abs_of_nonneg h4, abs_of_nonneg h5]
    · rintro ⟨⟨⟨h2, h⟩, hq⟩, hs⟩
      replace hq : 0 ≤ p 1 - p 0 := hq
      replace hs : 0 ≤ p 0 + p 1 := hs
      rw [abs_of_nonneg hq, abs_of_nonneg hs] at h
      obtain ⟨m, hm⟩ : ∃ m, m = max 0 (min (2 - (p 1 - p 0)) ((p 0 + p 1) / 2)) / 2 := ⟨_, rfl⟩
      obtain ⟨h4, h5, h6, h7⟩ := corner_level_inv hq hs h hm
      let x : EuclideanSpace ℝ (Fin 3) := !₂[p 0 - 3 * m / 2, p 1 - m / 2, 0]
      have hq' : x 1 - x 0 = p 1 - p 0 + m := by
        change p 1 - m / 2 - (p 0 - 3 * m / 2) = _
        ring
      have hs' : x 0 + x 1 = p 0 + p 1 - 2 * m := by
        change p 0 - 3 * m / 2 + (p 1 - m / 2) = _
        ring
      refine ⟨x, ⟨⟨⟨rfl, by rwa [hq', hs', abs_of_nonneg h4, abs_of_nonneg h5]⟩,
        h4.trans_eq hq'.symm⟩, h5.trans_eq hs'.symm⟩, ?_⟩
      rw [hg0 x (hs' ▸ h5), hG, cornerPush, hq', hs', h7, show x 2 = 0 from rfl,
        show tent 0 = 1 by simp [tent], one_mul]
      ext k
      fin_cases k <;> simp [x, h2]
  · rcases le_total 0 (p 1 - p 0) with h | h
    · rw [hf0 p h, hgfix p (.inr (by rwa [abs_of_nonneg h] at hp))]
    · have h1 := swap_sub p
      rw [← swap_swap p, hfc, hf0 (swap p) (by linarith),
        hgfix (swap p) (.inr (by rw [abs_of_nonpos h] at hp; linarith))]

/-- **The `0`-smoothing moved onto the caps with corners.** -/
theorem exists_zero_move : ∃ f, IsMoveIn standardBall f ∧
    f '' zeroSmoothing = {p | p 2 = 0 ∧
      |max (2 - |p 1 - p 0|) (|p 0 + p 1| / 2) - max 1 (|p 1 - p 0| / 2)| ≤ 1 / 4} ∧
    ∀ p : EuclideanSpace ℝ (Fin 3), 2 ≤ |p 1 - p 0| → 3 / 2 ≤ |p 0 + p 1| → f p = p := by
  obtain ⟨f, hf, hf1, hf2⟩ := exists_cap_move
  obtain ⟨g, hg, hg1, hg2⟩ := exists_corner_move
  exact ⟨g ∘ f, hg.comp hf, by rw [image_comp, hf1, hg1], fun p hp hs => by
    rw [Function.comp_apply, hf2 p hp hs, hg2 p hp]⟩

end SharedLemmasB.SkeinPictures

end
