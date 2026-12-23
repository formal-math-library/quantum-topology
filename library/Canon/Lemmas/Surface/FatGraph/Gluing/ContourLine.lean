/-
The contour function on the line over a circle.
-/
import Canon.Lemmas.Surface.Bands.Coordinate
import Canon.Lemmas.Surface.FatGraph.Gluing.Contour
import Canon.Lemmas.Surface.FatGraph.Gluing.TreeLine
import Mathlib.Analysis.Convex.Segment
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Separation.Hausdorff

/-!
# Contours on the line

The height of a contour, read from the start of one arc, is a contour function on the line, with a
multiple of the length of its circle as period, and two points of the arcs are identified by the
contour when lifts of them are one point on that line.

* `Surface.Contour.line`, `Surface.Contour.rel_iff`.
* `Surface.Contour.isClosed_setOfPred_rel`, `Surface.Contour.finite_setOfPred_rel`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Surface

variable {D : Type} {π : Equiv.Perm D} {ℓ : D → ℝ}

namespace Contour

variable (c : Contour π ℓ)

/-- A period of the heights on the line over the circle of an arc: the length of `orderOf π` arcs in
a row.  When `π` has finite order, they go round the circle once or several times, so this is a
multiple of the length of the circle. -/
def linePeriod (π : Equiv.Perm D) (ℓ : D → ℝ) (d : D) : ℝ :=
  arcSum π ℓ d (orderOf π)

theorem height_pow (d : D) (n : ℕ) (t : ℝ) :
    c.height ((π ^ n) d) t = c.height d (arcSum π ℓ d n + t) := by
  induction n generalizing t with
  | zero => simp [arcSum]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, c.height_shift, ih, arcSum_succ]
    congr 1
    ring

theorem arcSum_mul_orderOf (d : D) (j : ℕ) :
    arcSum π ℓ d (j * orderOf π) = j * linePeriod π ℓ d := by
  induction j with
  | zero => simp [arcSum]
  | succ j ih =>
    rw [Nat.succ_mul, arcSum_add, ih, pow_mul', pow_orderOf_eq_one, one_pow]
    simp [linePeriod]
    ring

theorem linePeriod_pow (d : D) (n : ℕ) :
    linePeriod π ℓ ((π ^ n) d) = linePeriod π ℓ d := by
  have h1 := arcSum_add (π := π) (ℓ := ℓ) (d := d) n (orderOf π)
  have h2 := arcSum_add (π := π) (ℓ := ℓ) (d := d) (orderOf π) n
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply, add_comm (orderOf π) n] at h2
  simp only [linePeriod]
  linarith

/-- A linear piece between two breaks. -/
theorem exists_sign {d : D} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ ℓ d)
    (hbr : ∀ x ∈ c.breaks d, x ≤ a ∨ b ≤ x) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ u ∈ Icc a b, c.height d u = c.height d a + s * (u - a) := by
  have hsub : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b → c.height d v - c.height d u = v - u ∨
      c.height d v - c.height d u = u - v := fun hu huv hv =>
    c.slope d _ _ (ha.trans hu) huv (hv.trans hb) fun x hx =>
      (hbr x hx).imp (fun h => h.trans hu) fun h => hv.trans h
  rcases hsub le_rfl hab.le le_rfl with h | h
  · refine ⟨1, Or.inl rfl, fun u hu => ?_⟩
    rcases hsub le_rfl hu.1 hu.2 with h1 | h1 <;> rcases hsub hu.1 hu.2 le_rfl with h2 | h2 <;>
      linarith [hu.1, hu.2]
  · refine ⟨-1, Or.inr rfl, fun u hu => ?_⟩
    rcases hsub le_rfl hu.1 hu.2 with h1 | h1 <;> rcases hsub hu.1 hu.2 le_rfl with h2 | h2 <;>
      linarith [hu.1, hu.2]

variable [Finite D] (hℓ : ∀ d, 0 < ℓ d)

include hℓ in
theorem linePeriod_pos (d : D) : 0 < linePeriod π ℓ d := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.2 (orderOf_pos π).ne')
  rw [linePeriod, hm, add_comm, arcSum_succ]
  have h1 : (0 : ℝ) ≤ arcSum π ℓ d m := Finset.sum_nonneg fun i _ => (hℓ _).le
  linarith [hℓ ((π ^ m) d)]

omit [Finite D] in
theorem periodic_height (d : D) : Function.Periodic (c.height d) (linePeriod π ℓ d) := by
  intro t
  have h := c.height_pow d (orderOf π) t
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at h
  rw [h, add_comm, linePeriod]

include hℓ in
/-- Every point of the line is on one of the arcs. -/
theorem exists_lift (d : D) (x : ℝ) :
    ∃ (n : ℕ) (k : ℤ) (t : ℝ), n < orderOf π ∧ t ∈ Ico 0 (ℓ ((π ^ n) d)) ∧
      x = arcSum π ℓ d n + t + k * linePeriod π ℓ d := by
  have hL := linePeriod_pos hℓ (π := π) d
  set k := ⌊x / linePeriod π ℓ d⌋
  set y := x - k * linePeriod π ℓ d
  have hy0 : 0 ≤ y := by
    have := (le_div_iff₀ hL).1 (Int.floor_le (x / linePeriod π ℓ d))
    simp only [y, k]
    linarith
  have hy1 : y < linePeriod π ℓ d := by
    have := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one (x / linePeriod π ℓ d))
    simp only [y, k]
    linarith
  have hex : ∃ n, y < arcSum π ℓ d (n + 1) :=
    ⟨orderOf π - 1, by rwa [Nat.sub_add_cancel (orderOf_pos π)]⟩
  classical
  set n := Nat.find hex
  have hn : n < orderOf π := by
    have : n ≤ orderOf π - 1 := Nat.find_le (by rwa [Nat.sub_add_cancel (orderOf_pos π)])
    have := orderOf_pos π
    omega
  have hlow : arcSum π ℓ d n ≤ y := by
    rcases Nat.eq_zero_or_pos n with e | e
    · simpa [e, arcSum] using hy0
    · have := Nat.find_min hex (show n - 1 < n by omega)
      rw [Nat.sub_add_cancel e] at this
      exact not_lt.1 this
  refine ⟨n, k, y - arcSum π ℓ d n, hn, ⟨by linarith, ?_⟩, by simp only [y]; ring⟩
  have := Nat.find_spec hex
  rw [arcSum_succ] at this
  linarith

omit [Finite D] in
theorem height_lift (d : D) (n : ℕ) (k : ℤ) (t : ℝ) :
    c.height d (arcSum π ℓ d n + t + k * linePeriod π ℓ d) = c.height ((π ^ n) d) t := by
  rw [(c.periodic_height d).int_mul k, c.height_pow]

include hℓ in
theorem exists_slope_right (d : D) (x : ℝ) : ∃ ε > 0, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ t ∈ Icc 0 ε, c.height d (x + t) = c.height d x + s * t := by
  obtain ⟨n, k, t, -, ht, rfl⟩ := exists_lift (π := π) hℓ d x
  obtain ⟨b, hb, hbr⟩ : ∃ b, b ∈ Ioc t (ℓ ((π ^ n) d)) ∧
      ∀ y ∈ c.breaks ((π ^ n) d), y ≤ t ∨ b ≤ y := by
    classical
    set A := insert (ℓ ((π ^ n) d)) ((c.breaks ((π ^ n) d)).filter (t < ·))
    refine ⟨A.min' ⟨_, Finset.mem_insert_self _ _⟩, ⟨?_, Finset.min'_le _ _
      (Finset.mem_insert_self _ _)⟩, fun y hy => ?_⟩
    · refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ht.2
      · exact (Finset.mem_filter.1 hy).2
    · rcases le_or_gt y t with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.min'_le _ _
          (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hy, h⟩)))
  obtain ⟨s, hs, hlin⟩ := c.exists_sign ht.1 hb.1 hb.2 hbr
  refine ⟨b - t, sub_pos.2 hb.1, s, hs, fun u hu => ?_⟩
  rw [show arcSum π ℓ d n + t + k * linePeriod π ℓ d + u =
      arcSum π ℓ d n + (t + u) + k * linePeriod π ℓ d by ring,
    c.height_lift, c.height_lift, hlin (t + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  ring

include hℓ in
/-- Every point of the line is on one of the arcs, off its start. -/
theorem exists_lift' (d : D) (x : ℝ) :
    ∃ (n : ℕ) (k : ℤ) (t : ℝ), t ∈ Ioc 0 (ℓ ((π ^ n) d)) ∧
      x = arcSum π ℓ d n + t + k * linePeriod π ℓ d := by
  obtain ⟨n, k, t, -, ht, hx⟩ := exists_lift (π := π) hℓ d x
  rcases ht.1.eq_or_lt with e | e
  · have hN := orderOf_pos π
    refine ⟨n + orderOf π - 1, k - 1, ℓ ((π ^ (n + orderOf π - 1)) d), ⟨hℓ _, le_rfl⟩, ?_⟩
    rw [hx, ← arcSum_succ, Nat.sub_add_cancel (by omega), arcSum_add, ← e,
      show arcSum π ℓ ((π ^ n) d) (orderOf π) = _ from linePeriod_pow d n]
    push_cast
    ring
  · exact ⟨n, k, t, ⟨e, ht.2.le⟩, hx⟩

include hℓ in
/-- A point inside an arc is on no other one. -/
theorem lift_unique {d : D} {n m : ℕ} {k j : ℤ} {t t' : ℝ}
    (ht : t ∈ Ioo 0 (ℓ ((π ^ n) d))) (ht' : t' ∈ Icc 0 (ℓ ((π ^ m) d)))
    (h : arcSum π ℓ d n + t + k * linePeriod π ℓ d =
      arcSum π ℓ d m + t' + j * linePeriod π ℓ d) :
    (π ^ m) d = (π ^ n) d ∧ t' = t := by
  have hL := linePeriod_pos hℓ (π := π) d
  have red : ∀ n : ℕ, (π ^ n) d = (π ^ (n % orderOf π)) d ∧ arcSum π ℓ d n =
      arcSum π ℓ d (n % orderOf π) + (n / orderOf π : ℕ) * linePeriod π ℓ d := by
    intro n
    refine ⟨by rw [pow_mod_orderOf], ?_⟩
    conv_lhs => rw [← Nat.mod_add_div n (orderOf π), mul_comm]
    rw [arcSum_add, arcSum_mul_orderOf, linePeriod_pow]
  obtain ⟨hn, hn'⟩ := red n
  obtain ⟨hm, hm'⟩ := red m
  rw [hn] at ht
  rw [hm] at ht'
  set a := n % orderOf π
  set b := m % orderOf π
  have ha : a < orderOf π := Nat.mod_lt _ (orderOf_pos π)
  have hb : b < orderOf π := Nat.mod_lt _ (orderOf_pos π)
  have ha1 : arcSum π ℓ d (a + 1) ≤ linePeriod π ℓ d := arcSum_mono (d := d) hℓ ha
  have hb1 : arcSum π ℓ d (b + 1) ≤ linePeriod π ℓ d := arcSum_mono (d := d) hℓ hb
  rw [arcSum_succ] at ha1 hb1
  have ha0 : 0 ≤ arcSum π ℓ d a := Finset.sum_nonneg fun i _ => (hℓ _).le
  have hb0 : 0 ≤ arcSum π ℓ d b := Finset.sum_nonneg fun i _ => (hℓ _).le
  set i : ℤ := ((n / orderOf π : ℕ) : ℤ) + k - (((m / orderOf π : ℕ) : ℤ) + j)
  have hi : arcSum π ℓ d a + t + i * linePeriod π ℓ d = arcSum π ℓ d b + t' := by
    simp only [i, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    linarith
  have hi0 : i = 0 := by
    have e1 : (i : ℝ) < 1 := by
      by_contra h1
      nlinarith [not_lt.1 h1, ht.1, ht'.2]
    have e2 : (-1 : ℝ) < i := by
      by_contra h1
      nlinarith [not_lt.1 h1, ht.2, ht'.1]
    have e3 : i < 1 := by exact_mod_cast e1
    have e4 : -1 < i := by exact_mod_cast e2
    omega
  rw [hi0] at hi
  simp only [Int.cast_zero, zero_mul, add_zero] at hi
  have hab : a = b := by
    rcases lt_trichotomy a b with h1 | h1 | h1
    · have h2 := arcSum_mono hℓ (d := d) (π := π) h1
      rw [Nat.succ_eq_add_one, arcSum_succ] at h2
      linarith [ht.2, ht'.1]
    · exact h1
    · have h2 := arcSum_mono hℓ (d := d) (π := π) h1
      rw [Nat.succ_eq_add_one, arcSum_succ] at h2
      linarith [ht.1, ht'.2]
  rw [← hab] at hi
  exact ⟨by rw [hm, hn, hab], by linarith⟩

include hℓ in
theorem exists_slope_left (d : D) (x : ℝ) : ∃ ε > 0, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ t ∈ Icc 0 ε, c.height d (x - t) = c.height d x + s * t := by
  obtain ⟨n, k, t, ht, hx⟩ := exists_lift' (π := π) hℓ d x
  subst hx
  obtain ⟨a, ha, hbr⟩ : ∃ a, a ∈ Ico 0 t ∧ ∀ y ∈ c.breaks ((π ^ n) d), y ≤ a ∨ t ≤ y := by
    classical
    set A := insert 0 ((c.breaks ((π ^ n) d)).filter fun y => y < t)
    refine ⟨A.max' ⟨_, Finset.mem_insert_self _ _⟩, ⟨Finset.le_max' _ _
      (Finset.mem_insert_self _ _), ?_⟩, fun y hy => ?_⟩
    · refine (Finset.max'_lt_iff _ _).2 fun y hy => ?_
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ht.1
      · exact (Finset.mem_filter.1 hy).2
    · rcases le_or_gt t y with h | h
      · exact Or.inr h
      · exact Or.inl (Finset.le_max' _ _
          (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hy, h⟩)))
  obtain ⟨s, hs, hlin⟩ := c.exists_sign ha.1 ha.2 ht.2 hbr
  refine ⟨t - a, sub_pos.2 ha.2, -s, by rcases hs with rfl | rfl <;> simp, fun u hu => ?_⟩
  rw [show arcSum π ℓ d n + t + k * linePeriod π ℓ d - u =
      arcSum π ℓ d n + (t - u) + k * linePeriod π ℓ d by ring,
    c.height_lift, c.height_lift, hlin (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    hlin t ⟨ha.2.le, le_rfl⟩]
  ring

/-- The heights at the breaks and the starts of the arcs of one circle. -/
def critLevels (d : D) : Set ℝ :=
  ⋃ n ∈ Finset.range (orderOf π), c.height ((π ^ n) d) '' insert 0 (c.breaks ((π ^ n) d) : Set ℝ)

include hℓ in
theorem exists_straight (d : D) (x : ℝ) (hx : c.height d x ∉ c.critLevels d) :
    ∃ ε > 0, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ t ∈ Icc (-ε) ε, c.height d (x + t) = c.height d x + s * t := by
  obtain ⟨n, k, t, hn, ht, rfl⟩ := exists_lift (π := π) hℓ d x
  rw [c.height_lift] at hx
  have hne : ∀ y ∈ insert 0 (c.breaks ((π ^ n) d) : Set ℝ), y ≠ t := fun y hy e => hx
    (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn, y, hy, by rw [e]⟩)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (hne 0 (mem_insert _ _))
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ > 0, ∀ y ∈ c.breaks ((π ^ n) d), y ≤ t - δ ∨ t + δ ≤ y := by
    classical
    set A := insert 1 ((c.breaks ((π ^ n) d)).image fun y => |y - t|)
    refine ⟨A.min' ⟨_, Finset.mem_insert_self _ _⟩, (Finset.lt_min'_iff _ _).2 fun y hy => ?_,
      fun y hy => ?_⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact one_pos
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        exact abs_pos.2 (sub_ne_zero.2 (hne z (mem_insert_of_mem _ hz)))
    · have h := Finset.min'_le A |y - t|
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))
      rcases le_total y t with h' | h'
      · have ea := abs_of_nonpos (sub_nonpos.2 h')
        left
        linarith
      · have ea := abs_of_nonneg (sub_nonneg.2 h')
        right
        linarith
  set ε := min δ (min t (ℓ ((π ^ n) d) - t))
  have hε : 0 < ε := lt_min hδ (lt_min ht0 (sub_pos.2 ht.2))
  have e1 : ε ≤ δ := min_le_left _ _
  have e2 : ε ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ ℓ ((π ^ n) d) - t := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, hs, hlin⟩ := c.exists_sign (d := (π ^ n) d) (a := t - ε) (b := t + ε) (by linarith)
    (by linarith) (by linarith) fun y hy =>
      (hδb y hy).imp (fun h => by linarith) fun h => by linarith
  refine ⟨ε, hε, s, hs, fun u hu => ?_⟩
  rw [show arcSum π ℓ d n + t + k * linePeriod π ℓ d + u =
      arcSum π ℓ d n + (t + u) + k * linePeriod π ℓ d by ring,
    c.height_lift, c.height_lift, hlin (t + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    hlin t ⟨by linarith, by linarith⟩]
  ring

/-- The contour function on the line which starts at an arc. -/
def line (d : D) : TreeLine where
  f := c.height d
  period := linePeriod π ℓ d
  period_pos := linePeriod_pos hℓ d
  periodic := c.periodic_height d
  nonneg := c.height_nonneg d
  exists_zero := c.exists_height_eq_zero d
  slope_right := c.exists_slope_right hℓ d
  slope_left := c.exists_slope_left hℓ d
  crit := c.critLevels d
  finite_crit := (Finset.range (orderOf π)).finite_toSet.biUnion fun n _ =>
    ((c.breaks ((π ^ n) d)).finite_toSet.insert 0).image _
  straight := c.exists_straight hℓ d

/-- Lifts of the two points are one point of the tree of the line. -/
theorem lineRel_base {d : D} (n : ℕ) {a b : ℝ} :
    (c.line hℓ ((π ^ n) d)).LineRel a b ↔
      (c.line hℓ d).LineRel (arcSum π ℓ d n + a) (arcSum π ℓ d n + b) := by
  simp only [TreeLine.LineRel, line, c.height_pow, ← image_const_add_uIcc, forall_mem_image]

include hℓ in
/-- The contour identifies two points of arcs when lifts of them are one point on the line. -/
theorem rel_iff {p q : D} {t t' : ℝ} (ht : t ∈ Icc 0 (ℓ p)) (ht' : t' ∈ Icc 0 (ℓ q)) :
    c.Rel (p, t) (q, t') ↔ ∃ (n : ℕ) (k : ℤ), (π ^ n) p = q ∧
      (c.line hℓ p).LineRel t (arcSum π ℓ p n + t' + k * linePeriod π ℓ p) := by
  have toLine : ∀ {p q : D} {t t' : ℝ}, c.Step (p, t) (q, t') →
      ∃ n : ℕ, (π ^ n) p = q ∧ (c.line hℓ p).LineRel t (arcSum π ℓ p n + t') := by
    rintro p q t t' ⟨n, hn, hle, he, hmin⟩
    refine ⟨n, hn, ⟨?_, fun u hu => ?_⟩⟩
    · change c.height p t = c.height p _
      rw [← c.height_pow]
      dsimp only at hn he
      rw [hn, he]
    · rw [uIcc_of_le hle] at hu
      exact hmin u hu.1 hu.2
  have swap : ∀ {p q : D} {t t' : ℝ} (n : ℕ) (k : ℤ), (π ^ n) p = q →
      (c.line hℓ p).LineRel t (arcSum π ℓ p n + t' + k * linePeriod π ℓ p) →
      ∃ (m : ℕ) (j : ℤ), (π ^ m) q = p ∧
        (c.line hℓ q).LineRel t' (arcSum π ℓ q m + t + j * linePeriod π ℓ q) := by
    rintro p q t t' n k rfl h
    set N := orderOf π
    have hN : 0 < N := orderOf_pos π
    set m := (n + 1) * N - n
    have hnm : n + m = (n + 1) * N := by
      have : n ≤ (n + 1) * N := le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_right _ hN)
      omega
    have hm : (π ^ m) ((π ^ n) p) = p := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, hnm, pow_mul', pow_orderOf_eq_one,
        one_pow, Equiv.Perm.one_apply]
    have hsum : arcSum π ℓ p n + arcSum π ℓ ((π ^ n) p) m =
        ((n + 1 : ℕ) : ℝ) * linePeriod π ℓ p := by
      rw [← arcSum_add, hnm, arcSum_mul_orderOf]
    refine ⟨m, -((n + 1 : ℕ) : ℤ) - k, hm, ?_⟩
    rw [linePeriod_pow, c.lineRel_base hℓ n]
    have h' := TreeLine.LineRel.symm _ h
    rw [← (c.line hℓ p).lineRel_add_zsmul (-k)] at h'
    convert h' using 1
    · simp only [line]
      push_cast
      ring
    · simp only [line]
      push_cast at hsum ⊢
      linarith
  have ofLe : ∀ {p q : D} {t t' : ℝ}, t ∈ Icc 0 (ℓ p) → t' ∈ Icc 0 (ℓ q) →
      ∀ (n : ℕ) (k : ℤ), (π ^ n) p = q →
      (c.line hℓ p).LineRel t (arcSum π ℓ p n + t' + k * linePeriod π ℓ p) →
      t ≤ arcSum π ℓ p n + t' + k * linePeriod π ℓ p → c.Rel (p, t) (q, t') := by
    rintro p q t t' ht ht' n k rfl h hle
    by_cases hm : 0 ≤ (n / orderOf π : ℕ) + k
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hm
      set m := n % orderOf π + j * orderOf π
      have hpow : (π ^ m) p = (π ^ n) p := by
        simp [m, pow_add, pow_mul', pow_orderOf_eq_one, pow_mod_orderOf]
      have hval : arcSum π ℓ p m = arcSum π ℓ p n + k * linePeriod π ℓ p := by
        have e1 : arcSum π ℓ p n = arcSum π ℓ p (n % orderOf π) +
            (n / orderOf π : ℕ) * linePeriod π ℓ p := by
          conv_lhs => rw [← Nat.mod_add_div n (orderOf π), mul_comm]
          rw [arcSum_add, arcSum_mul_orderOf, linePeriod_pow]
        have hj' : ((n / orderOf π : ℕ) : ℝ) + k = j := by
          have h9 := congrArg (fun z : ℤ => (z : ℝ)) hj
          simpa only [Int.cast_add, Int.cast_natCast] using h9
        simp only [m]
        rw [arcSum_add, arcSum_mul_orderOf, linePeriod_pow, e1, ← hj']
        ring
      refine Or.inl ⟨m, hpow, ?_, ?_, fun u hu hu' => ?_⟩
      · change t ≤ arcSum π ℓ p m + t'
        rw [hval]
        linarith
      · change c.height _ t' = c.height p t
        rw [show c.height p t = _ from h.1]
        exact (c.height_lift p n k t').symm
      · refine h.2 u (Icc_subset_uIcc ⟨hu, ?_⟩)
        change u ≤ arcSum π ℓ p m + t' at hu'
        rw [hval] at hu'
        linarith
    · push Not at hm
      have hN := orderOf_pos π
      set a := n % orderOf π
      have ha : a < orderOf π := Nat.mod_lt _ hN
      have e1 : arcSum π ℓ p n = arcSum π ℓ p a +
          (n / orderOf π : ℕ) * linePeriod π ℓ p := by
        conv_lhs => rw [← Nat.mod_add_div n (orderOf π), mul_comm]
        rw [arcSum_add, arcSum_mul_orderOf, linePeriod_pow]
      have hpa : (π ^ a) p = (π ^ n) p := by simp [a, pow_mod_orderOf]
      have hb : arcSum π ℓ p (a + 1) ≤ linePeriod π ℓ p := arcSum_mono (d := p) hℓ ha
      rw [arcSum_succ, hpa] at hb
      have hcast : ((n / orderOf π : ℕ) : ℝ) + k ≤ -1 := by
        have h9 := (Int.cast_le (R := ℝ)).2
          (show ((n / orderOf π : ℕ) : ℤ) + k ≤ -1 by omega)
        simpa only [Int.cast_add, Int.cast_natCast, Int.cast_neg, Int.cast_one] using h9
      have hL := linePeriod_pos hℓ (π := π) p
      have hkey : (((n / orderOf π : ℕ) : ℝ) + k) * linePeriod π ℓ p ≤
          -1 * linePeriod π ℓ p := mul_le_mul_of_nonneg_right hcast hL.le
      have hsum0 : arcSum π ℓ p (a + 1) = linePeriod π ℓ p := by
        rw [arcSum_succ, hpa]
        linarith [ht.1, ht'.2]
      have htq : t' = ℓ ((π ^ n) p) := by linarith [ht.1, ht'.2]
      have ht0 : t = 0 := by linarith [ht.1, ht'.2]
      have hπ : π ((π ^ n) p) = p := by
        rw [← hpa, ← Equiv.Perm.mul_apply, ← pow_succ']
        rcases (Nat.succ_le_of_lt ha).eq_or_lt with e | e
        · rw [show a + 1 = orderOf π from e, pow_orderOf_eq_one, Equiv.Perm.one_apply]
        · exfalso
          have h3 := arcSum_mono hℓ (d := p) (π := π) e
          rw [Nat.succ_eq_add_one, arcSum_succ, hsum0] at h3
          simp only [linePeriod] at h3
          linarith [hℓ ((π ^ (a + 1)) p)]
      refine Or.inr ⟨1, by simpa using hπ, ?_, ?_, fun u hu hu' => ?_⟩
      · simp [arcSum, ht0, htq]
      · change c.height p t = c.height _ t'
        rw [ht0, htq]
        nth_rewrite 1 [← hπ]
        rw [c.height_shift, zero_add]
      · have : u = t' := by
          simp [arcSum, ht0] at hu'
          linarith
        rw [this]
  constructor
  · rintro (h | h)
    · obtain ⟨n, hn, hl⟩ := toLine h
      exact ⟨n, 0, hn, by simpa using hl⟩
    · obtain ⟨n, hn, hl⟩ := toLine h
      exact swap n 0 hn (by simpa using hl)
  · rintro ⟨n, k, hn, h⟩
    rcases le_or_gt t (arcSum π ℓ p n + t' + k * linePeriod π ℓ p) with hle | hlt
    · exact ofLe ht ht' n k hn h hle
    · subst hn
      set N := orderOf π
      have hN : 0 < N := orderOf_pos π
      set m := (n + 1) * N - n
      have hnm : n + m = (n + 1) * N := by
        have : n ≤ (n + 1) * N := le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_right _ hN)
        omega
      have hm : (π ^ m) ((π ^ n) p) = p := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, hnm, pow_mul', pow_orderOf_eq_one,
          one_pow, Equiv.Perm.one_apply]
      have hsum : arcSum π ℓ p n + arcSum π ℓ ((π ^ n) p) m =
          ((n + 1 : ℕ) : ℝ) * linePeriod π ℓ p := by
        rw [← arcSum_add, hnm, arcSum_mul_orderOf]
      refine (ofLe ht' ht m (-((n + 1 : ℕ) : ℤ) - k) hm ?_ ?_).symm
      · rw [linePeriod_pow, c.lineRel_base hℓ n]
        have h' := TreeLine.LineRel.symm _ h
        rw [← (c.line hℓ p).lineRel_add_zsmul (-k)] at h'
        convert h' using 1
        · simp only [line]
          push_cast
          ring
        · simp only [line]
          push_cast at hsum ⊢
          linarith
      · rw [linePeriod_pow]
        push_cast at hsum ⊢
        linarith

omit [Finite D] in
theorem Rel.symm {p q : D × ℝ} (h : c.Rel p q) : c.Rel q p :=
  Or.symm h

include hℓ in
theorem rel_refl {p : D} {t : ℝ} (ht : t ∈ Icc 0 (ℓ p)) : c.Rel (p, t) (p, t) :=
  (c.rel_iff hℓ ht ht).2 ⟨0, 0, by simp, by
    simpa [arcSum] using (c.line hℓ p).lineRel_refl t⟩

include hℓ in
theorem rel_trans {p q s : D} {t t' t'' : ℝ} (ht : t ∈ Icc 0 (ℓ p)) (ht' : t' ∈ Icc 0 (ℓ q))
    (ht'' : t'' ∈ Icc 0 (ℓ s)) (h : c.Rel (p, t) (q, t')) (h' : c.Rel (q, t') (s, t'')) :
    c.Rel (p, t) (s, t'') := by
  obtain ⟨n, k, rfl, h1⟩ := (c.rel_iff hℓ ht ht').1 h
  obtain ⟨m, j, rfl, h2⟩ := (c.rel_iff hℓ ht' ht'').1 h'
  refine (c.rel_iff hℓ ht ht'').2 ⟨n + m, k + j, by rw [add_comm, pow_add]; rfl, ?_⟩
  rw [c.lineRel_base hℓ n, linePeriod_pow,
    ← (c.line hℓ p).lineRel_add_zsmul k] at h2
  refine TreeLine.LineRel.trans _ h1 ?_
  convert h2 using 1
  · rfl
  · rw [arcSum_add]
    simp only [line, Int.cast_add]
    ring

include hℓ in
/-- Two identified points have lifts less than one period apart, or a height of zero. -/
theorem exists_small_lift {p q : D} {t t' : ℝ} (ht : t ∈ Icc 0 (ℓ p)) (ht' : t' ∈ Icc 0 (ℓ q))
    (h : c.Rel (p, t) (q, t')) : ∃ (n : ℕ) (k : ℤ), n < orderOf π ∧ k ∈ Icc (-2 : ℤ) 2 ∧
      (π ^ n) p = q ∧
      (c.line hℓ p).LineRel t (arcSum π ℓ p n + t' + k * linePeriod π ℓ p) := by
  obtain ⟨n, k, hn, hl⟩ := (c.rel_iff hℓ ht ht').1 h
  have hL := linePeriod_pos hℓ (π := π) p
  set a := n % orderOf π
  have hpa : (π ^ a) p = (π ^ n) p := by simp [a, pow_mod_orderOf]
  set j : ℤ := (n / orderOf π : ℕ) + k
  have e1 : arcSum π ℓ p n = arcSum π ℓ p a +
      (n / orderOf π : ℕ) * linePeriod π ℓ p := by
    conv_lhs => rw [← Nat.mod_add_div n (orderOf π), mul_comm]
    rw [arcSum_add, arcSum_mul_orderOf, linePeriod_pow]
  have hb : arcSum π ℓ p n + t' + k * linePeriod π ℓ p =
      arcSum π ℓ p a + t' + j * linePeriod π ℓ p := by
    simp only [j, Int.cast_add, Int.cast_natCast]
    linarith
  rw [hb] at hl
  have ha : a < orderOf π := Nat.mod_lt _ (orderOf_pos π)
  by_cases hj : j ∈ Icc (-2 : ℤ) 2
  · exact ⟨a, j, ha, hj, hpa.trans hn, hl⟩
  refine ⟨a, 0, ha, by simp, hpa.trans hn, ?_⟩
  obtain ⟨z, hz⟩ := c.exists_height_eq_zero p
  have h0 : 0 ≤ arcSum π ℓ p a := Finset.sum_nonneg fun i _ => (hℓ _).le
  have h1 : arcSum π ℓ p a + t' ≤ linePeriod π ℓ p := by
    have h2 : arcSum π ℓ p (a + 1) ≤ linePeriod π ℓ p := arcSum_mono (d := p) hℓ ha
    rw [arcSum_succ, hpa, hn] at h2
    linarith [ht'.2]
  have h3 : ℓ p ≤ linePeriod π ℓ p := by
    have := arcSum_mono hℓ (d := p) (π := π) (m := 1) (orderOf_pos π)
    simpa [arcSum, linePeriod] using this
  have hzero : c.height p t = 0 := by
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ uIcc t (arcSum π ℓ p a + t' + j * linePeriod π ℓ p),
        c.height p u = 0 := by
      set lo := min t (arcSum π ℓ p a + t' + j * linePeriod π ℓ p)
      refine ⟨toIcoMod hL lo z, ?_, ?_⟩
      · have hm := toIcoMod_mem_Ico hL lo z
        refine ⟨hm.1, hm.2.le.trans ?_⟩
        rcases lt_or_gt_of_ne (show j ≠ 0 from fun e => hj (by simp [e])) with hneg | hpos
        · have : j ≤ -3 := by
            simp only [mem_Icc, not_and, not_le] at hj
            by_contra h4
            have := hj (by omega)
            omega
          have h5 : (j : ℝ) ≤ -3 := by exact_mod_cast this
          have : lo ≤ arcSum π ℓ p a + t' + j * linePeriod π ℓ p := min_le_right _ _
          have := le_max_left t (arcSum π ℓ p a + t' + j * linePeriod π ℓ p)
          nlinarith [ht.1]
        · have : 3 ≤ j := by
            simp only [mem_Icc, not_and, not_le] at hj
            have := hj (by omega)
            omega
          have h5 : (3 : ℝ) ≤ j := by exact_mod_cast this
          have : lo ≤ t := min_le_left _ _
          have := le_max_right t (arcSum π ℓ p a + t' + j * linePeriod π ℓ p)
          nlinarith [ht.2, ht'.1]
      · rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg,
          (c.periodic_height p).int_mul]
        exact hz
    exact le_antisymm (hu0 ▸ hl.2 u hu) (c.height_nonneg _ _)
  have he : c.height p t = c.height p (arcSum π ℓ p a + t' + (0 : ℤ) * linePeriod π ℓ p) := by
    rw [show c.height p t = _ from hl.1]
    change c.height p _ = _
    rw [c.height_lift, c.height_lift]
  exact ⟨he, fun u _ => hzero.le.trans (c.height_nonneg _ _)⟩

include hℓ in
/-- The identifications of two arcs form a closed set. -/
theorem isClosed_setOfPred_rel (p q : D) :
    IsClosed {x : ℝ × ℝ | x.1 ∈ Icc 0 (ℓ p) ∧ x.2 ∈ Icc 0 (ℓ q) ∧
      c.Rel (p, x.1) (q, x.2)} := by
  have key : {x : ℝ × ℝ | x.1 ∈ Icc 0 (ℓ p) ∧ x.2 ∈ Icc 0 (ℓ q) ∧ c.Rel (p, x.1) (q, x.2)} =
      ⋃ nk ∈ {nk ∈ (Finset.range (orderOf π) : Set ℕ) ×ˢ (Icc (-2 : ℤ) 2) |
        (π ^ nk.1) p = q},
        (Icc 0 (ℓ p) ×ˢ Icc 0 (ℓ q)) ∩
          ({x : ℝ × ℝ | c.height p x.1 =
              c.height p (arcSum π ℓ p nk.1 + x.2 + nk.2 * linePeriod π ℓ p)} ∩
            ⋂ s ∈ Icc (0 : ℝ) 1, {x : ℝ × ℝ | c.height p x.1 ≤ c.height p ((1 - s) * x.1 +
              s * (arcSum π ℓ p nk.1 + x.2 + nk.2 * linePeriod π ℓ p))}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_prod, mem_iInter, exists_prop,
      Finset.coe_range, Prod.exists, mem_Iio]
    constructor
    · rintro ⟨h1, h2, h⟩
      obtain ⟨n, k, hn, hk, hpq, hl⟩ := c.exists_small_lift hℓ h1 h2 h
      refine ⟨n, k, ⟨⟨hn, hk⟩, hpq⟩, ⟨h1, h2⟩, hl.1, fun s hs => hl.2 _ ?_⟩
      rw [← segment_eq_uIcc]
      exact ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩
    · rintro ⟨n, k, ⟨-, hpq⟩, ⟨h1, h2⟩, he, hmin⟩
      refine ⟨h1, h2, (c.rel_iff hℓ h1 h2).2 ⟨n, k, hpq, he, fun u hu => ?_⟩⟩
      rw [← segment_eq_uIcc] at hu
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
      have := hmin b ⟨hb, by linarith⟩
      rwa [show 1 - b = a by linarith] at this
  rw [key]
  have hcont : Continuous (c.height p) := (c.line hℓ p).continuous_f
  refine Set.Finite.isClosed_biUnion
    ((((Finset.range (orderOf π)).finite_toSet.prod (finite_Icc _ _))).subset fun _ h => h.1)
    fun nk _ => (isClosed_Icc.prod isClosed_Icc).inter (.inter ?_ ?_)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_biInter fun s _ => isClosed_le (by fun_prop) (by fun_prop)

include hℓ in
/-- A point is identified with finitely many points of an arc. -/
theorem finite_setOfPred_rel {p : D} {t : ℝ} (ht : t ∈ Icc 0 (ℓ p)) (q : D) :
    {t' | t' ∈ Icc 0 (ℓ q) ∧ c.Rel (p, t) (q, t')}.Finite := by
  refine ((c.line hℓ q).finite_level (c.height p t) 0 (ℓ q)).subset ?_
  rintro t' ⟨ht', h⟩
  obtain ⟨n, k, rfl, hl⟩ := (c.rel_iff hℓ ht ht').1 h
  exact ⟨ht', (c.height_lift p n k t').symm.trans hl.1.symm⟩

end Contour

end Surface

end
