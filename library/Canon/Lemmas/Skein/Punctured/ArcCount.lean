/-
Counting the arcs of a curve in normal position.
-/
import Canon.Lemmas.Skein.Punctured.Chords

/-!
# Counting the arcs of a curve in normal position

A curve in normal position with `N` wall points is cut by the walls into `N` arcs in one period,
the arc number `k` running from the parameter `k / N` to the parameter `(k + 1) / N`.  Every wall
point lies on a vertical or on a horizontal wall, not on both, since the curve avoids the lattice;
and counting the ends of the arcs on the vertical and on the horizontal walls gives two linear
relations between the numbers of arcs of each kind and the numbers of wall points.

## Main results

* `Skein.Punctured.IsNormal.pointCount_add`: the wall points are of two kinds.
* `Skein.Punctured.IsNormal.two_mul_pointCount_isVert`,
  `Skein.Punctured.IsNormal.two_mul_pointCount_isHoriz`: the ends of the arcs on the vertical
  walls and on the horizontal walls, counted twice.
-/

noncomputable section

namespace Skein.Punctured

open Set

variable {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-! ### Wall points -/

/-- A wall point of a lifted curve lies on a horizontal wall exactly when it does not lie on a
vertical wall. -/
theorem IsPLoop.isHoriz_iff_not_isVert (hc : IsPLoop c w) {s : ℝ} (hs : IsWall c s) :
    IsHoriz c s ↔ ¬ IsVert c s :=
  ⟨fun hh hv => hc.not_isVert_and_isHoriz s ⟨hv, hh⟩, fun hv => hs.resolve_left hv⟩

/-- Translating the parameter by one period does not change the kind of wall on which a point of
a lifted curve lies: vertical walls. -/
theorem IsPLoop.isVert_add_one (hc : IsPLoop c w) (s : ℝ) : IsVert c (s + 1) ↔ IsVert c s := by
  simp only [IsVert, hc.2.1 s, Prod.fst_add]
  exact ⟨fun ⟨m, hm⟩ => ⟨m - w.1, by push_cast; linarith⟩,
    fun ⟨m, hm⟩ => ⟨m + w.1, by push_cast; linarith⟩⟩

/-- Translating the parameter by one period does not change the kind of wall on which a point of
a lifted curve lies: horizontal walls. -/
theorem IsPLoop.isHoriz_add_one (hc : IsPLoop c w) (s : ℝ) :
    IsHoriz c (s + 1) ↔ IsHoriz c s := by
  simp only [IsHoriz, hc.2.1 s, Prod.snd_add]
  exact ⟨fun ⟨m, hm⟩ => ⟨m - w.2, by push_cast; linarith⟩,
    fun ⟨m, hm⟩ => ⟨m + w.2, by push_cast; linarith⟩⟩

/-- Both ends of the arc number `k` of a curve in normal position with `N` wall points, the
parameters `k / N` and `(k + 1) / N`, are wall parameters. -/
theorem IsNormal.isWall_natCast_div (h : IsNormal N c w) (k : ℕ) :
    IsWall c ((k : ℝ) / N) ∧ IsWall c (((k : ℝ) + 1) / N) := by
  have h1 := h.isWall_div (k : ℤ)
  have h2 := h.isWall_add_one_div (k : ℤ)
  rw [Int.cast_natCast] at h1 h2
  exact ⟨h1, h2⟩

/-! ### The kinds of arcs -/

/-- An arc of a lifted curve goes round a corner of its square, of one kind or of the other,
exactly when it joins a vertical and a horizontal wall: its end points then have different
abscissas and different ordinates, because the curve avoids the lattice. -/
theorem IsPLoop.isAlpha_or_isBeta_iff (hc : IsPLoop c w) (a b : ℝ) :
    IsAlpha c a b ∨ IsBeta c a b ↔ IsVert c a ∧ IsHoriz c b ∨ IsHoriz c a ∧ IsVert c b := by
  constructor
  · rintro (h | h) <;> exact h.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩
  · rintro (⟨hva, hhb⟩ | ⟨hha, hvb⟩)
    · have h1 : (c b).1 - (c a).1 ≠ 0 := fun h0 => by
        obtain ⟨m, hm⟩ := hva
        exact hc.not_isVert_and_isHoriz b ⟨⟨m, by linarith⟩, hhb⟩
      have h2 : (c a).2 - (c b).2 ≠ 0 := fun h0 => by
        obtain ⟨m, hm⟩ := hhb
        exact hc.not_isVert_and_isHoriz a ⟨hva, ⟨m, by linarith⟩⟩
      rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with h3 | h3
      · exact Or.inr (Or.inl ⟨hva, hhb, h3⟩)
      · exact Or.inl (Or.inl ⟨hva, hhb, h3⟩)
    · have h1 : (c a).1 - (c b).1 ≠ 0 := fun h0 => by
        obtain ⟨m, hm⟩ := hvb
        exact hc.not_isVert_and_isHoriz a ⟨⟨m, by linarith⟩, hha⟩
      have h2 : (c b).2 - (c a).2 ≠ 0 := fun h0 => by
        obtain ⟨m, hm⟩ := hha
        exact hc.not_isVert_and_isHoriz b ⟨hvb, ⟨m, by linarith⟩⟩
      rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with h3 | h3
      · exact Or.inr (Or.inr ⟨hha, hvb, h3⟩)
      · exact Or.inl (Or.inr ⟨hha, hvb, h3⟩)

/-- An arc of a lifted curve does not go round a corner of each of the two kinds. -/
theorem IsPLoop.not_isAlpha_and_isBeta (hc : IsPLoop c w) (a b : ℝ) :
    ¬ (IsAlpha c a b ∧ IsBeta c a b) := by
  rintro ⟨h1 | h1, h2 | h2⟩
  · exact lt_asymm h1.2.2 h2.2.2
  · exact hc.not_isVert_and_isHoriz a ⟨h1.1, h2.1⟩
  · exact hc.not_isVert_and_isHoriz a ⟨h2.1, h1.1⟩
  · exact lt_asymm h1.2.2 h2.2.2

open Classical in
/-- Arc by arc: an arc of a lifted curve between two wall points is of exactly one of the four
kinds; it has two ends on vertical walls if it joins two vertical walls, one if it goes round a
corner and none if it joins two horizontal walls, and likewise for the horizontal walls. -/
theorem IsPLoop.arc_count (hc : IsPLoop c w) {a b : ℝ} (ha : IsWall c a) (hb : IsWall c b) :
    ((if IsVV c a b then 1 else 0) + (if IsHH c a b then 1 else 0) +
        (if IsAlpha c a b then 1 else 0) + (if IsBeta c a b then 1 else 0) = 1) ∧
      ((if IsVert c a then 1 else 0) + (if IsVert c b then 1 else 0) =
        2 * (if IsVV c a b then 1 else 0) + (if IsAlpha c a b then 1 else 0) +
          (if IsBeta c a b then 1 else 0)) ∧
      ((if IsHoriz c a then 1 else 0) + (if IsHoriz c b then 1 else 0) =
        2 * (if IsHH c a b then 1 else 0) + (if IsAlpha c a b then 1 else 0) +
          (if IsBeta c a b then 1 else 0)) := by
  have hha := hc.isHoriz_iff_not_isVert ha
  have hhb := hc.isHoriz_iff_not_isVert hb
  have hAB := hc.isAlpha_or_isBeta_iff a b
  have hnAB := hc.not_isAlpha_and_isBeta a b
  by_cases hva : IsVert c a <;> by_cases hvb : IsVert c b <;>
    by_cases hA : IsAlpha c a b <;> by_cases hB : IsBeta c a b <;>
    simp_all [IsVV, IsHH]

/-! ### The counts -/

/-- Every wall point lies on a vertical or on a horizontal wall, not on both. -/
theorem IsNormal.pointCount_add (h : IsNormal N c w) :
    pointCount N (IsVert c) + pointCount N (IsHoriz c) = N := by
  classical
  have hfilter : (Finset.range N).filter (fun k : ℕ => IsHoriz c ((k : ℝ) / N)) =
      (Finset.range N).filter fun k : ℕ => ¬ IsVert c ((k : ℝ) / N) := by
    refine Finset.filter_congr fun k _ => ?_
    have h1 := h.isWall_div (k : ℤ)
    rw [Int.cast_natCast] at h1
    exact h.2.1.isHoriz_iff_not_isVert h1
  simp only [pointCount]
  rw [hfilter, Finset.card_filter_add_card_filter_not, Finset.card_range]

/-- A property of real parameters which holds at `1` exactly when it holds at `0` holds at as
many of the parameters `(k + 1) / N` as of the parameters `k / N`, `0 ≤ k < N`. -/
theorem sum_ite_add_one_div (hN : N ≠ 0) {P : ℝ → Prop} [DecidablePred P] (hP : P 1 ↔ P 0) :
    ∑ k ∈ Finset.range N, (if P (((k : ℝ) + 1) / N) then 1 else 0) =
      ∑ k ∈ Finset.range N, if P ((k : ℝ) / N) then 1 else 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h1 := Finset.sum_range_succ (fun k : ℕ => if P ((k : ℝ) / N) then 1 else 0) N
  have h2 := Finset.sum_range_succ' (fun k : ℕ => if P ((k : ℝ) / N) then 1 else 0) N
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, div_self hN'] at h1 h2
  have h3 : (if P 1 then 1 else 0) = if P 0 then 1 else 0 := by simp only [hP]
  omega

/-- Counting the ends of the arcs on the vertical walls. -/
theorem IsNormal.two_mul_pointCount_isVert (h : IsNormal N c w) :
    2 * pointCount N (IsVert c) =
      2 * arcCount N (IsVV c) + arcCount N (IsAlpha c) + arcCount N (IsBeta c) := by
  classical
  have hshift := sum_ite_add_one_div h.1.ne' (P := IsVert c)
    (by simpa using h.2.1.isVert_add_one 0)
  simp only [pointCount, arcCount, Finset.card_filter]
  rw [two_mul]
  nth_rewrite 2 [← hshift]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ =>
    (h.2.1.arc_count (h.isWall_natCast_div k).1 (h.isWall_natCast_div k).2).2.1

/-- Counting the ends of the arcs on the horizontal walls. -/
theorem IsNormal.two_mul_pointCount_isHoriz (h : IsNormal N c w) :
    2 * pointCount N (IsHoriz c) =
      2 * arcCount N (IsHH c) + arcCount N (IsAlpha c) + arcCount N (IsBeta c) := by
  classical
  have hshift := sum_ite_add_one_div h.1.ne' (P := IsHoriz c)
    (by simpa using h.2.1.isHoriz_add_one 0)
  simp only [pointCount, arcCount, Finset.card_filter]
  rw [two_mul]
  nth_rewrite 2 [← hshift]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ =>
    (h.2.1.arc_count (h.isWall_natCast_div k).1 (h.isWall_natCast_div k).2).2.2

end Skein.Punctured
