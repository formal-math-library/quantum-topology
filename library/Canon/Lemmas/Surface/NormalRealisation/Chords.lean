/-
The straight chords of a triangle with given corner numbers.
-/
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The chords of a triangle with given corner numbers

For the realisation of corner numbers by a normal multicurve of an ideal triangulation.  Let
`x 0`, `x 1`, `x 2` be natural numbers, the *corner numbers* of a triangle.  The side `j` of the
triangle, from the vertex `j` to the vertex `j + 1`, carries `x j + x (j + 1)` points, equally
spaced; the point of rank `m` has the parameter `(m + 1) / (x j + x (j + 1) + 1)`.  For `i < x j`
the chord `(j, i)` is the straight segment from the point of the side `j + 2` to the point of the
side `j` which are the `i`-th points of these sides counted from the vertex `j`: the `i`-th arc
around the vertex `j`.

The chords lie in the ideal triangle, in the open triangle except for their ends, they are
pairwise disjoint, and every one of the points of the sides is an end of exactly one chord.  The
rule `τ ↦ 1 - τ` which glues two sides of faces of an ideal triangulation carries the point of
rank `m` of a side with `N` points to the point of rank `N - 1 - m`.

## Main definitions

* `Surface.rankParam N m`: the parameter of the point of rank `m` among `N` points of a side.
* `Surface.sideNumber x j`: the number `x j + x (j + 1)` of points of the side `j`.
* `Surface.chord x j i`: the chord `(j, i)`, an affine path parametrised by `[0, 1]`.

## Main statements

* `Surface.chord_zero`, `Surface.chord_one`: the ends of a chord.
* `Surface.chord_pos`, `Surface.chord_mem_idealTriangle`: a chord runs in the open triangle
  between its ends.
* `Surface.chord_eq_chord_iff`: two points of chords coincide only if they are the same point
  of the same chord.
* `Surface.segment_eq_image_chord`: a chord is the segment between its ends.
* `Surface.sideAt_rankParam_eq_chord_one`, `Surface.sideAt_rankParam_eq_chord_zero`: every point
  of a side is an end of a chord.
* `Surface.chord_apply_add_two_eq_zero_iff`: a chord meets the sides only at its ends.
-/

open Set

namespace Surface

/-! ### Equally spaced points of a side -/

/-- The parameter of the point of rank `m` among `N` equally spaced points of a side:
`(m + 1) / (N + 1)`. -/
noncomputable def rankParam (N m : ℕ) : ℝ :=
  (m + 1) / (N + 1)

/-- The parameter of an equally spaced point of a side is positive. -/
theorem rankParam_pos (N m : ℕ) : 0 < rankParam N m := by
  unfold rankParam
  positivity

/-- The parameter of the point of rank `m < N` among `N` equally spaced points is less than `1`. -/
theorem rankParam_lt_one {N m : ℕ} (h : m < N) : rankParam N m < 1 := by
  unfold rankParam
  rw [div_lt_one (by positivity)]
  exact_mod_cast Nat.succ_lt_succ h

/-- The parameter of the point of rank `m < N` among `N` equally spaced points lies in the open
interval `(0, 1)`. -/
theorem rankParam_mem_Ioo {N m : ℕ} (h : m < N) : rankParam N m ∈ Ioo (0 : ℝ) 1 :=
  ⟨rankParam_pos N m, rankParam_lt_one h⟩

/-- The parameters of the points of a side increase with the rank. -/
theorem rankParam_strictMono (N : ℕ) : StrictMono (rankParam N) := by
  intro m m' h
  unfold rankParam
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Nat.succ_lt_succ h

/-- Among `N` equally spaced points, a point has the smaller parameter exactly when it has the
smaller rank. -/
theorem rankParam_lt_rankParam_iff {N m m' : ℕ} : rankParam N m < rankParam N m' ↔ m < m' :=
  (rankParam_strictMono N).lt_iff_lt

/-- Equally spaced points of different ranks have different parameters. -/
theorem rankParam_injective (N : ℕ) : Function.Injective (rankParam N) :=
  (rankParam_strictMono N).injective

/-- The gluing `τ ↦ 1 - τ` of two sides reverses the ranks: it carries the point of rank `m`
among `N` points to the point of rank `N - 1 - m`. -/
theorem one_sub_rankParam {N m : ℕ} (h : m < N) :
    1 - rankParam N m = rankParam N (N - 1 - m) := by
  unfold rankParam
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have hc : ((N - 1 - m : ℕ) : ℝ) = (N : ℝ) - 1 - m := by
    have h1 : N - 1 - m + m + 1 = N := by omega
    have h2 : ((N - 1 - m : ℕ) : ℝ) + m + 1 = N := by exact_mod_cast h1
    linarith
  rw [hc]
  field_simp
  ring

/-- The points of a side with `N` points are those of its points whose parameter is a multiple
of `1 / (N + 1)`: a point whose rank is not below `N` is not in the open side. -/
theorem one_le_rankParam {N m : ℕ} (h : N ≤ m) : 1 ≤ rankParam N m := by
  unfold rankParam
  rw [one_le_div (by positivity)]
  exact_mod_cast Nat.succ_le_succ h

/-! ### The chords -/

/-- The number of points on the side `j` of a triangle with the corner numbers `x`: the arcs
around the vertex `j` and the arcs around the vertex `j + 1` end on this side. -/
def sideNumber (x : Fin 3 → ℕ) (j : Fin 3) : ℕ :=
  x j + x (j + 1)

/-- The number of points on the side `j + 2` is `x (j + 2) + x j`. -/
theorem sideNumber_add_two (x : Fin 3 → ℕ) (j : Fin 3) :
    sideNumber x (j + 2) = x (j + 2) + x j := by
  have : j + 2 + 1 = j := by fin_cases j <;> rfl
  rw [sideNumber, this]

/-- An index below the corner number at the vertex `j` is below the number of points on the side
`j`. -/
theorem lt_sideNumber {x : Fin 3 → ℕ} {j : Fin 3} {i : ℕ} (h : i < x j) : i < sideNumber x j :=
  lt_of_lt_of_le h (Nat.le_add_right _ _)

/-- An index below the corner number at the vertex `j` is below the number of points on the side `j
+ 2`. -/
theorem lt_sideNumber_add_two {x : Fin 3 → ℕ} {j : Fin 3} {i : ℕ} (h : i < x j) :
    i < sideNumber x (j + 2) := by
  rw [sideNumber_add_two]
  exact lt_of_lt_of_le h (Nat.le_add_left _ _)

/-- The chord `(j, i)` of a triangle with the corner numbers `x`: the affine path, parametrised
by `[0, 1]`, from the point of the side `j + 2` to the point of the side `j` which are the
`i`-th points of these sides counted from the vertex `j`.  On the side `j + 2`, which ends at
the vertex `j`, this is the point of rank `i` counted backwards, at the parameter
`1 - rankParam _ i`; on the side `j`, which starts at the vertex `j`, it is the point of rank
`i`. -/
noncomputable def chord (x : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) (s : ℝ) : Fin 3 → ℝ :=
  (1 - s) • sideAt (j + 2) (1 - rankParam (sideNumber x (j + 2)) i) +
    s • sideAt j (rankParam (sideNumber x j) i)

variable {x : Fin 3 → ℕ} {j j' : Fin 3} {i i' : ℕ} {s s' : ℝ}

/-- A chord starts at a point of the side `j + 2`. -/
@[simp]
theorem chord_zero (x : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) :
    chord x j i 0 = sideAt (j + 2) (1 - rankParam (sideNumber x (j + 2)) i) := by
  simp [chord]

/-- A chord ends at a point of the side `j`. -/
@[simp]
theorem chord_one (x : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) :
    chord x j i 1 = sideAt j (rankParam (sideNumber x j) i) := by
  simp [chord]

/-- The start of the chord `(j, i)` is the point of rank `sideNumber x (j + 2) - 1 - i` of the
side `j + 2`. -/
theorem chord_zero_eq_rank (hi : i < x j) :
    chord x j i 0 =
      sideAt (j + 2) (rankParam (sideNumber x (j + 2)) (sideNumber x (j + 2) - 1 - i)) := by
  rw [chord_zero, one_sub_rankParam (lt_sideNumber_add_two hi)]

/-- The coordinate at the vertex `k` of a point of the side `k + 2`, which ends at this
vertex. -/
theorem sideAt_add_two_apply_self (k : Fin 3) (t : ℝ) : sideAt (k + 2) t k = t := by
  fin_cases k <;> simp [sideAt]

/-- The coordinate at the vertex `k + 1` of a point of the side `k + 2`, which lies opposite to
this vertex. -/
theorem sideAt_add_two_apply_add_one (k : Fin 3) (t : ℝ) : sideAt (k + 2) t (k + 1) = 0 := by
  fin_cases k <;> simp [sideAt]

/-- The coordinate at the vertex `k + 2` of a point of the side `k + 2`, which starts at this
vertex. -/
theorem sideAt_add_two_apply_add_two (k : Fin 3) (t : ℝ) :
    sideAt (k + 2) t (k + 2) = 1 - t :=
  sideAt_self (k + 2) t

/-- The coordinate of a point of the chord `(j, i)` at the vertex `j + 1`. -/
theorem chord_apply_add_one (x : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) (s : ℝ) :
    chord x j i s (j + 1) = s * rankParam (sideNumber x j) i := by
  simp [chord, sideAt_add_two_apply_add_one]

/-- The coordinate of a point of the chord `(j, i)` at the vertex `j + 2`. -/
theorem chord_apply_add_two (x : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) (s : ℝ) :
    chord x j i s (j + 2) = (1 - s) * rankParam (sideNumber x (j + 2)) i := by
  simp [chord]

/-- The coordinate of a point of the chord `(j, i)` at the vertex `j`. -/
theorem chord_apply_self (x : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) (s : ℝ) :
    chord x j i s j = 1 - (1 - s) * rankParam (sideNumber x (j + 2)) i -
      s * rankParam (sideNumber x j) i := by
  simp only [chord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sideAt_add_two_apply_self,
    sideAt_self]
  ring

/-- The coordinates of a point of a chord have sum `1`. -/
theorem chord_sum (x : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) (s : ℝ) :
    chord x j i s j + chord x j i s (j + 1) + chord x j i s (j + 2) = 1 := by
  rw [chord_apply_self, chord_apply_add_one, chord_apply_add_two]
  ring

/-! ### The chords run in the open triangle -/

/-- The coordinate of a point of the chord `(j, i)` at the vertex `j` is positive, at the ends
of the chord too. -/
theorem chord_apply_self_pos (hi : i < x j) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < chord x j i s j := by
  have hu := rankParam_lt_one (lt_sideNumber_add_two hi)
  have hv := rankParam_lt_one (lt_sideNumber hi)
  have hu0 := rankParam_pos (sideNumber x (j + 2)) i
  have hv0 := rankParam_pos (sideNumber x j) i
  rw [chord_apply_self]
  rcases hs.1.eq_or_lt with rfl | h0
  · simpa using hu
  · nlinarith [mul_le_mul_of_nonneg_left hu.le (sub_nonneg.2 hs.2), mul_lt_mul_of_pos_left hv h0]

/-- Every index of `Fin 3` is `j`, `j + 1` or `j + 2`. -/
theorem fin_three_eq_or (j k : Fin 3) : k = j ∨ k = j + 1 ∨ k = j + 2 := by
  fin_cases j <;> fin_cases k <;> simp

/-- Between its ends a chord runs in the open triangle. -/
theorem chord_pos (hi : i < x j) (hs : s ∈ Ioo (0 : ℝ) 1) (k : Fin 3) : 0 < chord x j i s k := by
  rcases fin_three_eq_or j k with rfl | rfl | rfl
  · exact chord_apply_self_pos hi ⟨hs.1.le, hs.2.le⟩
  · rw [chord_apply_add_one]
    exact mul_pos hs.1 (rankParam_pos _ _)
  · rw [chord_apply_add_two]
    exact mul_pos (sub_pos.2 hs.2) (rankParam_pos _ _)

/-- The chords lie in the ideal triangle. -/
theorem chord_mem_idealTriangle (hi : i < x j) (hs : s ∈ Icc (0 : ℝ) 1) :
    chord x j i s ∈ idealTriangle := by
  rcases hs.1.eq_or_lt with rfl | h0
  · rw [chord_zero_eq_rank hi]
    have hlt : sideNumber x (j + 2) - 1 - i < sideNumber x (j + 2) := by
      have := lt_sideNumber_add_two hi
      omega
    exact sideAt_mem _ (rankParam_pos _ _) (rankParam_lt_one hlt)
  rcases hs.2.eq_or_lt with rfl | h1
  · rw [chord_one]
    exact sideAt_mem _ (rankParam_pos _ _) (rankParam_lt_one (lt_sideNumber hi))
  rw [mem_idealTriangle_iff]
  have hpos := chord_pos hi ⟨h0, h1⟩
  have hsum : chord x j i s 0 + chord x j i s 1 + chord x j i s 2 = 1 := by
    have := chord_sum x j i s
    fin_cases j <;> simp at this ⊢ <;> linarith
  refine ⟨fun k => (hpos k).le, hsum, fun k hk => ?_⟩
  have h0' := hpos 0
  have h1' := hpos 1
  have h2' := hpos 2
  fin_cases k <;> simp at hk <;> linarith

/-- A chord meets the sides of the triangle only at its two ends: at the parameter `1` on the
side `j`, and at the parameter `0` on the side `j + 2`. -/
theorem chord_apply_add_two_eq_zero_iff (hi : i < x j) (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin 3) :
    chord x j i s (k + 2) = 0 ↔ (k = j ∧ s = 1) ∨ (k = j + 2 ∧ s = 0) := by
  have h12 : j ≠ j + 2 := by fin_cases j <;> decide
  have h11 : j + 1 ≠ j := by fin_cases j <;> decide
  have h112 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
  rcases fin_three_eq_or j k with rfl | rfl | rfl
  · rw [chord_apply_add_two]
    simp only [mul_eq_zero, (rankParam_pos _ _).ne', or_false, true_and, h12, false_and]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · have e : j + 1 + 2 = j := by fin_cases j <;> rfl
    rw [e]
    simp only [h11, h112, false_and, or_self, iff_false]
    exact (chord_apply_self_pos hi hs).ne'
  · have e : j + 2 + 2 = j + 1 := by fin_cases j <;> rfl
    rw [e, chord_apply_add_one]
    simp [(rankParam_pos _ _).ne', h12.symm]

/-! ### The chords are pairwise disjoint -/

/-- A chord is an injective path. -/
theorem chord_injective (x : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) : Function.Injective (chord x j i) := by
  intro s s' h
  have h1 := congrFun h (j + 1)
  rw [chord_apply_add_one, chord_apply_add_one] at h1
  exact mul_right_cancel₀ (rankParam_pos _ _).ne' h1

/-- The line of the chord `(j, i)`: an equation satisfied by the coordinates at the vertices
`j + 1` and `j + 2` of the points of this chord. -/
theorem chord_line (x : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) (s : ℝ) :
    rankParam (sideNumber x (j + 2)) i * chord x j i s (j + 1) +
      rankParam (sideNumber x j) i * chord x j i s (j + 2) =
      rankParam (sideNumber x (j + 2)) i * rankParam (sideNumber x j) i := by
  rw [chord_apply_add_one, chord_apply_add_two]
  ring

/-- Another chord around the same vertex does not meet the line of the chord `(j, i)`. -/
theorem chord_line_ne_of_ne (x : Fin 3 → ℕ) (j : Fin 3) (hii' : i ≠ i')
    (hs' : s' ∈ Icc (0 : ℝ) 1) :
    rankParam (sideNumber x (j + 2)) i * chord x j i' s' (j + 1) +
      rankParam (sideNumber x j) i * chord x j i' s' (j + 2) ≠
      rankParam (sideNumber x (j + 2)) i * rankParam (sideNumber x j) i := by
  rw [chord_apply_add_one, chord_apply_add_two]
  have hu := rankParam_pos (sideNumber x (j + 2)) i
  have hv := rankParam_pos (sideNumber x j) i
  have hu' := rankParam_pos (sideNumber x (j + 2)) i'
  have hv' := rankParam_pos (sideNumber x j) i'
  rcases lt_or_gt_of_ne hii' with h | h
  · have h1 := (rankParam_strictMono (sideNumber x (j + 2))) h
    have h2 := (rankParam_strictMono (sideNumber x j)) h
    refine ne_of_gt ?_
    rcases hs'.1.eq_or_lt with rfl | h0
    · nlinarith
    · nlinarith [mul_pos h0 (mul_pos hu (sub_pos.2 h2)),
        mul_nonneg (sub_nonneg.2 hs'.2) (mul_nonneg hv.le (sub_nonneg.2 h1.le))]
  · have h1 := (rankParam_strictMono (sideNumber x (j + 2))) h
    have h2 := (rankParam_strictMono (sideNumber x j)) h
    refine ne_of_lt ?_
    rcases hs'.1.eq_or_lt with rfl | h0
    · nlinarith
    · nlinarith [mul_pos h0 (mul_pos hu (sub_pos.2 h2)),
        mul_nonneg (sub_nonneg.2 hs'.2) (mul_nonneg hv.le (sub_nonneg.2 h1.le))]

/-- The points of ranks `i` and `i'` counted from the two ends of a side with `N` points are
different points, in this order, if `i + i' + 1 < N`. -/
theorem rankParam_add_lt_one {N i i' : ℕ} (h : i + i' + 1 < N) :
    rankParam N i + rankParam N i' < 1 := by
  unfold rankParam
  rw [← add_div, div_lt_one (by positivity)]
  have : ((i + i' + 1 : ℕ) : ℝ) < N := by exact_mod_cast h
  push_cast at this
  linarith

/-- A chord around the vertex `j + 1` lies strictly beyond the line of a chord around the vertex
`j`. -/
theorem chord_line_lt_of_add_one (hi : i < x j) (hi' : i' < x (j + 1))
    (hs' : s' ∈ Icc (0 : ℝ) 1) :
    rankParam (sideNumber x (j + 2)) i * rankParam (sideNumber x j) i <
      rankParam (sideNumber x (j + 2)) i * chord x (j + 1) i' s' (j + 1) +
        rankParam (sideNumber x j) i * chord x (j + 1) i' s' (j + 2) := by
  have e : j + 1 + 2 = j := by fin_cases j <;> rfl
  have e' : j + 2 = j + 1 + 1 := by fin_cases j <;> rfl
  have h1 : chord x (j + 1) i' s' (j + 1) = 1 - (1 - s') * rankParam (sideNumber x j) i' -
      s' * rankParam (sideNumber x (j + 1)) i' := by
    rw [chord_apply_self, e]
  have h2 : chord x (j + 1) i' s' (j + 2) = s' * rankParam (sideNumber x (j + 1)) i' := by
    conv_lhs => rw [e', chord_apply_add_one]
  rw [h1, h2]
  have hu := rankParam_mem_Ioo (lt_sideNumber_add_two hi)
  have hv := rankParam_mem_Ioo (lt_sideNumber hi)
  have hv' : rankParam (sideNumber x (j + 1)) i' ∈ Ioo (0 : ℝ) 1 :=
    rankParam_mem_Ioo (lt_sideNumber hi')
  have hsum : rankParam (sideNumber x j) i + rankParam (sideNumber x j) i' < 1 := by
    refine rankParam_add_lt_one ?_
    unfold sideNumber
    omega
  set u := rankParam (sideNumber x (j + 2)) i
  set v := rankParam (sideNumber x j) i
  set u' := rankParam (sideNumber x j) i'
  set v' := rankParam (sideNumber x (j + 1)) i'
  have key : u * (1 - (1 - s') * u' - s' * v') + v * (s' * v') - u * v =
      u * (1 - s') * (1 - v - u') + s' * ((1 - u) * (v * v') + u * ((1 - v) * (1 - v'))) := by
    ring
  have hA : 0 < (1 - u) * (v * v') + u * ((1 - v) * (1 - v')) :=
    add_pos (mul_pos (sub_pos.2 hu.2) (mul_pos hv.1 hv'.1))
      (mul_pos hu.1 (mul_pos (sub_pos.2 hv.2) (sub_pos.2 hv'.2)))
  have hB : 0 < u * (1 - v - u') := mul_pos hu.1 (by linarith)
  have hpos : 0 < u * (1 - s') * (1 - v - u') +
      s' * ((1 - u) * (v * v') + u * ((1 - v) * (1 - v'))) := by
    rcases hs'.1.eq_or_lt with rfl | h0
    · simpa using hB
    · have h3 : 0 ≤ u * (1 - s') * (1 - v - u') := by
        have : u * (1 - s') * (1 - v - u') = (1 - s') * (u * (1 - v - u')) := by ring
        rw [this]
        exact mul_nonneg (sub_nonneg.2 hs'.2) hB.le
      linarith [mul_pos h0 hA]
  linarith

/-- **The chords are pairwise disjoint.**  Two different chords of a triangle with given corner
numbers have no common point. -/
theorem chord_ne_chord_of_ne (hi : i < x j) (hi' : i' < x j') (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : (j, i) ≠ (j', i')) : chord x j i s ≠ chord x j' i' s' := by
  intro heq
  rcases fin_three_eq_or j j' with rfl | rfl | h2
  · have hii' : i ≠ i' := fun e => h (by rw [e])
    refine chord_line_ne_of_ne x j' hii' hs' ?_
    rw [← heq]
    exact chord_line x j' i s
  · have h1 := chord_line_lt_of_add_one hi hi' hs'
    rw [← heq, chord_line] at h1
    exact lt_irrefl _ h1
  · have hj : j = j' + 1 := by
      rw [h2]
      fin_cases j <;> rfl
    subst hj
    have h1 := chord_line_lt_of_add_one hi' hi hs
    rw [heq, chord_line] at h1
    exact lt_irrefl _ h1

/-- Two points of chords coincide only if they are the same point of the same chord. -/
theorem chord_eq_chord_iff (hi : i < x j) (hi' : i' < x j') (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) :
    chord x j i s = chord x j' i' s' ↔ j = j' ∧ i = i' ∧ s = s' := by
  constructor
  · intro h
    by_cases hne : (j, i) = (j', i')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
      exact ⟨rfl, rfl, chord_injective x j i h⟩
    · exact absurd h (chord_ne_chord_of_ne hi hi' hs hs' hne)
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- A chord is the segment between its two ends. -/
theorem segment_eq_image_chord (x : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) :
    segment ℝ (sideAt j (rankParam (sideNumber x j) i))
      (sideAt (j + 2) (1 - rankParam (sideNumber x (j + 2)) i)) = chord x j i '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a, ⟨ha, by linarith⟩, ?_⟩
    have hb' : b = 1 - a := by linarith
    rw [hb', chord, add_comm]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, 1 - s, hs.1, sub_nonneg.2 hs.2, by ring, by rw [chord, add_comm]⟩

/-! ### Every point of a side is an end of a chord -/

/-- The points of the side `k` of rank below `x k` are the ends of the chords around the vertex
`k`. -/
theorem sideAt_rankParam_eq_chord_one (x : Fin 3 → ℕ) (k : Fin 3) (m : ℕ) :
    sideAt k (rankParam (sideNumber x k) m) = chord x k m 1 :=
  (chord_one x k m).symm

/-- The rank, counted from the vertex `k + 1`, of a point of the side `k` whose rank is at least
`x k`, is below `x (k + 1)`. -/
theorem sideNumber_sub_lt {k : Fin 3} {m : ℕ} (hm : x k ≤ m) (hm' : m < sideNumber x k) :
    sideNumber x k - 1 - m < x (k + 1) := by
  unfold sideNumber at hm' ⊢
  omega

/-- The points of the side `k` of rank at least `x k` are the starts of the chords around the
vertex `k + 1`. -/
theorem sideAt_rankParam_eq_chord_zero {k : Fin 3} {m : ℕ} (hm' : m < sideNumber x k) :
    sideAt k (rankParam (sideNumber x k) m) = chord x (k + 1) (sideNumber x k - 1 - m) 0 := by
  have e : k + 1 + 2 = k := by fin_cases k <;> rfl
  rw [chord_zero, e, one_sub_rankParam (by omega)]
  congr 2
  omega

/-- The points of the chords on the side `k` are the `sideNumber x k` equally spaced points of
this side. -/
theorem exists_chord_eq_iff (x : Fin 3 → ℕ) (k : Fin 3) (y : Fin 3 → ℝ) :
    (∃ j i, i < x j ∧ ∃ s ∈ Icc (0 : ℝ) 1, chord x j i s = y ∧ y (k + 2) = 0) ↔
      ∃ m < sideNumber x k, y = sideAt k (rankParam (sideNumber x k) m) := by
  constructor
  · rintro ⟨j, i, hi, s, hs, rfl, h0⟩
    rcases (chord_apply_add_two_eq_zero_iff hi hs k).1 h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, lt_sideNumber hi, chord_one x k i⟩
    · refine ⟨sideNumber x (j + 2) - 1 - i, ?_, chord_zero_eq_rank hi⟩
      have := lt_sideNumber_add_two hi
      omega
  · rintro ⟨m, hm, rfl⟩
    by_cases hmk : m < x k
    · exact ⟨k, m, hmk, 1, ⟨zero_le_one, le_rfl⟩, chord_one x k m, sideAt_add_two _ _⟩
    · exact ⟨k + 1, sideNumber x k - 1 - m, sideNumber_sub_lt (not_lt.1 hmk) hm, 0,
        ⟨le_rfl, zero_le_one⟩, (sideAt_rankParam_eq_chord_zero hm).symm, sideAt_add_two _ _⟩

end Surface
