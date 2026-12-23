/-
Mellit's identity between `h₊`, the area squares and the crossing numbers of a rational Dyck path.
-/
import Canon.Lemmas.TorusLinkHomology.DyckPathCalculus

/-!
# Crossing numbers over the area squares of a Dyck path

For coprime `m` and `n` and an `(m, n)`-Dyck path `π`, the number `h₊(π)` and the crossing numbers
`k` of the lower right corners of the unit squares between `π` and the diagonal add up to
`(m - 1) * (n - 1) / 2` (`RationalDyck.hPlus_add_sum_kLine`).

A pair formed by a horizontal step and a later vertical step that is not counted by `h₊` has one
step entirely farther from the diagonal than the other. Such pairs are matched with the pairs
formed by a square and a step crossed by the line through its corner, and along this line the
crossed steps on the left of the corner are alternately vertical and horizontal, a vertical one
coming first and last.
-/

namespace RationalDyck

open _root_.RationalDyck.Path

variable {m n : ℕ} {π : List (ℕ × ℕ)}

/-- An earlier vertex of a path is not to the right of a later one. -/
theorem lt_of_vertex_fst_lt {i j : ℕ} (h : (vertex π i).1 < (vertex π j).1) : i < j := by
  by_contra hcon
  have := (vertex_mono π (not_lt.1 hcon)).1
  omega

/-- An earlier vertex of a path is not higher than a later one. -/
theorem lt_of_vertex_snd_lt {i j : ℕ} (h : (vertex π i).2 < (vertex π j).2) : i < j := by
  by_contra hcon
  have := (vertex_mono π (not_lt.1 hcon)).2
  omega

/-- Two horizontal steps that start in the same column are the same step. -/
theorem right_step_unique {i j : ℕ} (hi : π[i]? = some (1, 0)) (hj : π[j]? = some (1, 0))
    (h : (vertex π i).1 = (vertex π j).1) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have h1 := (vertex_mono π (show i + 1 ≤ j by omega)).1
    rw [vertex_succ_of_right hi] at h1
    simp at h1
    omega
  · exact hij
  · have h1 := (vertex_mono π (show j + 1 ≤ i by omega)).1
    rw [vertex_succ_of_right hj] at h1
    simp at h1
    omega

/-- Two vertical steps that start at the same height are the same step. -/
theorem up_step_unique {i j : ℕ} (hi : π[i]? = some (0, 1)) (hj : π[j]? = some (0, 1))
    (h : (vertex π i).2 = (vertex π j).2) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have h1 := (vertex_mono π (show i + 1 ≤ j by omega)).2
    rw [vertex_succ_of_up hi] at h1
    simp at h1
    omega
  · exact hij
  · have h1 := (vertex_mono π (show j + 1 ≤ i by omega)).2
    rw [vertex_succ_of_up hj] at h1
    simp at h1
    omega

/-- From a vertex that is not yet in the top row, the path reaches a vertical step at the height
of that vertex. -/
theorem exists_up_step_of_lt (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i : ℕ}
    (hi : (vertex π i).2 < π.sum.2) :
    ∃ j, i ≤ j ∧ π[j]? = some (0, 1) ∧ (vertex π j).2 = (vertex π i).2 := by
  obtain ⟨k, hk⟩ : ∃ k, π.length - i = k := ⟨_, rfl⟩
  induction k generalizing i with
  | zero =>
    exfalso
    rw [vertex_of_length_le π (by omega)] at hi
    exact lt_irrefl _ hi
  | succ k ih =>
    have hlt : i < π.length := by omega
    rcases step_cases hs hlt with h | h
    · have h1 := vertex_succ_of_right h
      have h2 : (vertex π (i + 1)).2 = (vertex π i).2 := by rw [h1]
      obtain ⟨j, hj, hj1, hj2⟩ := ih (i := i + 1) (by rw [h2]; exact hi) (by omega)
      exact ⟨j, by omega, hj1, by rw [hj2, h2]⟩
    · exact ⟨i, le_rfl, h, rfl⟩

/-- Below the top row, a path has a vertical step that starts at any given height. -/
theorem exists_up_step_at (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {y : ℕ} (hy : y < π.sum.2) :
    ∃ j, π[j]? = some (0, 1) ∧ (vertex π j).2 = y := by
  induction y with
  | zero =>
    obtain ⟨j, -, hj1, hj2⟩ := exists_up_step_of_lt hs (i := 0) (by rw [vertex_zero]; exact hy)
    exact ⟨j, hj1, by rw [hj2, vertex_zero]⟩
  | succ y ih =>
    obtain ⟨i, hi1, hi2⟩ := ih (by omega)
    have h1 := vertex_succ_of_up hi1
    obtain ⟨j, -, hj1, hj2⟩ := exists_up_step_of_lt hs (i := i + 1) (by rw [h1]; simp; omega)
    exact ⟨j, hj1, by rw [hj2, h1]; simp [hi2]⟩

/-- Before the last column, a path has a horizontal step that starts in any given column. -/
theorem exists_right_step_at (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {x : ℕ} (hx : x < π.sum.1) :
    ∃ i, π[i]? = some (1, 0) ∧ (vertex π i).1 = x := by
  obtain ⟨i, hi⟩ := exists_vertex_fst_eq hs (a := x) hx.le
  obtain ⟨j, -, hj1, hj2⟩ := exists_right_step hs (i := i) (by rw [hi]; exact hx)
  exact ⟨j, hj1, by rw [hj2, hi]⟩

/-- For coprime `m` and `n`, a multiple `m * D` with `0 < D < n` lies strictly between two
consecutive multiples of `n`. -/
theorem div_bounds_of_coprime {m n D : ℕ} (hn : 0 < n) (hmn : Nat.Coprime m n) (hD : 0 < D)
    (hDn : D < n) : n * (m * D / n) < m * D ∧ m * D < n * (m * D / n + 1) := by
  have h1 := Nat.div_add_mod (m * D) n
  have h2 := Nat.mod_lt (m * D) hn
  have h3 : m * D % n ≠ 0 := by
    intro h0
    have hdvd : n ∣ m * D := Nat.dvd_of_mod_eq_zero h0
    have := Nat.le_of_dvd hD (hmn.symm.dvd_of_dvd_mul_left hdvd)
    omega
  constructor
  · omega
  · rw [Nat.mul_add, Nat.mul_one]; omega

/-- Along a path, up to its vertex number `T`, the vertical steps that cross the level `L` upwards
and the horizontal steps that cross it downwards alternate: their numbers differ by the change
of the side of `L` on which the vertex lies, provided that no vertex up to `T` has level `L`. -/
theorem card_up_crossing_add (m n : ℕ) (π : List (ℕ × ℕ)) (L : ℤ) {T : ℕ} (hT : T ≤ π.length)
    (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) (hL : ∀ t ≤ T, level m n (vertex π t) ≠ L) :
    ((Finset.range T).filter fun t => π[t]? = some (0, 1) ∧ level m n (vertex π t) < L ∧
        L < level m n (vertex π (t + 1))).card +
        (if L < level m n (vertex π 0) then 1 else 0) =
      ((Finset.range T).filter fun t => π[t]? = some (1, 0) ∧ level m n (vertex π (t + 1)) < L ∧
        L < level m n (vertex π t)).card +
        (if L < level m n (vertex π T) then 1 else 0) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have ih' := ih (by omega) fun t ht => hL t (by omega)
    have h0 := hL T (by omega)
    have h1 := hL (T + 1) le_rfl
    have key : (if π[T]? = some (0, 1) ∧ level m n (vertex π T) < L ∧
          L < level m n (vertex π (T + 1)) then 1 else 0) +
          (if L < level m n (vertex π T) then 1 else 0) =
        (if π[T]? = some (1, 0) ∧ level m n (vertex π (T + 1)) < L ∧
          L < level m n (vertex π T) then 1 else 0) +
          (if L < level m n (vertex π (T + 1)) then 1 else 0) := by
      rcases step_cases hs (show T < π.length by omega) with hE | hE
      · have hlev := level_vertex_succ_of_right m n hE
        have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
        simp only [hE, Option.some.injEq, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_self,
          false_and, true_and, if_false]
        split_ifs <;> omega
      · have hlev := level_vertex_succ_of_up m n hE
        have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
        simp only [hE, Option.some.injEq, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_self,
          false_and, true_and, if_false]
        split_ifs <;> omega
    rw [Finset.card_filter, Finset.card_filter] at ih' ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    omega

/-- The line through the lower right corner `p` of a unit square between a Dyck path and the
diagonal, parallel to the diagonal: it crosses one more vertical step of the path than horizontal
steps in the columns on the left of `p`, so that `k(p)` is one more than the number of horizontal
steps crossed on the left of `p` and of vertical steps crossed on the right of `p` together. -/
theorem kLine_corner_eq (hm : 0 < m) (hmn : Nat.Coprime m n) (hπ : π ∈ dyckPaths m n)
    {c : ℕ × ℕ} (hc1 : c.1 < m) (hc2 : c.2 < n) (hc0 : 0 ≤ level m n (c.1 + 1, c.2))
    (hca : ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2) :
    kLine m n π (c.1 + 1, c.2) =
      ((Finset.range π.length).filter fun t => π[t]? = some (1, 0) ∧
        level m n (vertex π (t + 1)) < level m n (c.1 + 1, c.2) ∧
        level m n (c.1 + 1, c.2) < level m n (vertex π t) ∧ (vertex π t).1 ≤ c.1).card + 1 +
      ((Finset.range π.length).filter fun t => π[t]? = some (0, 1) ∧
        level m n (vertex π t) < level m n (c.1 + 1, c.2) ∧
        level m n (c.1 + 1, c.2) < level m n (vertex π (t + 1)) ∧ c.1 < (vertex π t).1).card := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨i0, hi0, hx0, hy0⟩ := hca
  obtain ⟨j, hj0, hjE, hjx⟩ := exists_right_step hs (i := i0) (by rw [hx0, hsum]; exact hc1)
  rw [hx0] at hjx
  have hjlen : j < π.length := (List.getElem?_eq_some_iff.1 hjE).1
  have hsucc := vertex_succ_of_right hjE
  have hyj : c.2 + 1 ≤ (vertex π j).2 := le_trans hy0 (vertex_mono π hj0).2
  have hleft : ∀ t, t ≤ j → (vertex π t).1 ≤ c.1 := fun t ht => by
    have := (vertex_mono π ht).1
    omega
  have hright : ∀ t, j + 1 ≤ t → c.1 < (vertex π t).1 := fun t ht => by
    have := (vertex_mono π ht).1
    rw [hsucc] at this
    simp only at this
    omega
  -- the corner lies strictly inside the strip
  have hcm : c.1 + 1 < m := by
    by_contra hcon
    have h1 : c.1 + 1 = m := by omega
    unfold level at hc0
    simp only at hc0
    rw [h1] at hc0
    have h2 : ((c.2 : ℕ) : ℤ) < n := by exact_mod_cast hc2
    have h3 : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  set L : ℤ := level m n (c.1 + 1, c.2) with hLdef
  -- no vertex up to the first one in the column of the corner has the level of the corner
  have hL : ∀ t ≤ j + 1, level m n (vertex π t) ≠ L := by
    intro t ht heq
    rcases Nat.lt_or_ge t (j + 1) with h | h
    · have h1 := hleft t (by omega)
      have h2 := level_injective hmn (p := vertex π t) (p' := (c.1 + 1, c.2)) (by omega) hcm heq
      rw [h2] at h1
      simp at h1
    · have ht' : t = j + 1 := by omega
      rw [ht', hsucc, hjx, hLdef] at heq
      unfold level at heq
      simp only at heq
      have h3 : (0 : ℤ) < m := by exact_mod_cast hm
      have h4 : ((c.2 : ℕ) : ℤ) + 1 ≤ ((vertex π j).2 : ℕ) := by exact_mod_cast hyj
      nlinarith
  have htel := card_up_crossing_add m n π L (T := j + 1) (by omega) hs hL
  have hz : ¬ L < level m n (vertex π 0) := by
    rw [vertex_zero]
    simp [level]
    exact hc0
  have hT : L < level m n (vertex π (j + 1)) := by
    rw [hsucc, hjx, hLdef]
    unfold level
    simp only
    have h3 : (0 : ℤ) < m := by exact_mod_cast hm
    have h4 : ((c.2 : ℕ) : ℤ) + 1 ≤ ((vertex π j).2 : ℕ) := by exact_mod_cast hyj
    nlinarith
  rw [if_neg hz, if_pos hT, add_zero] at htel
  -- the steps in the columns on the left of the corner are the first `j + 1` steps
  have hV : ((Finset.range π.length).filter fun t => π[t]? = some (0, 1) ∧
      level m n (vertex π t) < L ∧ L < level m n (vertex π (t + 1)) ∧ (vertex π t).1 ≤ c.1) =
      (Finset.range (j + 1)).filter fun t => π[t]? = some (0, 1) ∧
        level m n (vertex π t) < L ∧ L < level m n (vertex π (t + 1)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, h2, h3, h4⟩
      by_contra hcon
      have := hright t (by omega)
      omega
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by omega, h2, h3, h4, hleft t (by omega)⟩
  have hH : ((Finset.range π.length).filter fun t => π[t]? = some (1, 0) ∧
      level m n (vertex π (t + 1)) < L ∧ L < level m n (vertex π t) ∧ (vertex π t).1 ≤ c.1) =
      (Finset.range (j + 1)).filter fun t => π[t]? = some (1, 0) ∧
        level m n (vertex π (t + 1)) < L ∧ L < level m n (vertex π t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, h2, h3, h4⟩
      by_contra hcon
      have := hright t (by omega)
      omega
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by omega, h2, h3, h4, hleft t (by omega)⟩
  rw [hH, ← htel, ← hV]
  unfold kLine
  simp only [← hLdef]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : (vertex π t).1 ≤ c.1
  · have h2 : ¬ c.1 < (vertex π t).1 := by omega
    simp [h1, h2]
  · have h2 : c.1 < (vertex π t).1 := by omega
    simp [h1, h2]

/-- A horizontal step `i` and a later vertical step `j` of a Dyck path such that `j` is farther
from the diagonal than `i`: at the height of the lower end of `j` there is a unit square between
the path and the diagonal such that the line through its lower right corner crosses the step
`i`, on the left of the corner. -/
theorem corner_of_up_farther (hn : 0 < n) (hmn : Nat.Coprime m n) (hπ : π ∈ dyckPaths m n)
    {i j : ℕ} (hij : i < j) (hi : π[i]? = some (1, 0)) (hj : π[j]? = some (0, 1))
    (h : level m n (vertex π i) < level m n (vertex π j)) {X : ℕ}
    (hX : X = (vertex π i).1 + m * ((vertex π j).2 - (vertex π i).2) / n) :
    X < m ∧ (vertex π j).2 < n ∧ 0 ≤ level m n (X + 1, (vertex π j).2) ∧
      (∃ i0 ≤ π.length, (vertex π i0).1 = X ∧ (vertex π j).2 + 1 ≤ (vertex π i0).2) ∧
      level m n (vertex π (i + 1)) < level m n (X + 1, (vertex π j).2) ∧
      level m n (X + 1, (vertex π j).2) < level m n (vertex π i) ∧ (vertex π i).1 ≤ X := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hsi := vertex_succ_of_right hi
  have hsj := vertex_succ_of_up hj
  have hjlen : j < π.length := (List.getElem?_eq_some_iff.1 hj).1
  have hmono := vertex_mono π (show i + 1 ≤ j by omega)
  have hle := vertex_le_sum π (j + 1)
  have hD0 := hlev (i + 1)
  rw [hsi] at hmono hD0
  rw [hsj, hsum] at hle
  simp only at hmono hle
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hmono.2
  rw [hD, Nat.add_sub_cancel_left] at hX
  unfold level at h hD0 ⊢
  rw [hsi]
  simp only at h hD0 ⊢
  rw [hD] at h hle ⊢
  set xi := (vertex π i).1
  set yi := (vertex π i).2
  set xj := (vertex π j).1
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hm' : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  push_cast at h hD0 ⊢
  -- the horizontal step is not on the bottom line
  have hyi : 0 < yi := by
    by_contra hcon
    have h0 : yi = 0 := by omega
    rw [h0] at hD0
    push_cast at hD0
    nlinarith [Int.natCast_nonneg xi]
  -- the vertical step is strictly higher
  have hDpos : 0 < D := by
    by_contra hcon
    have h0 : D = 0 := by omega
    rw [h0] at h
    have h1 : ((xi : ℕ) : ℤ) + 1 ≤ xj := by exact_mod_cast hmono.1
    push_cast at h
    nlinarith
  obtain ⟨hq1, hq2⟩ := div_bounds_of_coprime hn hmn hDpos (show D < n by omega)
  set q := m * D / n
  have hq1' : (n : ℤ) * q < m * D := by exact_mod_cast hq1
  have hq2' : (m : ℤ) * D < n * (q + 1) := by exact_mod_cast hq2
  have hXz : (X : ℤ) = xi + q := by exact_mod_cast hX
  rw [hXz]
  have hlow : (m : ℤ) * yi - n * (xi + 1) < m * (yi + D) - n * (xi + q + 1) := by linarith
  have hxj : xj ≤ X := by
    by_contra hcon
    have h1 : ((xi : ℕ) : ℤ) + q + 1 ≤ xj := by
      have : xi + q + 1 ≤ xj := by omega
      exact_mod_cast this
    nlinarith
  have hXm : X < m := by
    by_contra hcon
    have h1 : (m : ℤ) ≤ xi + q := by
      have : m ≤ xi + q := by omega
      exact_mod_cast this
    have h2 : ((yi : ℕ) : ℤ) + D + 1 ≤ n := by exact_mod_cast hle.2
    nlinarith
  refine ⟨hXm, by omega, by linarith, ?_, hlow, by linarith, by omega⟩
  rcases Nat.lt_or_ge xj X with hlt | hge
  · obtain ⟨i0, hi0⟩ := exists_vertex_fst_eq hs (a := X) (by rw [hsum]; exact hXm.le)
    have hlt' : j + 1 < i0 := lt_of_vertex_fst_lt (by rw [hsj, hi0]; exact hlt)
    have h2 := (vertex_mono π hlt'.le).2
    rw [hsj] at h2
    simp only at h2
    refine ⟨i0, ?_, hi0, by omega⟩
    by_contra hcon
    rw [vertex_of_length_le π (by omega), hsum] at hi0
    simp only at hi0
    omega
  · exact ⟨j + 1, by omega, by rw [hsj]; simp only; omega, by rw [hsj]; simp only; omega⟩

/-- A unit square between a Dyck path and the diagonal and a horizontal step `i` of the path that
the line through the lower right corner of the square crosses on the left of the corner: the
vertical step `j` at the height of the square comes after `i`, is farther from the diagonal than
`i`, and the square is the one that `RationalDyck.corner_of_up_farther` finds for `i` and `j`. -/
theorem up_farther_of_corner (hπ : π ∈ dyckPaths m n) {c : ℕ × ℕ} (hc2 : c.2 < n)
    (hca : ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2) {i : ℕ}
    (hi : π[i]? = some (1, 0))
    (h1 : level m n (vertex π (i + 1)) < level m n (c.1 + 1, c.2))
    (h2 : level m n (c.1 + 1, c.2) < level m n (vertex π i)) (h3 : (vertex π i).1 ≤ c.1) :
    ∃ j, i < j ∧ j < π.length ∧ π[j]? = some (0, 1) ∧
      level m n (vertex π i) < level m n (vertex π j) ∧ (vertex π j).2 = c.2 ∧
      (vertex π i).1 + m * ((vertex π j).2 - (vertex π i).2) / n = c.1 := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨j, hjE, hjy⟩ := exists_up_step_at hs (y := c.2) (by rw [hsum]; exact hc2)
  have hjlen : j < π.length := (List.getElem?_eq_some_iff.1 hjE).1
  have hsi := vertex_succ_of_right hi
  obtain ⟨i0, hi0, hx0, hy0⟩ := hca
  have hj0 : j < i0 := lt_of_vertex_snd_lt (π := π) (by rw [hjy]; omega)
  have hxj : (vertex π j).1 ≤ c.1 := by
    have := (vertex_mono π hj0.le).1
    omega
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h3
  unfold level at h1 h2 ⊢
  rw [hsi] at h1
  simp only at h1 h2 ⊢
  have hm' : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hn' : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hy : (vertex π i).2 < c.2 := by
    by_contra hcon
    have h4 : ((c.2 : ℕ) : ℤ) ≤ (vertex π i).2 := by
      have : c.2 ≤ (vertex π i).2 := by omega
      exact_mod_cast this
    rw [he] at h1
    push_cast at h1
    nlinarith [Int.natCast_nonneg e]
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hy.le
  have hij : i < j := lt_of_vertex_snd_lt (π := π) (by rw [hjy]; exact hy)
  have hxj' : (((vertex π j).1 : ℕ) : ℤ) ≤ (vertex π i).1 + e := by
    have : (vertex π j).1 ≤ (vertex π i).1 + e := by omega
    exact_mod_cast this
  rw [he, hD] at h1 h2
  push_cast at h1 h2
  refine ⟨j, hij, hjlen, hjE, ?_, hjy, ?_⟩
  · rw [hjy, hD]
    push_cast
    nlinarith
  · rw [hjy, hD, Nat.add_sub_cancel_left, he]
    have hdiv : m * D / n = e := by
      apply Nat.div_eq_of_lt_le
      · have : (e : ℤ) * n ≤ m * D := by nlinarith
        exact_mod_cast this
      · have : (m : ℤ) * D < (e + 1) * n := by nlinarith
        exact_mod_cast this
    rw [hdiv]

/-- The pairs formed by a horizontal step of a Dyck path and a later vertical step that is farther
from the diagonal are as many as the pairs formed by a unit square between the path and the
diagonal and a horizontal step crossed, on the left of the lower right corner of the square, by
the line through this corner. -/
theorem sum_card_right_crossing (hn : 0 < n) (hmn : Nat.Coprime m n) (hπ : π ∈ dyckPaths m n) :
    ∑ c ∈ (Finset.range m ×ˢ Finset.range n).filter (fun c : ℕ × ℕ =>
        0 ≤ level m n (c.1 + 1, c.2) ∧
          ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2),
      ((Finset.range π.length).filter fun t => π[t]? = some (1, 0) ∧
        level m n (vertex π (t + 1)) < level m n (c.1 + 1, c.2) ∧
        level m n (c.1 + 1, c.2) < level m n (vertex π t) ∧ (vertex π t).1 ≤ c.1).card =
      ((Finset.range π.length ×ˢ Finset.range π.length).filter fun s : ℕ × ℕ =>
        s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1) ∧
          level m n (vertex π s.1) < level m n (vertex π s.2)).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_nbij (fun s : ℕ × ℕ => (⟨((vertex π s.1).1 +
    m * ((vertex π s.2).2 - (vertex π s.1).2) / n, (vertex π s.2).2), s.1⟩ : (_ : ℕ × ℕ) × ℕ))
    ?_ ?_ ?_
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hs
    obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := hs
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := corner_of_up_farther hn hmn hπ h3 h4 h5 h6 rfl
    simp only [Finset.coe_sigma, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_sigma_iff, Set.mem_ofPred_eq]
    exact ⟨⟨⟨k1, k2⟩, k3, k4⟩, h1, h4, k5, k6, k7⟩
  · intro s hs s' hs' heq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      at hs hs'
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at heq
    obtain ⟨⟨-, hy⟩, hi⟩ := heq
    exact Prod.ext hi (up_step_unique hs.2.2.2.1 hs'.2.2.2.1 hy)
  · rintro ⟨c, i⟩ hci
    simp only [Finset.coe_sigma, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_sigma_iff, Set.mem_ofPred_eq] at hci
    obtain ⟨⟨⟨hc1, hc2⟩, hc0, hca⟩, hilen, hi, h1, h2, h3⟩ := hci
    obtain ⟨j, hij, hjlen, hj, hlt, hjy, hx⟩ := up_farther_of_corner hπ hc2 hca hi h1 h2 h3
    refine ⟨(i, j), ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨⟨hilen, hjlen⟩, hij, hi, hj, hlt⟩
    · simp only
      rw [hx, hjy]

/-- A horizontal step `i` and a later vertical step `j` of a Dyck path such that `i` is farther
from the diagonal than `j`: in the column of `i` there is a unit square between the path and the
diagonal such that the line through its lower right corner crosses the step `j`, on the right of
the corner. -/
theorem corner_of_right_farther (hm : 0 < m) (hmn : Nat.Coprime m n) (hπ : π ∈ dyckPaths m n)
    {i j : ℕ} (hij : i < j) (hi : π[i]? = some (1, 0)) (hj : π[j]? = some (0, 1))
    (h : level m n (vertex π (j + 1)) < level m n (vertex π (i + 1))) {Y : ℕ}
    (hY : Y = (vertex π j).2 - n * ((vertex π j).1 - ((vertex π i).1 + 1)) / m) :
    (vertex π i).1 < m ∧ Y < n ∧ 0 ≤ level m n ((vertex π i).1 + 1, Y) ∧
      (∃ i0 ≤ π.length, (vertex π i0).1 = (vertex π i).1 ∧ Y + 1 ≤ (vertex π i0).2) ∧
      level m n (vertex π j) < level m n ((vertex π i).1 + 1, Y) ∧
      level m n ((vertex π i).1 + 1, Y) < level m n (vertex π (j + 1)) ∧
      (vertex π i).1 < (vertex π j).1 := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hsi := vertex_succ_of_right hi
  have hsj := vertex_succ_of_up hj
  have hilen : i < π.length := (List.getElem?_eq_some_iff.1 hi).1
  have hjlen : j < π.length := (List.getElem?_eq_some_iff.1 hj).1
  have hmono := vertex_mono π (show i + 1 ≤ j by omega)
  have hle := vertex_le_sum π (j + 1)
  have hxjm := vertex_fst_lt_of_up hm hπ hj
  have hD0 := hlev j
  rw [hsi] at hmono
  rw [hsj, hsum] at hle
  simp only at hmono hle
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hmono.1
  rw [hE, Nat.add_sub_cancel_left] at hY
  unfold level at h hD0 ⊢
  rw [hsi, hsj] at h
  rw [hsj]
  simp only at h hD0 ⊢
  rw [hE] at h hD0 hxjm ⊢
  set xi := (vertex π i).1
  set yi := (vertex π i).2
  set yj := (vertex π j).2
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  push_cast at h hD0 ⊢
  -- the vertical step is not in the column next to the horizontal step
  have hEpos : 0 < E := by
    by_contra hcon
    have h0 : E = 0 := by omega
    rw [h0] at h
    have h1 : ((yi : ℕ) : ℤ) ≤ yj := by exact_mod_cast hmono.2
    push_cast at h
    nlinarith
  obtain ⟨hw1, hw2⟩ := div_bounds_of_coprime hm hmn.symm hEpos (show E < m by omega)
  set w := n * E / m
  have hw1' : (m : ℤ) * w < n * E := by exact_mod_cast hw1
  have hw2' : (n : ℤ) * E < m * (w + 1) := by exact_mod_cast hw2
  have hwy : w ≤ yj := by
    by_contra hcon
    have h1 : ((yj : ℕ) : ℤ) + 1 ≤ w := by
      have : yj + 1 ≤ w := by omega
      exact_mod_cast this
    nlinarith [Int.natCast_nonneg xi]
  obtain ⟨y', hy'⟩ := Nat.exists_eq_add_of_le hwy
  have hYy : Y = y' := by omega
  rw [hYy]
  rw [hy'] at h hD0 ⊢
  push_cast at h hD0 ⊢
  have hylt : y' < yi := by
    by_contra hcon
    have h1 : ((yi : ℕ) : ℤ) ≤ y' := by
      have : yi ≤ y' := by omega
      exact_mod_cast this
    nlinarith
  refine ⟨by omega, by omega, by linarith, ⟨i, hilen.le, rfl, by omega⟩, by linarith, by linarith,
    by omega⟩

/-- A unit square between a Dyck path and the diagonal and a vertical step `j` of the path that
the line through the lower right corner of the square crosses on the right of the corner: the
horizontal step `i` in the column of the square comes before `j`, is farther from the diagonal
than `j`, and the square is the one that `RationalDyck.corner_of_right_farther` finds for `i` and
`j`. -/
theorem right_farther_of_corner (hm : 0 < m) (hπ : π ∈ dyckPaths m n) {c : ℕ × ℕ} (hc1 : c.1 < m)
    (hca : ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2) {j : ℕ}
    (hj : π[j]? = some (0, 1))
    (h1 : level m n (vertex π j) < level m n (c.1 + 1, c.2))
    (h2 : level m n (c.1 + 1, c.2) < level m n (vertex π (j + 1))) (h3 : c.1 < (vertex π j).1) :
    ∃ i, i < j ∧ i < π.length ∧ π[i]? = some (1, 0) ∧
      level m n (vertex π (j + 1)) < level m n (vertex π (i + 1)) ∧ (vertex π i).1 = c.1 ∧
      (vertex π j).2 - n * ((vertex π j).1 - ((vertex π i).1 + 1)) / m = c.2 := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨i, hiE, hix⟩ := exists_right_step_at hs (x := c.1) (by rw [hsum]; exact hc1)
  have hilen : i < π.length := (List.getElem?_eq_some_iff.1 hiE).1
  have hsi := vertex_succ_of_right hiE
  have hsj := vertex_succ_of_up hj
  obtain ⟨i0, hi0, hx0, hy0⟩ := hca
  have hi0i : i0 < i + 1 := lt_of_vertex_fst_lt (π := π) (by rw [hsi, hix, hx0]; simp)
  have hyi : c.2 + 1 ≤ (vertex π i).2 := by
    have := (vertex_mono π (show i0 ≤ i by omega)).2
    omega
  have hij : i < j := lt_of_vertex_fst_lt (π := π) (by rw [hix]; exact h3)
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le (show c.1 + 1 ≤ (vertex π j).1 by omega)
  unfold level at h1 h2 ⊢
  rw [hsj] at h2
  simp only at h1 h2 ⊢
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [hE] at h1 h2
  push_cast at h1 h2
  have hyj : c.2 ≤ (vertex π j).2 := by
    by_contra hcon
    have h4 : (((vertex π j).2 : ℕ) : ℤ) + 1 ≤ c.2 := by
      have : (vertex π j).2 + 1 ≤ c.2 := by omega
      exact_mod_cast this
    nlinarith [Int.natCast_nonneg E]
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hyj
  rw [hw] at h1 h2
  push_cast at h1 h2
  have hyi' : ((c.2 : ℕ) : ℤ) + 1 ≤ (vertex π i).2 := by exact_mod_cast hyi
  refine ⟨i, hij, hilen, hiE, ?_, hix, ?_⟩
  · rw [hsi, hsj, hix, hE, hw]
    push_cast
    nlinarith
  · rw [hix, hE, hw, Nat.add_sub_cancel_left]
    have hdiv : n * E / m = w := by
      apply Nat.div_eq_of_lt_le
      · have : (w : ℤ) * m ≤ n * E := by nlinarith
        exact_mod_cast this
      · have : (n : ℤ) * E < (w + 1) * m := by nlinarith
        exact_mod_cast this
    rw [hdiv]
    omega

/-- The pairs formed by a horizontal step of a Dyck path and a later vertical step that is nearer
to the diagonal are as many as the pairs formed by a unit square between the path and the
diagonal and a vertical step crossed, on the right of the lower right corner of the square, by
the line through this corner. -/
theorem sum_card_up_crossing (hm : 0 < m) (hmn : Nat.Coprime m n) (hπ : π ∈ dyckPaths m n) :
    ∑ c ∈ (Finset.range m ×ˢ Finset.range n).filter (fun c : ℕ × ℕ =>
        0 ≤ level m n (c.1 + 1, c.2) ∧
          ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2),
      ((Finset.range π.length).filter fun t => π[t]? = some (0, 1) ∧
        level m n (vertex π t) < level m n (c.1 + 1, c.2) ∧
        level m n (c.1 + 1, c.2) < level m n (vertex π (t + 1)) ∧ c.1 < (vertex π t).1).card =
      ((Finset.range π.length ×ˢ Finset.range π.length).filter fun s : ℕ × ℕ =>
        s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1) ∧
          level m n (vertex π (s.2 + 1)) < level m n (vertex π (s.1 + 1))).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_nbij (fun s : ℕ × ℕ => (⟨((vertex π s.1).1, (vertex π s.2).2 -
    n * ((vertex π s.2).1 - ((vertex π s.1).1 + 1)) / m), s.2⟩ : (_ : ℕ × ℕ) × ℕ)) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hs
    obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := hs
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := corner_of_right_farther hm hmn hπ h3 h4 h5 h6 rfl
    simp only [Finset.coe_sigma, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_sigma_iff, Set.mem_ofPred_eq]
    exact ⟨⟨⟨k1, k2⟩, k3, k4⟩, h2, h5, k5, k6, k7⟩
  · intro s hs s' hs' heq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      at hs hs'
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at heq
    obtain ⟨⟨hx, -⟩, hj⟩ := heq
    exact Prod.ext (right_step_unique hs.2.2.1 hs'.2.2.1 hx) hj
  · rintro ⟨c, j⟩ hcj
    simp only [Finset.coe_sigma, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_sigma_iff, Set.mem_ofPred_eq] at hcj
    obtain ⟨⟨⟨hc1, hc2⟩, hc0, hca⟩, hjlen, hj, h1, h2, h3⟩ := hcj
    obtain ⟨i, hij, hilen, hi, hlt, hix, hy⟩ := right_farther_of_corner hm hπ hc1 hca hj h1 h2 h3
    refine ⟨(i, j), ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨⟨hilen, hjlen⟩, hij, hi, hj, hlt⟩
    · simp only
      rw [hy, hix]

/-- The pairs formed by a horizontal step and a later vertical step of a path are of three kinds:
those counted by `h₊`, those in which the vertical step is farther from the diagonal, and those
in which the horizontal step is farther from the diagonal. -/
theorem card_right_up_pairs_eq_hPlus_add (m n : ℕ) (π : List (ℕ × ℕ)) :
    ((Finset.range π.length ×ˢ Finset.range π.length).filter fun s : ℕ × ℕ =>
        s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1)).card =
      hPlus m n π +
        ((Finset.range π.length ×ˢ Finset.range π.length).filter fun s : ℕ × ℕ =>
          s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1) ∧
            level m n (vertex π s.1) < level m n (vertex π s.2)).card +
        ((Finset.range π.length ×ˢ Finset.range π.length).filter fun s : ℕ × ℕ =>
          s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1) ∧
            level m n (vertex π (s.2 + 1)) < level m n (vertex π (s.1 + 1))).card := by
  unfold hPlus
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1)
  · obtain ⟨ha, hb, hc⟩ := h1
    have e1 := level_vertex_succ_of_right m n hb
    have e2 := level_vertex_succ_of_up m n hc
    have hm' : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    have hn' : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    simp only [ha, hb, hc, true_and, if_true]
    split_ifs <;> omega
  · have h2 : ¬ (s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1) ∧
        level m n (vertex π s.2) ≤ level m n (vertex π s.1) ∧
        level m n (vertex π (s.1 + 1)) ≤ level m n (vertex π (s.2 + 1))) :=
      fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
    have h3 : ¬ (s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1) ∧
        level m n (vertex π s.1) < level m n (vertex π s.2)) :=
      fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
    have h4 : ¬ (s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1) ∧
        level m n (vertex π (s.2 + 1)) < level m n (vertex π (s.1 + 1))) :=
      fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-- **Mellit's identity.** For coprime `m` and `n` and an `(m, n)`-Dyck path, the number `h₊` and
the crossing numbers `k` of the lower right corners of the unit squares between the path and the
diagonal add up to `(m - 1) * (n - 1) / 2`. -/
theorem hPlus_add_sum_kLine {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) :
    hPlus m n π + ∑ c ∈ (Finset.range m ×ˢ Finset.range n).filter (fun c : ℕ × ℕ =>
        0 ≤ level m n (c.1 + 1, c.2) ∧
          ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2),
      kLine m n π (c.1 + 1, c.2) = (m - 1) * (n - 1) / 2 := by
  have hA := area_add_card_right_up_pairs hm hn hmn hπ
  have hP := card_right_up_pairs_eq_hPlus_add m n π
  have hV := sum_card_right_crossing hn hmn hπ
  have hH := sum_card_up_crossing hm hmn hπ
  have hk : ∑ c ∈ (Finset.range m ×ˢ Finset.range n).filter (fun c : ℕ × ℕ =>
        0 ≤ level m n (c.1 + 1, c.2) ∧
          ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2),
      kLine m n π (c.1 + 1, c.2) =
      ∑ c ∈ (Finset.range m ×ˢ Finset.range n).filter (fun c : ℕ × ℕ =>
        0 ≤ level m n (c.1 + 1, c.2) ∧
          ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2),
      (((Finset.range π.length).filter fun t => π[t]? = some (1, 0) ∧
        level m n (vertex π (t + 1)) < level m n (c.1 + 1, c.2) ∧
        level m n (c.1 + 1, c.2) < level m n (vertex π t) ∧ (vertex π t).1 ≤ c.1).card + 1 +
      ((Finset.range π.length).filter fun t => π[t]? = some (0, 1) ∧
        level m n (vertex π t) < level m n (c.1 + 1, c.2) ∧
        level m n (c.1 + 1, c.2) < level m n (vertex π (t + 1)) ∧ c.1 < (vertex π t).1).card) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
    exact kLine_corner_eq hm hmn hπ hc.1.1 hc.1.2 hc.2.1 hc.2.2
  rw [hk, Finset.sum_add_distrib, Finset.sum_add_distrib, hV, hH, Finset.sum_const, smul_eq_mul,
    mul_one]
  unfold area at hA
  omega

end RationalDyck
