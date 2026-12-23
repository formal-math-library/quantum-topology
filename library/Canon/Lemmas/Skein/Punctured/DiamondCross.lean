/-
The diamond of the two diagonals of the punctured torus near its two corners.
-/
import Canon.Lemmas.Skein.Punctured.Cover
import Canon.Lemmas.Skein.Punctured.Diamond

/-!
# The diamond near its corners

The two diagonals `x + y = 1/2` and `y - x = 1/2` of the plane cover two simple closed curves of
the punctured torus, whose union is the image of the boundary `Skein.Punctured.dia` of the
diamond with corners `(± 1/2, 0)`, `(0, ± 1/2)`. This file describes the preimage of that union
near the two corners `(1/2, 0)` and `(0, 1/2)`, in the balls of radius `1/8` (squares, in the sup
metric of the plane).

## Main definitions and results

* `Skein.Punctured.dia`: the boundary of the diamond.
* `Skein.Punctured.proj_mem_image_dia_iff`: a point off the lattice lies over the image of the
  diamond exactly when a lattice translate of it lies on the diamond.
* `Skein.Punctured.proj_mem_image_dia_iff_right`, `Skein.Punctured.proj_mem_image_dia_iff_top`:
  near each of the two corners the preimage of the image of the diamond is a cross, the union of
  the lines through the corner with directions `(1, -1)` and `(1, 1)`.
* `Skein.Punctured.notMem_lattice_of_mem_ball`: the two balls contain no lattice point.
* `Skein.Punctured.disjoint_proj_image_ball`: the images of the two balls are disjoint.
-/

open Set

noncomputable section

namespace Skein.Punctured

/-- A point of the ball of radius `r` about `p`, in coordinates. -/
theorem mem_ball_prod_iff {z p : ℝ × ℝ} {r : ℝ} :
    z ∈ Metric.ball p r ↔ |z.1 - p.1| < r ∧ |z.2 - p.2| < r := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]

/-- No integer lies strictly between `3/8` and `5/8`. -/
theorem not_intCast_mem_Ioo (m : ℤ) (h₁ : (3 / 8 : ℝ) < m) (h₂ : (m : ℝ) < 5 / 8) :
    False := by
  have h0 : (0 : ℝ) < m := by linarith
  have hm : 0 < m := by exact_mod_cast h0
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- The two small balls about the corners contain no lattice point. -/
theorem notMem_lattice_of_mem_ball {z : ℝ × ℝ}
    (hz : z ∈ Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) (1 / 8) ∪
      Metric.ball ((0 : ℝ), (1 / 2 : ℝ)) (1 / 8)) :
    z ∉ lattice := by
  rw [Cover.mem_lattice_iff_exists]
  rintro ⟨m, k, hm, hk⟩
  rcases hz with hz | hz
  · have h := (abs_lt.1 (mem_ball_prod_iff.1 hz).1)
    simp only at h
    exact not_intCast_mem_Ioo m (by linarith) (by linarith)
  · have h := (abs_lt.1 (mem_ball_prod_iff.1 hz).2)
    simp only at h
    exact not_intCast_mem_Ioo k (by linarith) (by linarith)

/-- The diamond contains no lattice point. -/
theorem notMem_lattice_of_mem_dia {z : ℝ × ℝ} (hz : z ∈ dia) : z ∉ lattice := by
  rw [Cover.mem_lattice_iff_exists]
  rintro ⟨m, k, hm, hk⟩
  have h : |(m : ℝ)| + |(k : ℝ)| = 1 / 2 := by
    rw [← hm, ← hk]
    exact hz
  have h' : ((|m| + |k| : ℤ) : ℝ) = 1 / 2 := by
    push_cast
    exact h
  have h1 : (0 : ℝ) < ((|m| + |k| : ℤ) : ℝ) := by rw [h']; norm_num
  have h2 : 0 < |m| + |k| := by exact_mod_cast h1
  have h3 : (1 : ℝ) ≤ ((|m| + |k| : ℤ) : ℝ) := by exact_mod_cast h2
  rw [h'] at h3
  norm_num at h3

/-- A point off the lattice lies over the image of the diamond exactly when a lattice translate
of it lies on the diamond. -/
theorem proj_mem_image_dia_iff {z : ℝ × ℝ} (hz : z ∉ lattice) :
    proj z ∈ proj '' dia ↔ ∃ m k : ℤ, |z.1 - m| + |z.2 - k| = 1 / 2 := by
  constructor
  · rintro ⟨d, hd, hdz⟩
    obtain ⟨m, k, hm, hk⟩ := Cover.mem_lattice_iff_exists.1
      ((proj_eq_proj_iff hz (notMem_lattice_of_mem_dia hd)).1 hdz.symm)
    simp only [Prod.fst_sub, Prod.snd_sub] at hm hk
    refine ⟨m, k, ?_⟩
    have h1 : z.1 - m = d.1 := by linarith
    have h2 : z.2 - k = d.2 := by linarith
    rw [h1, h2]
    exact hd
  · rintro ⟨m, k, h⟩
    have hd : (z.1 - m, z.2 - k) ∈ dia := h
    refine ⟨(z.1 - m, z.2 - k), hd, ?_⟩
    refine (proj_eq_proj_iff (notMem_lattice_of_mem_dia hd) hz).2
      (Cover.mem_lattice_iff_exists.2 ⟨-m, -k, ?_, ?_⟩)
    · simp
    · simp

/-- The points of the line through `p` with direction `(1, -1)`. -/
theorem exists_eq_add_smul_one_neg_one_iff {z p : ℝ × ℝ} :
    (∃ t : ℝ, z = p + t • ((1 : ℝ), (-1 : ℝ))) ↔ z.1 + z.2 = p.1 + p.2 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp
    ring
  · intro h
    refine ⟨z.1 - p.1, Prod.ext ?_ ?_⟩
    · simp
    · simp
      linarith

/-- The points of the line through `p` with direction `(1, 1)`. -/
theorem exists_eq_add_smul_one_one_iff {z p : ℝ × ℝ} :
    (∃ t : ℝ, z = p + t • ((1 : ℝ), (1 : ℝ))) ↔ z.1 - z.2 = p.1 - p.2 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · intro h
    refine ⟨z.1 - p.1, Prod.ext ?_ ?_⟩
    · simp
    · simp
      linarith

/-- An integer strictly between `-1` and `2` is `0` or `1`. -/
theorem intCast_eq_zero_or_one (m : ℤ) (h₁ : (-1 : ℝ) < m) (h₂ : (m : ℝ) < 2) :
    m = 0 ∨ m = 1 := by
  have h1 : (-1 : ℤ) < m := by exact_mod_cast h₁
  have h2 : m < 2 := by exact_mod_cast h₂
  omega

/-- An integer strictly between `-1` and `1` is `0`. -/
theorem intCast_eq_zero (m : ℤ) (h₁ : (-1 : ℝ) < m) (h₂ : (m : ℝ) < 1) : m = 0 := by
  have h1 : (-1 : ℤ) < m := by exact_mod_cast h₁
  have h2 : m < 1 := by exact_mod_cast h₂
  omega

/-- Near the corner `(1/2, 0)` the lifted diamond is a cross. -/
theorem proj_mem_image_dia_iff_right {z : ℝ × ℝ}
    (hz : z ∈ Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) (1 / 8)) :
    proj z ∈ proj '' dia ↔
      (∃ t : ℝ, z = (1 / 2, 0) + t • ((1 : ℝ), (-1 : ℝ))) ∨
        ∃ t : ℝ, z = (1 / 2, 0) + t • ((1 : ℝ), (1 : ℝ)) := by
  rw [proj_mem_image_dia_iff (notMem_lattice_of_mem_ball (Or.inl hz)),
    exists_eq_add_smul_one_neg_one_iff, exists_eq_add_smul_one_one_iff]
  obtain ⟨h1, h2⟩ := mem_ball_prod_iff.1 hz
  simp only at h1 h2
  rw [abs_lt] at h1 h2
  constructor
  · rintro ⟨m, k, h⟩
    have hm : |z.1 - m| ≤ 1 / 2 := by linarith [abs_nonneg (z.2 - k)]
    have hk : |z.2 - k| ≤ 1 / 2 := by linarith [abs_nonneg (z.1 - m)]
    rw [abs_le] at hm hk
    have hk0 : k = 0 := intCast_eq_zero k (by linarith) (by linarith)
    subst hk0
    simp only [Int.cast_zero, sub_zero] at h
    rcases intCast_eq_zero_or_one m (by linarith) (by linarith) with rfl | rfl
    · simp only [Int.cast_zero, sub_zero] at h
      rw [abs_of_pos (by linarith)] at h
      rcases le_total 0 z.2 with h0 | h0
      · rw [abs_of_nonneg h0] at h
        left
        linarith
      · rw [abs_of_nonpos h0] at h
        right
        linarith
    · simp only [Int.cast_one] at h
      rw [abs_of_neg (by linarith)] at h
      rcases le_total 0 z.2 with h0 | h0
      · rw [abs_of_nonneg h0] at h
        right
        linarith
      · rw [abs_of_nonpos h0] at h
        left
        linarith
  · rintro (h | h)
    · rcases le_total 0 z.2 with h0 | h0
      · refine ⟨0, 0, ?_⟩
        simp only [Int.cast_zero, sub_zero]
        rw [abs_of_pos (by linarith), abs_of_nonneg h0]
        linarith
      · refine ⟨1, 0, ?_⟩
        simp only [Int.cast_zero, sub_zero, Int.cast_one]
        rw [abs_of_neg (by linarith), abs_of_nonpos h0]
        linarith
    · rcases le_total 0 z.2 with h0 | h0
      · refine ⟨1, 0, ?_⟩
        simp only [Int.cast_zero, sub_zero, Int.cast_one]
        rw [abs_of_neg (by linarith), abs_of_nonneg h0]
        linarith
      · refine ⟨0, 0, ?_⟩
        simp only [Int.cast_zero, sub_zero]
        rw [abs_of_pos (by linarith), abs_of_nonpos h0]
        linarith

/-- Near the corner `(0, 1/2)` the lifted diamond is a cross. -/
theorem proj_mem_image_dia_iff_top {z : ℝ × ℝ}
    (hz : z ∈ Metric.ball ((0 : ℝ), (1 / 2 : ℝ)) (1 / 8)) :
    proj z ∈ proj '' dia ↔
      (∃ t : ℝ, z = (0, 1 / 2) + t • ((1 : ℝ), (-1 : ℝ))) ∨
        ∃ t : ℝ, z = (0, 1 / 2) + t • ((1 : ℝ), (1 : ℝ)) := by
  rw [proj_mem_image_dia_iff (notMem_lattice_of_mem_ball (Or.inr hz)),
    exists_eq_add_smul_one_neg_one_iff, exists_eq_add_smul_one_one_iff]
  obtain ⟨h1, h2⟩ := mem_ball_prod_iff.1 hz
  simp only at h1 h2
  rw [abs_lt] at h1 h2
  constructor
  · rintro ⟨m, k, h⟩
    have hm : |z.1 - m| ≤ 1 / 2 := by linarith [abs_nonneg (z.2 - k)]
    have hk : |z.2 - k| ≤ 1 / 2 := by linarith [abs_nonneg (z.1 - m)]
    rw [abs_le] at hm hk
    have hm0 : m = 0 := intCast_eq_zero m (by linarith) (by linarith)
    subst hm0
    simp only [Int.cast_zero, sub_zero] at h
    rcases intCast_eq_zero_or_one k (by linarith) (by linarith) with rfl | rfl
    · simp only [Int.cast_zero, sub_zero] at h
      rw [abs_of_pos (by linarith : (0 : ℝ) < z.2)] at h
      rcases le_total 0 z.1 with h0 | h0
      · rw [abs_of_nonneg h0] at h
        left
        linarith
      · rw [abs_of_nonpos h0] at h
        right
        linarith
    · simp only [Int.cast_one] at h
      rw [abs_of_neg (by linarith : z.2 - 1 < 0)] at h
      rcases le_total 0 z.1 with h0 | h0
      · rw [abs_of_nonneg h0] at h
        right
        linarith
      · rw [abs_of_nonpos h0] at h
        left
        linarith
  · rintro (h | h)
    · rcases le_total 0 z.1 with h0 | h0
      · refine ⟨0, 0, ?_⟩
        simp only [Int.cast_zero, sub_zero]
        rw [abs_of_nonneg h0, abs_of_pos (by linarith)]
        linarith
      · refine ⟨0, 1, ?_⟩
        simp only [Int.cast_zero, sub_zero, Int.cast_one]
        rw [abs_of_nonpos h0, abs_of_neg (by linarith)]
        linarith
    · rcases le_total 0 z.1 with h0 | h0
      · refine ⟨0, 1, ?_⟩
        simp only [Int.cast_zero, sub_zero, Int.cast_one]
        rw [abs_of_nonneg h0, abs_of_neg (by linarith)]
        linarith
      · refine ⟨0, 0, ?_⟩
        simp only [Int.cast_zero, sub_zero]
        rw [abs_of_nonpos h0, abs_of_pos (by linarith)]
        linarith

/-- The images of the two small balls about the corners are disjoint. -/
theorem disjoint_proj_image_ball :
    Disjoint (proj '' Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) (1 / 8))
      (proj '' Metric.ball ((0 : ℝ), (1 / 2 : ℝ)) (1 / 8)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  obtain ⟨m, k, hm, -⟩ := Cover.mem_lattice_iff_exists.1
    ((proj_eq_proj_iff (notMem_lattice_of_mem_ball (Or.inl hz))
      (notMem_lattice_of_mem_ball (Or.inr hw))).1 hwz.symm)
  simp only [Prod.fst_sub] at hm
  have h1 := abs_lt.1 (mem_ball_prod_iff.1 hz).1
  have h2 := abs_lt.1 (mem_ball_prod_iff.1 hw).1
  simp only at h1 h2
  have hm0 : m = 0 := intCast_eq_zero m (by linarith) (by linarith)
  rw [hm0, Int.cast_zero] at hm
  linarith

end Skein.Punctured
