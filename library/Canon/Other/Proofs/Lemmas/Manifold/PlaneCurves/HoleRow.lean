import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.HoledDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandSide

/-!
# A row of holes in a disc

The disc of radius three with `n` holes of radius `s / 8` about the points at the distances
`s, 2s, …, ns` on the first axis, where `(n + 1) s = 3`.

## Main definitions

* `rowHole n i`, `rowRadius n`: the centres and the radius of the holes.

## Main results

* `rowHole_separated`: the holes are apart;
* `mem_openHoledDisc_row`: points at a distance from the origin near `(j + 1) s` and off the hole
  there are in the holed disc.
-/

noncomputable section

open Set Function Metric
open scoped ContDiff

namespace Canon

/-- The centre of the hole number `i` of a row of `n`. -/
def rowHole (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  turnPolar (0, ((i.val : ℝ) + 1) * (3 / ((n : ℝ) + 1)))

/-- The radius of the holes of a row of `n`. -/
def rowRadius (n : ℕ) : ℝ :=
  3 / ((n : ℝ) + 1) / 8

variable {n : ℕ}

/-- The holes have positive radius. -/
theorem rowRadius_pos (n : ℕ) : 0 < rowRadius n := by
  rw [rowRadius]
  positivity

/-- The distance of a hole from the origin. -/
theorem norm_rowHole (i : Fin n) : ‖rowHole n i‖ = ((i.val : ℝ) + 1) * (8 * rowRadius n) := by
  rw [rowHole, norm_turnPolar, abs_of_pos (by positivity), rowRadius]
  ring

/-- The row ends one gap before the circle of radius three. -/
theorem rowRadius_mul (n : ℕ) : ((n : ℝ) + 1) * (8 * rowRadius n) = 3 := by
  rw [rowRadius]
  field_simp

/-- The holes are far apart and inside the disc. -/
theorem rowHole_separated :
    (∀ i, ball (rowHole n i) (2 * rowRadius n) ⊆ ball 0 3) ∧
      Pairwise (Disjoint on fun i => ball (rowHole n i) (2 * rowRadius n)) := by
  have hR := rowRadius_pos n
  refine ⟨fun i => ball_subset_ball' ?_, fun i j hij => ball_disjoint_ball ?_⟩
  · rw [dist_zero_right, norm_rowHole]
    have h : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    nlinarith [rowRadius_mul n, mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 8 * rowRadius n)]
  · rw [dist_eq_norm]
    rcases lt_or_gt_of_ne fun h => hij (Fin.ext h) with h | h
    · have h1 : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      have := norm_sub_norm_le (rowHole n j) (rowHole n i)
      rw [norm_rowHole, norm_rowHole, norm_sub_rev] at this
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 8 * rowRadius n)]
    · have h1 : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      have := norm_sub_norm_le (rowHole n i) (rowHole n j)
      rw [norm_rowHole, norm_rowHole] at this
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 8 * rowRadius n)]

/-- A point whose distance from the origin is near that of the hole `i₀` and which is off that hole
is in the holed disc. -/
theorem mem_openHoledDisc_row {i₀ : Fin n} {y : EuclideanSpace ℝ (Fin 2)}
    (h1 : ‖rowHole n i₀‖ - 7 * rowRadius n < ‖y‖) (h2 : ‖y‖ < ‖rowHole n i₀‖ + 7 * rowRadius n)
    (h3 : rowRadius n < ‖y - rowHole n i₀‖) :
    y ∈ openHoledDisc (rowHole n) (rowRadius n) := by
  have hR := rowRadius_pos n
  rw [norm_rowHole] at h1 h2
  refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
  · have h : (i₀.val : ℝ) + 1 ≤ n := by exact_mod_cast i₀.isLt
    nlinarith [rowRadius_mul n, mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 8 * rowRadius n)]
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  rw [mem_closedBall_iff_norm] at hi
  rcases lt_trichotomy i.val i₀.val with h | h | h
  · have h4 := norm_sub_norm_le y (rowHole n i)
    rw [norm_rowHole] at h4
    have h5 : (i.val : ℝ) + 1 ≤ i₀.val := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 8 * rowRadius n)]
  · rw [Fin.ext h] at hi
    linarith
  · have h4 := norm_sub_norm_le (rowHole n i) y
    rw [norm_rowHole, norm_sub_rev] at h4
    have h5 : (i₀.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 8 * rowRadius n)]

/-- The circle of a hole is in the holed disc with its edges. -/
theorem sphere_rowHole_subset (i₀ : Fin n) :
    sphere (rowHole n i₀) (rowRadius n) ⊆ holedDisc (rowHole n) (rowRadius n) := by
  intro y hy
  obtain ⟨hin, hdis⟩ := rowHole_separated (n := n)
  have hR := rowRadius_pos n
  rw [mem_sphere] at hy
  refine ⟨ball_subset_closedBall (hin i₀ (mem_ball.2 (by linarith))), fun h => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  rw [mem_ball] at hi
  rcases eq_or_ne i i₀ with rfl | hne
  · linarith
  · exact disjoint_left.1 (hdis hne) (mem_ball.2 (by linarith)) (mem_ball.2 (by linarith : dist y
      (rowHole n i₀) < _))

/-- A point nearer to the origin than all holes is in the holed disc. -/
theorem mem_openHoledDisc_row_of_norm_le {y : EuclideanSpace ℝ (Fin 2)}
    (h : ‖y‖ ≤ 4 * rowRadius n) : y ∈ openHoledDisc (rowHole n) (rowRadius n) := by
  have hR := rowRadius_pos n
  refine ⟨mem_ball_zero_iff.2 ?_, fun h' => ?_⟩
  · nlinarith [rowRadius_mul n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hR.le]
  obtain ⟨i, hi⟩ := mem_iUnion.1 h'
  have h4 := norm_sub_norm_le (rowHole n i) y
  rw [norm_rowHole, norm_sub_rev] at h4
  nlinarith [mem_closedBall_iff_norm.1 hi, mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hR.le]

/-- A point beyond all holes is in the holed disc or on its outer circle. -/
theorem mem_openHoledDisc_row_union {y : EuclideanSpace ℝ (Fin 2)}
    (h : ((n : ℝ) + 1 / 2) * (8 * rowRadius n) ≤ ‖y‖) (h' : ‖y‖ ≤ 3) :
    y ∈ openHoledDisc (rowHole n) (rowRadius n) ∪ sphere 0 3 := by
  have hR := rowRadius_pos n
  rcases h'.lt_or_eq with h' | h'
  · refine .inl ⟨mem_ball_zero_iff.2 h', fun hy => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    have h4 := norm_sub_norm_le y (rowHole n i)
    rw [norm_rowHole] at h4
    have h5 : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    nlinarith [mem_closedBall_iff_norm.1 hi,
      mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 8 * rowRadius n)]
  · exact .inr (mem_sphere_zero_iff_norm.2 h')

/-- The outer circle is in the holed disc with its edges. -/
theorem sphere_three_subset_holedDisc_row :
    sphere 0 3 ⊆ holedDisc (rowHole n) (rowRadius n) := fun y hy =>
  ⟨sphere_subset_closedBall hy, fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have := rowHole_separated.1 i (ball_subset_ball (by linarith [rowRadius_pos n]) hi)
    exact (mem_ball.1 this).ne hy⟩

end Canon

end
