/-
Elementary facts on the polygon through a periodic sequence of points.
-/
import Canon.Lemmas.PLAlexander.LensFamilyDefs
import Canon.Lemmas.Vassiliev.Crossing
import Canon.Lemmas.Vassiliev.LensPolygon
import Canon.Lemmas.Vassiliev.WindowPolygon

/-!
# The polygon through a periodic sequence of points

Elementary facts on the horizontal inner product and on the polygon `Knot.polyPath N v` through
a sequence of points `v j`, used for the polygonal lens family of a singular curve in normal
form.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

/-- The horizontal inner product is additive in the second argument. -/
theorem dot2_sub (x p q : R3) : dot2 x (p - q) = dot2 x p - dot2 x q := by
  simp only [dot2, PiLp.sub_apply]
  ring

/-- The horizontal inner product with a covector is bounded by the coordinates. -/
theorem abs_dot2_le (x p : R3) {r : ℝ} (h0 : |p 0| ≤ r) (h1 : |p 1| ≤ r) :
    |dot2 x p| ≤ (|x 0| + |x 1|) * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans h0
  calc |dot2 x p| ≤ |x 0 * p 0| + |x 1 * p 1| := abs_add_le _ _
    _ = |x 0| * |p 0| + |x 1| * |p 1| := by rw [abs_mul, abs_mul]
    _ ≤ |x 0| * r + |x 1| * r := by gcongr
    _ = (|x 0| + |x 1|) * r := by ring

/-- Two points with the same horizontal coordinates with respect to two independent covectors
are on one vertical line. -/
theorem sameProj_iff_dot2 {x y : R3} (hxy : cross2 x y ≠ 0) (p q : R3) :
    SameProj p q ↔ dot2 x p = dot2 x q ∧ dot2 y p = dot2 y q := by
  constructor
  · rintro ⟨h0, h1⟩
    simp [dot2, h0, h1]
  · rintro ⟨h1, h2⟩
    simp only [dot2, cross2] at h1 h2 hxy
    have e0 : (x 0 * y 1 - x 1 * y 0) * (p 0 - q 0) = 0 := by linear_combination y 1 * h1 - x 1 * h2
    have e1 : (x 0 * y 1 - x 1 * y 0) * (p 1 - q 1) = 0 := by linear_combination x 0 * h2 - y 0 * h1
    exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 e0).resolve_left hxy),
      sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hxy)⟩

/-- The determinant of the coordinates of two vectors with respect to two covectors. -/
theorem cross2_mul_cross2 (x y p q : R3) :
    cross2 x y * cross2 p q = dot2 x p * dot2 y q - dot2 y p * dot2 x q := by
  simp only [cross2, dot2]
  ring

/-- A point of an edge of the polygon, as a point of the path. -/
theorem lineMap_eq_polyPath {N : ℕ} (hN : 0 < N) (v : ℤ → R3) (j : ℤ) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) :
    (AffineMap.lineMap (v j) (v (j + 1)) s : R3) =
      polyPath N v (2 * Real.pi * j / N + s * (2 * Real.pi / N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hπ := Real.two_pi_pos
  have hh : (0 : ℝ) < 2 * Real.pi / N := div_pos hπ hN'
  rw [polyPath_of_mem_Icc hN v j (by nlinarith)
    (by
      have e : 2 * Real.pi * ((j : ℝ) + 1) / N = 2 * Real.pi * j / N + 2 * Real.pi / N := by
        field_simp
      rw [e]
      nlinarith)]
  rw [AffineMap.lineMap_apply]
  have e2 : (2 * Real.pi * j / N + s * (2 * Real.pi / N) - 2 * Real.pi * j / N) /
      (2 * Real.pi / N) = s := by
    field_simp
    ring
  rw [e2, vsub_eq_sub, vadd_eq_add, add_comm]

/-- A point of the path, as a point of an edge of the polygon. -/
theorem polyPath_eq_lineMap (N : ℕ) (v : ℤ → R3) (t : ℝ) :
    polyPath N v t = AffineMap.lineMap (v ⌊N * t / (2 * Real.pi)⌋)
      (v (⌊N * t / (2 * Real.pi)⌋ + 1)) (Int.fract (N * t / (2 * Real.pi))) := by
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rfl

/-- The parameters of the two ends of the edge on which a point of the path lies. -/
theorem floor_mul_le {N : ℕ} (hN : 0 < N) (t : ℝ) :
    2 * Real.pi * (⌊N * t / (2 * Real.pi)⌋ : ℝ) / N ≤ t ∧
      t < 2 * Real.pi * ((⌊N * t / (2 * Real.pi)⌋ : ℝ) + 1) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hπ := Real.two_pi_pos
  have h1 := Int.floor_le (N * t / (2 * Real.pi))
  have h2 := Int.lt_floor_add_one (N * t / (2 * Real.pi))
  rw [le_div_iff₀ hπ] at h1
  rw [div_lt_iff₀ hπ] at h2
  constructor
  · rw [div_le_iff₀ hN']
    linarith
  · rw [lt_div_iff₀ hN']
    linarith

/-- A periodic sequence is periodic with respect to the multiples of the period. -/
theorem apply_add_int_mul {E : Type*} {N : ℕ} {v : ℤ → E} (hv : ∀ j, v (j + N) = v j) (j m : ℤ) :
    v (j + m * N) = v j := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show j + ((i : ℤ) + 1) * N = (j + i * N) + N by ring, hv, ih]
  | pred i ih =>
    have h := hv (j + (-(i : ℤ) - 1) * N)
    rw [show j + (-(i : ℤ) - 1) * N + N = j + -(i : ℤ) * N by ring] at h
    rw [← h, ih]

/-- The polygon through a periodic sequence of points is periodic with respect to the multiples
of `2π`. -/
theorem polyPath_add_int_mul {N : ℕ} {v : ℤ → R3} (hv : ∀ j, v (j + N) = v j) (t : ℝ) (m : ℤ) :
    polyPath N v (t + m * (2 * Real.pi)) = polyPath N v t :=
  (periodic_polyPath v hv).int_mul m t

/-- The polygon through a periodic sequence of points is periodic with respect to the multiples
of `2π`, subtracted. -/
theorem polyPath_sub_int_mul {N : ℕ} {v : ℤ → R3} (hv : ∀ j, v (j + N) = v j) (t : ℝ) (m : ℤ) :
    polyPath N v (t - m * (2 * Real.pi)) = polyPath N v t := by
  have h := polyPath_add_int_mul hv t (-m)
  rw [← h]
  congr 1
  push_cast
  ring

end Vassiliev
