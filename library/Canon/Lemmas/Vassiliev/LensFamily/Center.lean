/-
The heights at the marked crossings of the polygon of a normal form.
-/
import Canon.Lemmas.Vassiliev.LensFamily.CrossingParams

/-!
# The heights at the marked crossings

At the crossing of the lens `l` of the polygon of a normal form, the point of the other branch
lies strictly between the point of the lens and its shifted copy.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

namespace IsLensPolygon

variable {κ : ℝ → R3} {ζ : Fin k → ℝ → ℝ} {a b : Fin k → ℝ} {up : Fin k → Bool} {η μ : ℝ}
  {x y : Fin k → R3} {N : ℕ} {P : PolyLink 1} {v : ℤ → R3} {ρ e ν ρ₃ : ℝ} {S T : Fin k → ℝ}

/-- **The heights at a marked crossing.** The point of the path at `S l` lies on an edge of the
lens `l`, and the point at `T l` is strictly between it and its shifted copy. -/
theorem center_crossing (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃)
    (hc : IsCrossingParams N v a b η e S T) (l : Fin k) :
    ∃ ed ∈ P.edges, (lensD N v ζ up l ed.1 ≠ 0 ∨ lensD N v ζ up l ed.2 ≠ 0) ∧
      ∃ s ∈ Set.Icc (0 : ℝ) 1, polyPath N v (S l) = AffineMap.lineMap ed.1 ed.2 s ∧
        if up l then
          polyPath N v (T l) 2 < polyPath N v (S l) 2 ∧
            polyPath N v (S l) 2 +
              ((1 - s) * lensD N v ζ up l ed.1 + s * lensD N v ζ up l ed.2) <
                polyPath N v (T l) 2
        else
          polyPath N v (S l) 2 < polyPath N v (T l) 2 ∧
            polyPath N v (T l) 2 < polyPath N v (S l) 2 +
              ((1 - s) * lensD N v ζ up l ed.1 + s * lensD N v ζ up l ed.2) := by
  obtain ⟨hS, hT, -, -⟩ := hc l
  obtain ⟨ha0, ha1⟩ := h.abs_floor_sub_le hS
  obtain ⟨hb0, hb1⟩ := h.abs_floor_sub_le hT
  set j : ℤ := ⌊N * S l / (2 * Real.pi)⌋ with hj
  set s : ℝ := Int.fract (N * S l / (2 * Real.pi)) with hs
  set j' : ℤ := ⌊N * T l / (2 * Real.pi)⌋ with hj'
  set s' : ℝ := Int.fract (N * T l / (2 * Real.pi)) with hs'
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hs1 : s ≤ 1 := (Int.fract_lt_one _).le
  have hs0' : 0 ≤ s' := Int.fract_nonneg _
  have hs1' : s' ≤ 1 := (Int.fract_lt_one _).le
  -- the values of the bump and of the heights at the four vertices
  have hZ0 := h.bump_ge l _ ha0
  have hZ1 := h.bump_ge l _ ha1
  have hK0 := abs_le.1 (h.height_a l _ ha0)
  have hK1 := abs_le.1 (h.height_a l _ ha1)
  have hC0 := abs_le.1 (h.height_b l _ hb0)
  have hC1 := abs_le.1 (h.height_b l _ hb1)
  have hd : κ (a l) 2 = κ (b l) 2 := by rw [h.windowed.double l]
  have hv0 := h.height_a_vertex ha0
  have hv1 := h.height_a_vertex ha1
  have hw0 := h.height_b_vertex hb0
  have hw1 := h.height_b_vertex hb1
  have hD0 := h.lensD_apply l j
  have hD1 := h.lensD_apply l (j + 1)
  have hX : polyPath N v (S l) 2 = (1 - s) * v j 2 + s * v (j + 1) 2 := by
    rw [polyPath_eq_lineMap, lineMap_apply_two]
  have hY : polyPath N v (T l) 2 = (1 - s') * v j' 2 + s' * v (j' + 1) 2 := by
    rw [polyPath_eq_lineMap, lineMap_apply_two]
  refine ⟨(v j, v (j + 1)), (h.edges _).2 ⟨j, rfl⟩, ?_, s, ⟨hs0, hs1⟩, polyPath_eq_lineMap N v _,
    ?_⟩
  · left
    show lensD N v ζ up l (v j) ≠ 0
    rw [hD0]
    have : (if up l then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
    have hz : ζ l (2 * Real.pi * (j : ℝ) / N) ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (by norm_num) this) hz
  · show if up l then
          polyPath N v (T l) 2 < polyPath N v (S l) 2 ∧
            polyPath N v (S l) 2 +
              ((1 - s) * lensD N v ζ up l (v j) + s * lensD N v ζ up l (v (j + 1))) <
                polyPath N v (T l) 2
        else
          polyPath N v (S l) 2 < polyPath N v (T l) 2 ∧
            polyPath N v (T l) 2 < polyPath N v (S l) 2 +
              ((1 - s) * lensD N v ζ up l (v j) + s * lensD N v ζ up l (v (j + 1)))
    rw [hX, hY, hv0, hv1, hw0, hw1, hD0, hD1]
    have c1 := le_convex hs0' hs1' (c := κ (a l) 2 - 1 / 8)
      (p := κ (2 * Real.pi * (j' : ℝ) / N) 2) (q := κ (2 * Real.pi * ((j' + 1 : ℤ) : ℝ) / N) 2)
      (by linarith [hC0.1]) (by linarith [hC1.1])
    have c2 := convex_le hs0' hs1' (c := κ (a l) 2 + 1 / 8)
      (p := κ (2 * Real.pi * (j' : ℝ) / N) 2) (q := κ (2 * Real.pi * ((j' + 1 : ℤ) : ℝ) / N) 2)
      (by linarith [hC0.2]) (by linarith [hC1.2])
    by_cases hup : up l = true
    · simp only [hup, ↓reduceIte]
      have x1 := le_convex hs0 hs1 (c := κ (a l) 2 - 1 / 8 + 3 / 4)
        (p := κ (2 * Real.pi * (j : ℝ) / N) 2 + 1 * ζ l (2 * Real.pi * (j : ℝ) / N))
        (q := κ (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / N) 2 +
          1 * ζ l (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / N))
        (by linarith [hK0.1]) (by linarith [hK1.1])
      have x2 := convex_le hs0 hs1 (c := κ (a l) 2 + 1 / 8 - 3 / 4)
        (p := κ (2 * Real.pi * (j : ℝ) / N) 2 - ζ l (2 * Real.pi * (j : ℝ) / N))
        (q := κ (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / N) 2 -
          ζ l (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / N))
        (by linarith [hK0.2]) (by linarith [hK1.2])
      constructor
      · linarith
      · linarith
    · have hupf : up l = false := by simpa using hup
      simp only [hupf, Bool.false_eq_true, ↓reduceIte]
      have x1 := convex_le hs0 hs1 (c := κ (a l) 2 + 1 / 8 - 3 / 4)
        (p := κ (2 * Real.pi * (j : ℝ) / N) 2 + -1 * ζ l (2 * Real.pi * (j : ℝ) / N))
        (q := κ (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / N) 2 +
          -1 * ζ l (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / N))
        (by linarith [hK0.2]) (by linarith [hK1.2])
      have x2 := le_convex hs0 hs1 (c := κ (a l) 2 - 1 / 8 + 3 / 4)
        (p := κ (2 * Real.pi * (j : ℝ) / N) 2 + ζ l (2 * Real.pi * (j : ℝ) / N))
        (q := κ (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / N) 2 +
          ζ l (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / N))
        (by linarith [hK0.1]) (by linarith [hK1.1])
      constructor
      · linarith
      · linarith

end IsLensPolygon

end Vassiliev
