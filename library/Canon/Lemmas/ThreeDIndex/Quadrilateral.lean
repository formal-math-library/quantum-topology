/-
An ideal quadrilateral and its two diagonals.
-/
import Canon.Lemmas.ThreeDIndex.DoubledBall
import Mathlib.Analysis.Convex.Join

/-!
# The quadrilateral `0, 1, 2, ∞`

A quadrilateral whose diagonals cross is cut by either of them into two triangles that meet in it.
The ideal points `0, 1, 2, ∞` are such a quadrilateral in the Klein model.

## Main results

* `TuraevViro.GluedTetrahedra.convexHull_quad`, `convexHull_quad_inter`: the two triangles.
* `TuraevViro.GluedTetrahedra.DoubledBall.flat_diagonals`: the two diagonals of `0, 1, 2, ∞`.
-/

noncomputable section

open Hyperbolic

namespace TuraevViro.GluedTetrahedra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point of a triangle is a combination of the three corners. -/
theorem exists_of_mem_triangle {A B C x : E} (hx : x ∈ convexHull ℝ ({A, B, C} : Set E)) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = a • A + b • B + c • C := by
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin] at hx
  obtain ⟨_, rfl, _, ⟨s, t, hs, ht, hst, rfl⟩, ⟨u, v, hu, hv, huv, rfl⟩⟩ := hx
  exact ⟨u, v * s, v * t, hu, by positivity, by positivity, by linear_combination huv + v * hst,
    by module⟩

/-- A combination of three corners is in the triangle. -/
theorem mem_triangle {A B C : E} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : a • A + b • B + c • C ∈ convexHull ℝ ({A, B, C} : Set E) := by
  have := (convex_convexHull ℝ ({A, B, C} : Set E)).sum_mem (t := Finset.univ) (w := ![a, b, c])
    (z := ![A, B, C]) (fun i _ => by fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_three] using h)
    (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
  simpa [Fin.sum_univ_three] using this

/-- When the diagonals cross, one of them cuts the quadrilateral into two triangles. -/
theorem convexHull_quad {A B C D : E} {r p : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hp₀ : 0 < p)
    (hp₁ : p < 1) (h : r • A + (1 - r) • C = p • B + (1 - p) • D) :
    convexHull ℝ ({A, B, C} : Set E) ∪ convexHull ℝ ({A, C, D} : Set E) =
      convexHull ℝ ({A, B, C, D} : Set E) := by
  refine Set.Subset.antisymm (Set.union_subset (convexHull_mono ?_) (convexHull_mono ?_)) ?_
  · rintro x (rfl | rfl | rfl) <;> simp
  · rintro x (rfl | rfl | rfl) <;> simp
  intro x hx
  rw [convexHull_insert (Set.insert_nonempty _ _), mem_convexJoin] at hx
  obtain ⟨A, rfl, y, hy, ⟨u, v, hu, hv, huv, rfl⟩⟩ := hx
  obtain ⟨b, c, d, hb, hc, hd, hbcd, rfl⟩ := exists_of_mem_triangle hy
  rcases le_total (d * p) (b * (1 - p)) with hle | hle
  · refine Or.inl ?_
    set m := v * d / (1 - p) with hm
    have h1 : (1 - p) ≠ 0 := by linarith
    have hm0 : 0 ≤ m := div_nonneg (by positivity) (by linarith)
    have hmd : m * (1 - p) = v * d := div_mul_cancel₀ _ h1
    have hmp : m * p ≤ v * b := by
      rw [hm, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hle hv]
    have e : u • A + v • (b • B + c • C + d • D) =
        (u + m * r) • A + (v * b - m * p) • B + (v * c + m * (1 - r)) • C := by
      have hD : (v * d) • D = m • (r • A + (1 - r) • C) - (m * p) • B := by
        rw [h, ← hmd]
        module
      calc u • A + v • (b • B + c • C + d • D)
          = u • A + (v * b) • B + (v * c) • C + (v * d) • D := by module
        _ = _ := by rw [hD]; module
    rw [e]
    exact mem_triangle (by positivity) (by linarith)
      (by nlinarith [mul_nonneg hv hc]) (by linear_combination huv + v * hbcd + hmd)
  · refine Or.inr ?_
    set m := v * b / p with hm
    have hm0 : 0 ≤ m := div_nonneg (by positivity) hp₀.le
    have hmd : m * p = v * b := div_mul_cancel₀ _ hp₀.ne'
    have hmp : m * (1 - p) ≤ v * d := by
      rw [hm, div_mul_eq_mul_div, div_le_iff₀ hp₀]
      nlinarith [mul_le_mul_of_nonneg_left hle hv]
    have e : u • A + v • (b • B + c • C + d • D) =
        (u + m * r) • A + (v * c + m * (1 - r)) • C + (v * d - m * (1 - p)) • D := by
      have hB : (v * b) • B = m • (r • A + (1 - r) • C) - (m * (1 - p)) • D := by
        rw [h, ← hmd]
        module
      calc u • A + v • (b • B + c • C + d • D)
          = u • A + (v * b) • B + (v * c) • C + (v * d) • D := by module
        _ = _ := by rw [hB]; module
    rw [e]
    exact mem_triangle (by positivity) (by nlinarith [mul_nonneg hv hc]) (by linarith)
      (by linear_combination huv + v * hbcd + hmd)

/-- Two triangles on either side of a line meet in their common edge. -/
theorem convexHull_quad_inter {A B C D : E} (f : E →ₗ[ℝ] ℝ) (hAC : f A = f C) (hB : f A < f B)
    (hD : f D ≤ f A) :
    convexHull ℝ ({A, B, C} : Set E) ∩ convexHull ℝ ({A, C, D} : Set E) ⊆
      convexHull ℝ ({A, C} : Set E) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := exists_of_mem_triangle hx
  obtain ⟨a', c', d, ha', hc', hd, hacd, e⟩ := exists_of_mem_triangle hx'
  have he := congrArg f e
  simp only [map_add, map_smul, smul_eq_mul, ← hAC] at he
  have hb0 : b = 0 := by
    have h1 : a * f A + b * f B + c * f A = f A + b * (f B - f A) := by
      linear_combination f A * habc
    have h2 : a' * f A + c' * f A + d * f D = f A + d * (f D - f A) := by
      linear_combination f A * hacd
    nlinarith [mul_nonneg hd (sub_nonneg.2 hD)]
  subst hb0
  rw [convexHull_pair]
  exact ⟨a, c, ha, hc, by linarith, by simp⟩

namespace DoubledBall

theorem kleinPoint_flat : kleinPoint ∘ flat =
    ![![0, 0, -1], ![1, 0, 0], ![4 / 5, 0, 3 / 5], ![0, 0, 1]] := by
  funext a
  fin_cases a <;> ext j <;> fin_cases j <;> simp [flat, kleinPoint, idealPointMatrix] <;>
    norm_num

theorem injective_flat : Function.Injective flat := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [flat]

/-- The side opposite to the vertex `b` of the quadrilateral has three corners. -/
theorem ncard_flat_image (b : Fin 4) : (flat '' {a | a ≠ b}).ncard = 3 := by
  rw [Set.ncard_image_of_injective _ injective_flat, Set.ncard_eq_toFinset_card']
  revert b
  decide

/-- The diagonal `0, 2` and the diagonal `1, ∞` each cut the quadrilateral into two triangles;
the sides of the two are given by the vertices opposite to them. -/
theorem flat_diagonals : ∀ b b' : Fin 4, (b, b') = (1, 3) ∨ (b, b') = (0, 2) →
    let K := fun c : Fin 4 => convexHull ℝ (kleinPoint '' (flat '' {a | a ≠ c}))
    K b ∪ K b' = convexHull ℝ (kleinPoint '' Set.range flat) ∧
      K b ∩ K b' ⊆ convexHull ℝ (kleinPoint '' (flat '' {a | a ≠ b} ∩ flat '' {a | a ≠ b'})) := by
  intro b b' h K
  have e : ∀ c : Fin 4, kleinPoint '' (flat '' {a | a ≠ c}) =
      (kleinPoint ∘ flat) '' {a | a ≠ c} := fun c => (Set.image_comp _ _ _).symm
  have ei : kleinPoint '' (flat '' {a | a ≠ b} ∩ flat '' {a | a ≠ b'}) =
      (kleinPoint ∘ flat) '' {a | a ≠ b ∧ a ≠ b'} := by
    rw [← Set.image_inter injective_flat, ← Set.image_comp]
    rfl
  have er : kleinPoint '' Set.range flat =
      {![0, 0, -1], ![1, 0, 0], ![4 / 5, 0, 3 / 5], ![0, 0, 1]} := by
    rw [← Set.range_comp, kleinPoint_flat]
    ext p
    simp
    tauto
  have s0 : ({a : Fin 4 | a ≠ 0}) = {1, 2, 3} := by ext a; fin_cases a <;> simp
  have s1 : ({a : Fin 4 | a ≠ 1}) = {0, 2, 3} := by ext a; fin_cases a <;> simp
  have s2 : ({a : Fin 4 | a ≠ 2}) = {0, 1, 3} := by ext a; fin_cases a <;> simp
  have s3 : ({a : Fin 4 | a ≠ 3}) = {0, 1, 2} := by ext a; fin_cases a <;> simp
  simp only [K, e, ei, er, kleinPoint_flat]
  rcases h with h | h <;> cases h
  · have s : ({a : Fin 4 | a ≠ 1 ∧ a ≠ 3}) = {0, 2} := by ext a; fin_cases a <;> simp
    simp only [s1, s3, s, Set.image_insert_eq, Set.image_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_⟩
    · rw [Set.union_comm]
      exact convexHull_quad (r := 1 / 6) (p := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by ext j; fin_cases j <;> simp <;> norm_num)
    · rw [Set.inter_comm]
      refine convexHull_quad_inter (2 • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ?_ ?_ ?_
      all_goals simp
      all_goals norm_num
  · have s : ({a : Fin 4 | a ≠ 0 ∧ a ≠ 2}) = {1, 3} := by ext a; fin_cases a <;> simp
    simp only [s0, s2, s, Set.image_insert_eq, Set.image_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have c₁ : ({![0, 0, -1], ![1, 0, 0], ![0, 0, 1]} : Set (Fin 3 → ℝ)) =
        {![1, 0, 0], ![0, 0, 1], ![0, 0, -1]} := by ext; simp; tauto
    have c₂ : ({![0, 0, -1], ![1, 0, 0], ![4 / 5, 0, 3 / 5], ![0, 0, 1]} : Set (Fin 3 → ℝ)) =
        {![1, 0, 0], ![4 / 5, 0, 3 / 5], ![0, 0, 1], ![0, 0, -1]} := by ext; simp; tauto
    rw [c₁, c₂]
    refine ⟨convexHull_quad (r := 2 / 3) (p := 5 / 6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by ext j; fin_cases j <;> simp <;> norm_num), ?_⟩
    refine convexHull_quad_inter (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ?_ ?_ ?_ <;>
    simp
    norm_num

end DoubledBall

end TuraevViro.GluedTetrahedra

end
