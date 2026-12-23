/-
The figure-eight polynomial without its abelian factor: exponent pairs, hull and edges.
-/
import Canon.Lemmas.NewtonPolygon.ExposedFace

/-!
# The rhombus of the figure-eight polynomial

The polynomial `ℓ - ℓm² - m⁴ - 2ℓm⁴ - ℓ²m⁴ - ℓm⁶ + ℓm⁸` in `ℓ = X 0` and `m = X 1` has seven
exponent pairs.  Their convex hull in the real plane is the filled rhombus with corners `(1, 0)`,
`(0, 4)`, `(1, 8)` and `(2, 4)`, described by the inequality `4 |x - 1| + |y - 4| ≤ 4`, and the
hull has the four edges of that rhombus.  These lemmas serve the tests of Newton polygons.
-/

open MvPolynomial

namespace PlaneConvex

/-- A combination of three points of a convex set with non-negative weights of sum `1` lies in
the set. -/
theorem combo_three_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    {p₀ p₁ p₂ : E} (h₀ : p₀ ∈ C) (h₁ : p₁ ∈ C) (h₂ : p₂ ∈ C) {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₀ + w₁ + w₂ = 1) :
    w₀ • p₀ + w₁ • p₁ + w₂ • p₂ ∈ C := by
  have key := hC.sum_mem (t := Finset.univ) (w := ![w₀, w₁, w₂]) (z := ![p₀, p₁, p₂]) ?_ ?_ ?_
  · simpa [Fin.sum_univ_three] using key
  · intro i _
    fin_cases i <;> simpa
  · simpa [Fin.sum_univ_three] using hw
  · intro i _
    fin_cases i <;> simpa

/-- The seven exponent pairs of `ℓ - ℓm² - m⁴ - 2ℓm⁴ - ℓ²m⁴ - ℓm⁶ + ℓm⁸`, with `ℓ = X 0` and
`m = X 1`. -/
theorem expPairs_figureEight_factor :
    expPairs (X 0 - X 0 * X 1 ^ 2 - X 1 ^ 4 - 2 * X 0 * X 1 ^ 4 - X 0 ^ 2 * X 1 ^ 4
        - X 0 * X 1 ^ 6 + X 0 * X 1 ^ 8 : MvPolynomial (Fin 2) ℤ) =
      {(1, 0), (1, 2), (0, 4), (1, 4), (2, 4), (1, 6), (1, 8)} := by
  refine (expPairs_eq_of_list [(1, 0, 1), (1, 2, -1), (0, 4, -1), (1, 4, -2), (2, 4, -1),
    (1, 6, -1), (1, 8, 1)] ?_ (by decide) (by decide)).trans (by decide)
  simp
  ring

/-- The four edges of the rhombus with corners `(1, 0)`, `(0, 4)`, `(1, 8)`, `(2, 4)`. -/
theorem edges_figureEight_factor :
    edges {(1, 0), (1, 2), (0, 4), (1, 4), (2, 4), (1, 6), (1, 8)} =
      {((1, 0), (0, 4)), ((0, 4), (1, 0)), ((0, 4), (1, 8)), ((1, 8), (0, 4)),
        ((1, 8), (2, 4)), ((2, 4), (1, 8)), ((2, 4), (1, 0)), ((1, 0), (2, 4))} := by
  decide

/-- The convex hull of the seven points `(1, 0)`, `(1, 2)`, `(0, 4)`, `(1, 4)`, `(2, 4)`,
`(1, 6)`, `(1, 8)` of the real plane is the filled rhombus `4 |x - 1| + |y - 4| ≤ 4`. -/
theorem convexHull_rhombus :
    convexHull ℝ {((1 : ℝ), (0 : ℝ)), (1, 2), (0, 4), (1, 4), (2, 4), (1, 6), (1, 8)} =
      {q : ℝ × ℝ | 4 * |q.1 - 1| + |q.2 - 4| ≤ 4} := by
  have hset : {q : ℝ × ℝ | 4 * |q.1 - 1| + |q.2 - 4| ≤ 4} =
      {q : ℝ × ℝ | 4 * q.1 + q.2 ≤ 12 ∧ 4 * q.1 - q.2 ≤ 4 ∧ q.2 - 4 * q.1 ≤ 4 ∧
        4 ≤ 4 * q.1 + q.2} := by
    ext q
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have h1 := le_abs_self (q.1 - 1)
      have h2 := neg_abs_le (q.1 - 1)
      have h3 := le_abs_self (q.2 - 4)
      have h4 := neg_abs_le (q.2 - 4)
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rcases abs_cases (q.1 - 1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        rcases abs_cases (q.2 - 4) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [ha, hb] <;> linarith
  apply Set.Subset.antisymm
  · have hconv : Convex ℝ {q : ℝ × ℝ | 4 * |q.1 - 1| + |q.2 - 4| ≤ 4} := by
      rw [hset]
      intro a ha b hb s t hs ht hst
      obtain ⟨a1, a2, a3, a4⟩ := ha
      obtain ⟨b1, b2, b3, b4⟩ := hb
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    refine convexHull_min ?_ hconv
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num [abs_of_nonneg, abs_of_nonpos]
  · rintro ⟨x, y⟩ hxy
    simp only [Set.mem_ofPred_eq] at hxy
    have hconv := convex_convexHull ℝ
      ({((1 : ℝ), (0 : ℝ)), (1, 2), (0, 4), (1, 4), (2, 4), (1, 6), (1, 8)} : Set (ℝ × ℝ))
    have hO : ((1 : ℝ), (4 : ℝ)) ∈ convexHull ℝ
        ({((1 : ℝ), (0 : ℝ)), (1, 2), (0, 4), (1, 4), (2, 4), (1, 6), (1, 8)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hA : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ
        ({((1 : ℝ), (0 : ℝ)), (1, 2), (0, 4), (1, 4), (2, 4), (1, 6), (1, 8)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hB : ((0 : ℝ), (4 : ℝ)) ∈ convexHull ℝ
        ({((1 : ℝ), (0 : ℝ)), (1, 2), (0, 4), (1, 4), (2, 4), (1, 6), (1, 8)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hC : ((1 : ℝ), (8 : ℝ)) ∈ convexHull ℝ
        ({((1 : ℝ), (0 : ℝ)), (1, 2), (0, 4), (1, 4), (2, 4), (1, 6), (1, 8)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    have hD : ((2 : ℝ), (4 : ℝ)) ∈ convexHull ℝ
        ({((1 : ℝ), (0 : ℝ)), (1, 2), (0, 4), (1, 4), (2, 4), (1, 6), (1, 8)} : Set (ℝ × ℝ)) :=
      subset_convexHull ℝ _ (by simp)
    rcases abs_cases (x - 1) with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
      rcases abs_cases (y - 4) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> rw [ha, hb] at hxy
    · have key := combo_three_mem hconv hO hD hC (w₀ := 1 - (x - 1) - (y - 4) / 4)
        (w₁ := x - 1) (w₂ := (y - 4) / 4) (by linarith) (by linarith) (by linarith) (by ring)
      convert key using 1
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    · have key := combo_three_mem hconv hO hD hA (w₀ := 1 - (x - 1) + (y - 4) / 4)
        (w₁ := x - 1) (w₂ := -(y - 4) / 4) (by linarith) (by linarith) (by linarith) (by ring)
      convert key using 1
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    · have key := combo_three_mem hconv hO hB hC (w₀ := 1 + (x - 1) - (y - 4) / 4)
        (w₁ := -(x - 1)) (w₂ := (y - 4) / 4) (by linarith) (by linarith) (by linarith) (by ring)
      convert key using 1
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    · have key := combo_three_mem hconv hO hB hA (w₀ := 1 + (x - 1) + (y - 4) / 4)
        (w₁ := -(x - 1)) (w₂ := -(y - 4) / 4) (by linarith) (by linarith) (by linarith) (by ring)
      convert key using 1
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring

/-- The eleven exponent pairs of
`ℓ - 2ℓm - 3ℓm² + 2ℓm³ - m⁴ + 6ℓm⁴ - ℓ²m⁴ + 2ℓm⁵ - 3ℓm⁶ - 2ℓm⁷ + ℓm⁸`, with `ℓ = X 0` and
`m = X 1`. -/
theorem expPairs_figureEight_hyp :
    expPairs (X 0 - 2 * X 0 * X 1 - 3 * X 0 * X 1 ^ 2 + 2 * X 0 * X 1 ^ 3 - X 1 ^ 4
        + 6 * X 0 * X 1 ^ 4 - X 0 ^ 2 * X 1 ^ 4 + 2 * X 0 * X 1 ^ 5 - 3 * X 0 * X 1 ^ 6
        - 2 * X 0 * X 1 ^ 7 + X 0 * X 1 ^ 8 : MvPolynomial (Fin 2) ℤ) =
      {(1, 0), (1, 1), (1, 2), (1, 3), (0, 4), (1, 4), (2, 4), (1, 5), (1, 6), (1, 7), (1, 8)} := by
  refine (expPairs_eq_of_list [(1, 0, 1), (1, 1, -2), (1, 2, -3), (1, 3, 2), (0, 4, -1),
    (1, 4, 6), (2, 4, -1), (1, 5, 2), (1, 6, -3), (1, 7, -2), (1, 8, 1)] ?_ (by decide)
    (by decide)).trans (by decide)
  simp
  ring

/-- The hull of the eleven points `(1, k)`, `0 ≤ k ≤ 8`, `(0, 4)` and `(2, 4)` has the four edges
of the rhombus with corners `(1, 0)`, `(0, 4)`, `(1, 8)`, `(2, 4)`. -/
theorem edges_figureEight_hyp :
    edges {(1, 0), (1, 1), (1, 2), (1, 3), (0, 4), (1, 4), (2, 4), (1, 5), (1, 6), (1, 7),
        (1, 8)} =
      {((1, 0), (0, 4)), ((0, 4), (1, 0)), ((0, 4), (1, 8)), ((1, 8), (0, 4)),
        ((1, 8), (2, 4)), ((2, 4), (1, 8)), ((2, 4), (1, 0)), ((1, 0), (2, 4))} := by
  decide

/-- The convex hull of the eleven points `(1, k)`, `0 ≤ k ≤ 8`, `(0, 4)` and `(2, 4)` of the real
plane is the filled rhombus `4 |x - 1| + |y - 4| ≤ 4`. -/
theorem convexHull_rhombus_column :
    convexHull ℝ {((1 : ℝ), (0 : ℝ)), (1, 1), (1, 2), (1, 3), (0, 4), (1, 4), (2, 4), (1, 5),
        (1, 6), (1, 7), (1, 8)} =
      {q : ℝ × ℝ | 4 * |q.1 - 1| + |q.2 - 4| ≤ 4} := by
  apply Set.Subset.antisymm
  · have hconv : Convex ℝ {q : ℝ × ℝ | 4 * |q.1 - 1| + |q.2 - 4| ≤ 4} := by
      rw [← convexHull_rhombus]
      exact convex_convexHull ℝ _
    refine convexHull_min ?_ hconv
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      norm_num [abs_of_nonneg, abs_of_nonpos]
  · rw [← convexHull_rhombus]
    apply convexHull_mono
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
    tauto

end PlaneConvex
