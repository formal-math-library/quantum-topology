/-
The standard segment subdivided at its midpoint, as the image of a path with two edges.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Lemmas.SimplicialComplex.LinearImage

/-!
# A path with two edges and the halved segment

The path with two edges `{0, 1}` and `{1, 2}` has its standard realisation in `Fin 3 →₀ ℝ`. The
linear map `Geometry.SimplicialComplex.foldTwoEdges` sends its three vertices to the first end,
the midpoint and the second end of the standard segment in `Fin 2 →₀ ℝ`; it is injective on the
path and takes it onto the segment. The image complex `Geometry.SimplicialComplex.halvedSegment`
is the standard segment subdivided at its midpoint. The file depends on Mathlib alone.
-/

open Set

namespace Geometry.SimplicialComplex

/-- The abstract path with the two edges `{0, 1}` and `{1, 2}` on three vertices. -/
def twoEdges : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1} ∨ s ⊆ {1, 2})}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t hts ht => ⟨ht, hs.2.imp hts.trans hts.trans⟩⟩

/-- The linear map `(Fin 3 →₀ ℝ) → (Fin 2 →₀ ℝ)` that sends the three basis vectors to the first
end, the midpoint and the second end of the standard segment. -/
noncomputable def foldTwoEdges : (Fin 3 →₀ ℝ) →ₗ[ℝ] (Fin 2 →₀ ℝ) :=
  Finsupp.linearCombination ℝ
    ![Finsupp.single 0 1, Finsupp.single 0 (1 / 2) + Finsupp.single 1 (1 / 2), Finsupp.single 1 1]

/-- The first coordinate of the folding map. -/
theorem foldTwoEdges_apply_zero (x : Fin 3 →₀ ℝ) : foldTwoEdges x 0 = x 0 + x 1 / 2 := by
  simp [foldTwoEdges, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  ring

/-- The second coordinate of the folding map. -/
theorem foldTwoEdges_apply_one (x : Fin 3 →₀ ℝ) : foldTwoEdges x 1 = x 1 / 2 + x 2 := by
  simp [foldTwoEdges, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  ring

/-- The polyhedron of the path with two edges in coordinates. -/
theorem mem_space_onFinsupp_twoEdges (x : Fin 3 →₀ ℝ) :
    x ∈ (onFinsupp (𝕜 := ℝ) twoEdges).space ↔
      (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 = 1 ∧ (x 2 = 0 ∨ x 0 = 0) := by
  constructor
  · intro hx
    obtain ⟨h0, h1⟩ := sum_eq_one_of_mem_space_onFinsupp hx
    rw [Fin.sum_univ_three] at h1
    obtain ⟨s, ⟨-, hs⟩, -, -, hoff⟩ := (mem_space_onFinsupp twoEdges x).1 hx
    refine ⟨h0, h1, hs.imp (fun h => hoff 2 fun h2 => ?_) fun h => hoff 0 fun h2 => ?_⟩
    · simpa using h h2
    · simpa using h h2
  · rintro ⟨h0, h1, h | h⟩
    · refine (mem_space_onFinsupp twoEdges x).2 ⟨{0, 1}, ⟨by simp, Or.inl subset_rfl⟩, h0, ?_, ?_⟩
      · rw [Finset.sum_pair (by decide)]
        linarith
      · intro i hi
        fin_cases i
        · simp at hi
        · simp at hi
        · exact h
    · refine (mem_space_onFinsupp twoEdges x).2 ⟨{1, 2}, ⟨by simp, Or.inr subset_rfl⟩, h0, ?_, ?_⟩
      · rw [Finset.sum_pair (by decide)]
        linarith
      · intro i hi
        fin_cases i
        · exact h
        · simp at hi
        · simp at hi

/-- The polyhedron of the standard segment in coordinates. -/
theorem mem_space_onFinsupp_top_two (y : Fin 2 →₀ ℝ) :
    y ∈ (onFinsupp (𝕜 := ℝ) (⊤ : PreAbstractSimplicialComplex (Fin 2))).space ↔
      0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1 := by
  constructor
  · intro hy
    obtain ⟨h0, h1⟩ := sum_eq_one_of_mem_space_onFinsupp hy
    rw [Fin.sum_univ_two] at h1
    exact ⟨h0 0, h0 1, h1⟩
  · rintro ⟨h0, h1, h2⟩
    refine (mem_space_onFinsupp _ y).2 ⟨Finset.univ, Finset.univ_nonempty, fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · exact h0
      · exact h1
    · rw [Fin.sum_univ_two]
      exact h2
    · intro i hi
      exact absurd (Finset.mem_univ i) hi

/-- The folding map is injective on the path with two edges. -/
theorem injOn_foldTwoEdges : InjOn foldTwoEdges (onFinsupp (𝕜 := ℝ) twoEdges).space := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1, hx2⟩ := (mem_space_onFinsupp_twoEdges x).1 hx
  obtain ⟨hy0, hy1, hy2⟩ := (mem_space_onFinsupp_twoEdges y).1 hy
  have e0 := congrArg (fun z : Fin 2 →₀ ℝ => z 0) hxy
  have e1 := congrArg (fun z : Fin 2 →₀ ℝ => z 1) hxy
  simp only [foldTwoEdges_apply_zero, foldTwoEdges_apply_one] at e0 e1
  have a0 := hx0 0
  have a2 := hx0 2
  have b0 := hy0 0
  have b2 := hy0 2
  ext i
  fin_cases i
  · show x 0 = y 0
    rcases hx2 with h | h <;> rcases hy2 with h' | h' <;> linarith
  · show x 1 = y 1
    rcases hx2 with h | h <;> rcases hy2 with h' | h' <;> linarith
  · show x 2 = y 2
    rcases hx2 with h | h <;> rcases hy2 with h' | h' <;> linarith


/-- The folding map takes the path with two edges onto the standard segment. -/
theorem image_foldTwoEdges :
    foldTwoEdges '' (onFinsupp (𝕜 := ℝ) twoEdges).space =
      (onFinsupp (𝕜 := ℝ) (⊤ : PreAbstractSimplicialComplex (Fin 2))).space := by
  ext y
  rw [mem_space_onFinsupp_top_two]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, -⟩ := (mem_space_onFinsupp_twoEdges x).1 hx
    rw [foldTwoEdges_apply_zero, foldTwoEdges_apply_one]
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    rcases le_total (y 1) (y 0) with h | h
    · refine ⟨Finsupp.single 0 (y 0 - y 1) + Finsupp.single 1 (2 * y 1), ?_, ?_⟩
      · refine (mem_space_onFinsupp_twoEdges _).2 ⟨fun i => ?_, ?_, Or.inl ?_⟩
        · fin_cases i <;> simp <;> linarith
        · simp
          linarith
        · simp
      · ext i
        fin_cases i
        · simp [foldTwoEdges_apply_zero]
        · simp [foldTwoEdges_apply_one]
    · refine ⟨Finsupp.single 1 (2 * y 0) + Finsupp.single 2 (y 1 - y 0), ?_, ?_⟩
      · refine (mem_space_onFinsupp_twoEdges _).2 ⟨fun i => ?_, ?_, Or.inr ?_⟩
        · fin_cases i <;> simp <;> linarith
        · simp
          linarith
        · simp
      · ext i
        fin_cases i
        · simp [foldTwoEdges_apply_zero]
        · simp [foldTwoEdges_apply_one]

/-- The standard segment subdivided at its midpoint: the image of the path with two edges under
the folding map. Its vertices are the two ends and the midpoint of the standard segment. -/
noncomputable def halvedSegment : SimplicialComplex ℝ (Fin 2 →₀ ℝ) :=
  (onFinsupp (𝕜 := ℝ) twoEdges).imageOfInjOn foldTwoEdges injOn_foldTwoEdges

/-- The halved segment has the polyhedron of the standard segment. -/
theorem space_halvedSegment :
    halvedSegment.space =
      (onFinsupp (𝕜 := ℝ) (⊤ : PreAbstractSimplicialComplex (Fin 2))).space :=
  (space_imageOfInjOn _ _ _).trans image_foldTwoEdges

/-- The halved segment has finitely many faces. -/
theorem finite_faces_halvedSegment : halvedSegment.faces.Finite :=
  finite_faces_imageOfInjOn _ _ _ (finite_faces_onFinsupp twoEdges)

/-- Each face of the halved segment lies in one half of the segment: on its convex hull the
first coordinate is at least the second, or at most the second. -/
theorem le_or_le_of_mem_faces_halvedSegment {t : Finset (Fin 2 →₀ ℝ)}
    (ht : t ∈ halvedSegment.faces) :
    (∀ y ∈ convexHull ℝ (t : Set (Fin 2 →₀ ℝ)), y 1 ≤ y 0) ∨
      ∀ y ∈ convexHull ℝ (t : Set (Fin 2 →₀ ℝ)), y 0 ≤ y 1 := by
  obtain ⟨s, hs, rfl⟩ := ht
  obtain ⟨u, ⟨-, hu⟩, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hs
  rw [Finset.coe_image, ← foldTwoEdges.image_convexHull]
  refine hu.imp (fun h => ?_) fun h => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h0, -, hoff⟩ := (mem_convexHull_image_single u x).1 hx
    have h2 : x 2 = 0 := hoff 2 fun h2 => by simpa using h h2
    have a0 := h0 0
    rw [foldTwoEdges_apply_zero, foldTwoEdges_apply_one]
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h0, -, hoff⟩ := (mem_convexHull_image_single u x).1 hx
    have h2 : x 0 = 0 := hoff 0 fun h2 => by simpa using h h2
    have a0 := h0 2
    rw [foldTwoEdges_apply_zero, foldTwoEdges_apply_one]
    linarith

/-- The links of the three vertices of the path with two edges, by index sets: the two ends for
the middle vertex, and the middle vertex for each end. -/
theorem setOf_mem_faces_twoEdges_disjoint :
    {u | u ∈ twoEdges.faces ∧ Disjoint {1} u ∧ {1} ∪ u ∈ twoEdges.faces} =
        ({{0}, {2}} : Set (Finset (Fin 3))) ∧
      {u | u ∈ twoEdges.faces ∧ Disjoint {0} u ∧ {0} ∪ u ∈ twoEdges.faces} =
        ({{1}} : Set (Finset (Fin 3))) ∧
      {u | u ∈ twoEdges.faces ∧ Disjoint {2} u ∧ {2} ∪ u ∈ twoEdges.faces} =
        ({{1}} : Set (Finset (Fin 3))) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext u
    simp only [twoEdges, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert u
    decide

end Geometry.SimplicialComplex
