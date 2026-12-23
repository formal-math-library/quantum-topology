/-
The square is a combinatorial circle; vertex links in standard realisations that are triangles
or squares.
-/
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.SimplicialComplex.OnFinsuppLink
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryManifold

/-!
# The square is a combinatorial circle

* `Geometry.SimplicialComplex.mem_space_onFinsupp_iff_sum`: the polyhedron of a standard
  realisation over a finite index type, by the supports of its points.
* `Geometry.SimplicialComplex.mem_space_stdSimplexBoundary`: the polyhedron of the boundary of
  the standard simplex: the points of the simplex with a vanishing coordinate.
* `Geometry.SimplicialComplex.square`, `Geometry.SimplicialComplex.foldSquare`: the cycle with
  four edges, and the linear map that takes three of its vertices to the vertices of the triangle
  and the fourth to the midpoint of an edge. It restricts to a bijection from the square onto the
  boundary of the triangle (`Geometry.SimplicialComplex.bijOn_foldSquare`).
* `Geometry.SimplicialComplex.isCombinatorialSphere_link_of_triangle`,
  `Geometry.SimplicialComplex.isCombinatorialSphere_link_of_square`: in a standard realisation, a
  vertex whose link is a copy of the boundary of the triangle, or of the square, has a
  combinatorial circle as its link.
-/

open Set

namespace Geometry.SimplicialComplex

section Support

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polyhedron of the standard realisation of `P` over a finite index type: the vectors with
nonnegative coordinates of sum `1` whose support is a face of `P`. -/
theorem mem_space_onFinsupp_iff_sum (P : PreAbstractSimplicialComplex ι) (y : ι →₀ ℝ) :
    y ∈ (onFinsupp (𝕜 := ℝ) P).space ↔
      (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ y.support ∈ P.faces := by
  constructor
  · intro hy
    obtain ⟨s, hs, h0, h1, hoff⟩ := (mem_space_onFinsupp P y).1 hy
    have hsum : ∑ i, y i = 1 := by
      rw [← h1]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hoff i hi).symm
    have hsub : y.support ⊆ s := fun i hi => by
      by_contra his
      exact Finsupp.mem_support_iff.1 hi (hoff i his)
    have hne : y.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
      rintro rfl
      simp at hsum
    exact ⟨h0, hsum, (P.isRelLowerSet_faces hs).2 hsub hne⟩
  · rintro ⟨h0, h1, hs⟩
    refine (mem_space_onFinsupp P y).2
      ⟨y.support, hs, h0, ?_, fun i hi => Finsupp.notMem_support_iff.1 hi⟩
    rw [← h1]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi

omit [DecidableEq ι] in
/-- A vector with coordinates of sum `1` has nonempty support. -/
theorem support_nonempty_of_sum_eq_one {y : ι →₀ ℝ} (h : ∑ i, y i = 1) : y.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
  rintro rfl
  simp at h

end Support

/-- The polyhedron of the boundary of the standard `n`-simplex: the vectors with nonnegative
coordinates of sum `1`, one of which vanishes. -/
theorem mem_space_stdSimplexBoundary (n : ℕ) (y : Fin (n + 1) →₀ ℝ) :
    y ∈ (stdSimplexBoundary n).space ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∃ i, y i = 0 := by
  unfold stdSimplexBoundary
  rw [mem_space_onFinsupp_iff_sum]
  refine and_congr_right fun _ => and_congr_right fun hsum => ?_
  show (y.support.Nonempty ∧ y.support ≠ Finset.univ) ↔ _
  rw [Ne, Finset.eq_univ_iff_forall, not_forall]
  simp only [support_nonempty_of_sum_eq_one hsum, true_and, Finsupp.mem_support_iff, not_not]

/-- The link of a vertex of a standard realisation is the standard realisation of a complex `Q`
whose faces are the faces of `P` that miss the vertex and span a face of `P` with it. -/
theorem link_single_onFinsupp {ι : Type*} [DecidableEq ι] (P Q : PreAbstractSimplicialComplex ι)
    (i : ι)
    (h : ∀ u : Finset ι, u ∈ Q.faces ↔ u ∈ P.faces ∧ Disjoint {i} u ∧ {i} ∪ u ∈ P.faces) :
    (onFinsupp (𝕜 := ℝ) P).link {Finsupp.single i 1} = onFinsupp Q := by
  have key : ∀ u : Finset ι, (u.image fun j => Finsupp.single j (1 : ℝ)) ∈
      ((onFinsupp (𝕜 := ℝ) P).link {Finsupp.single i 1}).faces ↔ u ∈ Q.faces := by
    intro u
    have hlink := image_single_mem_faces_link_onFinsupp_iff P {i} u
    rw [Finset.image_singleton] at hlink
    rw [hlink, h]
  refine SimplicialComplex.ext (Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩)
  · obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
    exact (image_single_mem_faces_onFinsupp Q u).2 ((key u).1 ht)
  · obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    exact (key u).2 hu

/-- A linear left inverse of the relabelling map of an injective `f` restricts to a bijection
from the standard realisation of the relabelled complex onto that of the complex. -/
theorem bijOn_leftInverse_lmapDomain {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (P : PreAbstractSimplicialComplex ι) {f : ι → κ} (Ψ : (κ →₀ ℝ) →ₗ[ℝ] (ι →₀ ℝ))
    (hΨ : ∀ x, Ψ (Finsupp.lmapDomain ℝ ℝ f x) = x) :
    BijOn Ψ (onFinsupp (𝕜 := ℝ) (P.map f)).space (onFinsupp (𝕜 := ℝ) P).space := by
  rw [← image_lmapDomain_space_onFinsupp P f]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rwa [hΨ]
  · rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ hxx'
    rw [hΨ, hΨ] at hxx'
    rw [hxx']
  · intro x hx
    exact ⟨_, ⟨x, hx, rfl⟩, hΨ x⟩

/-! ### The square -/

/-- The square: the cycle `0 - 1 - 2 - 3 - 0` on four vertices, whose faces are the nonempty
sets of vertices containing neither diagonal. -/
def square : PreAbstractSimplicialComplex (Fin 4) where
  faces := {u | u.Nonempty ∧ ¬ {0, 2} ⊆ u ∧ ¬ {1, 3} ⊆ u}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t hts ht =>
      ⟨ht, fun h => hs.2.1 (h.trans hts), fun h => hs.2.2 (h.trans hts)⟩⟩

/-- The linear map `(Fin 4 →₀ ℝ) → (Fin 3 →₀ ℝ)` that sends the vertices `0, 1, 2` of the square
to the vertices of the triangle and the vertex `3` to the midpoint of the edge `{0, 2}`. -/
noncomputable def foldSquare : (Fin 4 →₀ ℝ) →ₗ[ℝ] (Fin 3 →₀ ℝ) :=
  Finsupp.linearCombination ℝ
    ![Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1,
      Finsupp.single 0 (1 / 2) + Finsupp.single 2 (1 / 2)]

/-- The first coordinate of the folding map. -/
theorem foldSquare_apply_zero (x : Fin 4 →₀ ℝ) : foldSquare x 0 = x 0 + x 3 / 2 := by
  simp [foldSquare, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_four]
  ring

/-- The second coordinate of the folding map. -/
theorem foldSquare_apply_one (x : Fin 4 →₀ ℝ) : foldSquare x 1 = x 1 := by
  simp [foldSquare, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_four]

/-- The third coordinate of the folding map. -/
theorem foldSquare_apply_two (x : Fin 4 →₀ ℝ) : foldSquare x 2 = x 2 + x 3 / 2 := by
  simp [foldSquare, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_four]
  ring

/-- The polyhedron of the square in coordinates. -/
theorem mem_space_onFinsupp_square (x : Fin 4 →₀ ℝ) :
    x ∈ (onFinsupp (𝕜 := ℝ) square).space ↔
      (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 = 1 ∧ (x 0 = 0 ∨ x 2 = 0) ∧ (x 1 = 0 ∨ x 3 = 0) := by
  rw [mem_space_onFinsupp_iff_sum, Fin.sum_univ_four]
  refine and_congr_right fun _ => and_congr_right fun hsum => ?_
  have hne : x.support.Nonempty :=
    support_nonempty_of_sum_eq_one (by rw [Fin.sum_univ_four]; exact hsum)
  show (x.support.Nonempty ∧ ¬ {0, 2} ⊆ x.support ∧ ¬ {1, 3} ⊆ x.support) ↔ _
  simp only [hne, true_and, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finsupp.mem_support_iff, not_and_or, not_not]

/-- The folding map restricts to a bijection from the square onto the boundary of the
triangle. -/
theorem bijOn_foldSquare :
    BijOn foldSquare (onFinsupp (𝕜 := ℝ) square).space (stdSimplexBoundary 2).space := by
  refine ⟨fun x hx => ?_, fun x hx x' hx' hxx' => ?_, fun y hy => ?_⟩
  · obtain ⟨h0, h1, h02, h13⟩ := (mem_space_onFinsupp_square x).1 hx
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    refine (mem_space_stdSimplexBoundary 2 _).2 ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · show 0 ≤ foldSquare x 0
        rw [foldSquare_apply_zero]
        linarith
      · show 0 ≤ foldSquare x 1
        rw [foldSquare_apply_one]
        exact a1
      · show 0 ≤ foldSquare x 2
        rw [foldSquare_apply_two]
        linarith
    · rw [Fin.sum_univ_three, foldSquare_apply_zero, foldSquare_apply_one, foldSquare_apply_two]
      linarith
    · rcases h13 with h | h
      · exact ⟨1, by rw [foldSquare_apply_one, h]⟩
      · rcases h02 with h' | h'
        · exact ⟨0, by rw [foldSquare_apply_zero, h, h']; norm_num⟩
        · exact ⟨2, by rw [foldSquare_apply_two, h, h']; norm_num⟩
  · obtain ⟨h0, h1, h02, h13⟩ := (mem_space_onFinsupp_square x).1 hx
    obtain ⟨h0', h1', h02', h13'⟩ := (mem_space_onFinsupp_square x').1 hx'
    have e0 := congrArg (fun z : Fin 3 →₀ ℝ => z 0) hxx'
    have e1 := congrArg (fun z : Fin 3 →₀ ℝ => z 1) hxx'
    have e2 := congrArg (fun z : Fin 3 →₀ ℝ => z 2) hxx'
    simp only [foldSquare_apply_zero, foldSquare_apply_one, foldSquare_apply_two] at e0 e1 e2
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    have b0 := h0' 0
    have b1 := h0' 1
    have b2 := h0' 2
    have b3 := h0' 3
    ext i
    fin_cases i
    · show x 0 = x' 0
      rcases h02 with h | h <;> rcases h13 with k | k <;> rcases h02' with h' | h' <;>
        rcases h13' with k' | k' <;> linarith
    · show x 1 = x' 1
      exact e1
    · show x 2 = x' 2
      rcases h02 with h | h <;> rcases h13 with k | k <;> rcases h02' with h' | h' <;>
        rcases h13' with k' | k' <;> linarith
    · show x 3 = x' 3
      rcases h02 with h | h <;> rcases h13 with k | k <;> rcases h02' with h' | h' <;>
        rcases h13' with k' | k' <;> linarith
  · obtain ⟨h0, h1, hz⟩ := (mem_space_stdSimplexBoundary 2 y).1 hy
    rw [Fin.sum_univ_three] at h1
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    by_cases hy1 : y 1 = 0
    · rcases le_total (y 0) (y 2) with h | h
      · refine ⟨Finsupp.single 2 (y 2 - y 0) + Finsupp.single 3 (2 * y 0), ?_, ?_⟩
        · refine (mem_space_onFinsupp_square _).2 ⟨fun i => ?_, ?_, Or.inl ?_, Or.inl ?_⟩
          · fin_cases i <;> simp <;> linarith
          · simp
            linarith
          · simp
          · simp
        · ext i
          fin_cases i
          · simp [foldSquare_apply_zero]
          · simp [foldSquare_apply_one, hy1]
          · simp [foldSquare_apply_two]
      · refine ⟨Finsupp.single 0 (y 0 - y 2) + Finsupp.single 3 (2 * y 2), ?_, ?_⟩
        · refine (mem_space_onFinsupp_square _).2 ⟨fun i => ?_, ?_, Or.inr ?_, Or.inl ?_⟩
          · fin_cases i <;> simp <;> linarith
          · simp
            linarith
          · simp
          · simp
        · ext i
          fin_cases i
          · simp [foldSquare_apply_zero]
          · simp [foldSquare_apply_one, hy1]
          · simp [foldSquare_apply_two]
    · have hz' : y 0 = 0 ∨ y 2 = 0 := by
        obtain ⟨i, hi⟩ := hz
        fin_cases i
        · exact Or.inl hi
        · exact absurd hi hy1
        · exact Or.inr hi
      refine ⟨Finsupp.single 0 (y 0) + Finsupp.single 1 (y 1) + Finsupp.single 2 (y 2), ?_, ?_⟩
      · refine (mem_space_onFinsupp_square _).2 ⟨fun i => ?_, ?_, ?_, Or.inr ?_⟩
        · fin_cases i <;> simp <;> assumption
        · simp
          linarith
        · simpa using hz'
        · simp
      · ext i
        fin_cases i
        · simp [foldSquare_apply_zero]
        · simp [foldSquare_apply_one]
        · simp [foldSquare_apply_two]

/-- The standard realisation of a relabelled square is a combinatorial circle. -/
theorem isCombinatorialSphere_onFinsupp_square_map {κ : Type*} [Finite κ] [DecidableEq κ]
    {f : Fin 4 → κ} (hf : Function.Injective f) :
    (onFinsupp (𝕜 := ℝ) (square.map f)).IsCombinatorialSphere 1 := by
  obtain ⟨Ψ, hΨ⟩ := (Finsupp.lmapDomain ℝ ℝ f).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Finsupp.mapDomain_injective hf))
  have hbij := bijOn_foldSquare.comp
    (bijOn_leftInverse_lmapDomain square Ψ fun x => LinearMap.congr_fun hΨ x)
  exact ⟨PLEquiv.ofLinearBijOn (finite_faces_onFinsupp _) (finite_faces_onFinsupp _)
    (foldSquare ∘ₗ Ψ) hbij⟩

/-! ### Vertex links that are triangles or squares -/

section Links

variable {ι : Type*} [Finite ι] [DecidableEq ι] (P : PreAbstractSimplicialComplex ι) (i : ι)

/-- In a standard realisation, a vertex whose link is a copy of the boundary of the triangle has
a combinatorial circle as its link. -/
theorem isCombinatorialSphere_link_of_triangle {f : Fin 3 → ι} (hf : Function.Injective f)
    (h : ∀ u : Finset ι, u ∈ ((properFaces 2).map f).faces ↔
      u ∈ P.faces ∧ Disjoint {i} u ∧ {i} ∪ u ∈ P.faces) :
    ((onFinsupp (𝕜 := ℝ) P).link {Finsupp.single i 1}).IsCombinatorialSphere 1 := by
  rw [link_single_onFinsupp P _ i h]
  exact nonempty_plEquiv_onFinsupp_map (properFaces 2) hf

/-- In a standard realisation, a vertex whose link is a copy of the square has a combinatorial
circle as its link. -/
theorem isCombinatorialSphere_link_of_square {f : Fin 4 → ι} (hf : Function.Injective f)
    (h : ∀ u : Finset ι, u ∈ (square.map f).faces ↔
      u ∈ P.faces ∧ Disjoint {i} u ∧ {i} ∪ u ∈ P.faces) :
    ((onFinsupp (𝕜 := ℝ) P).link {Finsupp.single i 1}).IsCombinatorialSphere 1 := by
  rw [link_single_onFinsupp P _ i h]
  exact isCombinatorialSphere_onFinsupp_square_map hf

end Links

end Geometry.SimplicialComplex
