/-
The boundary of the tetrahedron in `ℕ → ℝ`, its subdivision at the centre of a face, and the
piecewise linear sphere in `ℝ⁴` that both triangulate.
-/
import Canon.Lemmas.SimplicialComplex.SquareCircle
import Canon.Topology.PiecewiseLinear.Bistellar
import Canon.Topology.PiecewiseLinear.CombinatorialManifold

/-!
# A Pachner move on the boundary of the tetrahedron

The boundary of the tetrahedron has four triangles. Subdividing the triangle `{1, 2, 3}` at a new
vertex `4` (a 1–3 Pachner move) gives a complex with six triangles. Both are realised on the
coordinate vectors of `ℕ → ℝ`, as `coarse` and `fine`, and the linear map `foldSeq`, which sends
the new vertex to the centre of the subdivided triangle and fixes the other vertices, takes the
polyhedron of `fine` bijectively onto that of `coarse`.

* `tetra`, `stellar`: the two abstract complexes on `Fin 5`; `stellar_eq_bistellarFlip`,
  `isBistellarPair_tetra`: the second is a bistellar flip of the first.
* `fold`, `bijOn_fold`: the subdivision map in standard coordinates.
* `isCombinatorialManifold_onFinsupp_stellar`: the subdivided complex is a closed combinatorial
  surface: two vertex links are triangles and three are squares.
* `coarse`, `fine`, `tetraR4`, `spherePL`: the complexes in `ℕ → ℝ`, the boundary of the
  tetrahedron in `ℝ⁴`, and the piecewise linear structure it gives its polyhedron.
* `coarseHomeo`, `fineHomeo`: the homeomorphisms from the polyhedra of `coarse` and `fine` to the
  sphere in `ℝ⁴`, piecewise linear in both directions, with transition `foldSeq`.
* `exists_foldSeq_mem_convexHull`, `bistellarEquivalent_coarse_fine`,
  `not_convexHull_triangle_subset_image_foldSeq`: `fine` refines `coarse`, by a bistellar move,
  and `coarse` does not refine `fine`.
* `PreAbstractSimplicialComplex.bistellarFlip_map_of_injective`,
  `PreAbstractSimplicialComplex.IsBistellarPair.map_of_injective`: bistellar moves are carried
  along injective relabellings of the vertices.
-/

open Set

/-! ### Relabelling a bistellar move -/

namespace PreAbstractSimplicialComplex

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- An injective relabelling of the vertices commutes with bistellar flips. -/
theorem bistellarFlip_map_of_injective (K : PreAbstractSimplicialComplex ι) {g : ι → κ}
    (hg : Function.Injective g) (A B : Finset ι) :
    (K.bistellarFlip A B).map g = (K.map g).bistellarFlip (A.image g) (B.image g) := by
  ext t
  constructor
  · rintro ⟨s, hs | hs, rfl⟩
    · exact Or.inl ⟨⟨s, hs.1, rfl⟩, fun h => hs.2 ((Finset.image_subset_image_iff hg).1 h)⟩
    · refine Or.inr ⟨hs.1.image g, ?_, fun h => hs.2.2 ((Finset.image_subset_image_iff hg).1 h)⟩
      rw [← Finset.image_union]
      exact Finset.image_subset_image hs.2.1
  · rintro (⟨⟨s, hs, rfl⟩, hA⟩ | ⟨hne, hsub, hA⟩)
    · exact ⟨s, Or.inl ⟨hs, fun h => hA (Finset.image_subset_image h)⟩, rfl⟩
    · rw [← Finset.image_union] at hsub
      obtain ⟨s, hs, rfl⟩ := Finset.subset_image_iff.1 hsub
      exact ⟨s, Or.inr ⟨Finset.image_nonempty.1 hne, hs,
        fun h => hA (Finset.image_subset_image h)⟩, rfl⟩

/-- An injective relabelling of the vertices takes a pair supporting a bistellar move to such a
pair. -/
theorem IsBistellarPair.map_of_injective {K : PreAbstractSimplicialComplex ι} {A B : Finset ι}
    (h : K.IsBistellarPair A B) {g : ι → κ} (hg : Function.Injective g) :
    (K.map g).IsBistellarPair (A.image g) (B.image g) := by
  obtain ⟨hA, hB, hdisj, hBK, hlink⟩ := h
  refine ⟨⟨A, hA, rfl⟩, hB.image g, (Finset.disjoint_image hg).2 hdisj, ?_, fun t ht htd => ?_⟩
  · rintro ⟨s, hs, hsB⟩
    exact hBK (Finset.image_injective hg hsB ▸ hs)
  · constructor
    · rintro ⟨s, hs, hsA⟩
      replace hsA : s.image g = A.image g ∪ t := hsA
      have hts : t ⊆ s.image g := hsA ▸ Finset.subset_union_right
      obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.1 hts
      have hd : Disjoint A t' := (Finset.disjoint_image hg).1 htd
      rw [← Finset.image_union] at hsA
      have hss : t' ⊂ B :=
        (hlink t' (Finset.image_nonempty.1 ht) hd).1 (Finset.image_injective hg hsA ▸ hs)
      exact (Finset.image_ssubset_image hg).2 hss
    · intro htB
      obtain ⟨t', -, rfl⟩ := Finset.subset_image_iff.1 htB.subset
      have hd : Disjoint A t' := (Finset.disjoint_image hg).1 htd
      have hss : t' ⊂ B := (Finset.image_ssubset_image hg).1 htB
      rw [← Finset.image_union]
      exact ⟨A ∪ t', (hlink t' (Finset.image_nonempty.1 ht) hd).2 hss, rfl⟩

end PreAbstractSimplicialComplex

namespace Geometry.SimplicialComplex.StellarTetra

/-! ### The abstract complexes -/

/-- The boundary of the tetrahedron with vertices `0, 1, 2, 3`, as a complex on `Fin 5`: the
vertex `4` is not used. -/
def tetra : PreAbstractSimplicialComplex (Fin 5) :=
  (properFaces 3).map Fin.castSucc

/-- The boundary of the tetrahedron with the triangle `{1, 2, 3}` subdivided at the new vertex
`4`: the nonempty sets of vertices that contain neither `{1, 2, 3}` nor `{0, 4}`. -/
def stellar : PreAbstractSimplicialComplex (Fin 5) where
  faces := {u | u.Nonempty ∧ ¬ {1, 2, 3} ⊆ u ∧ ¬ {0, 4} ⊆ u}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t hts ht =>
      ⟨ht, fun h => hs.2.1 (h.trans hts), fun h => hs.2.2 (h.trans hts)⟩⟩

/-- Decided by enumeration: a set `u` of vertices is nonempty and contains neither `{1, 2, 3}` nor
`{0, 4}` if and only if it does not contain `{1, 2, 3}` and is either the image under `Fin.castSucc`
of a proper nonempty subset of `Fin 4` or a nonempty subset of `{1, 2, 3} ∪ {4}`. -/
theorem flip_aux : ∀ u : Finset (Fin 5), (u.Nonempty ∧ ¬ {1, 2, 3} ⊆ u ∧ ¬ {0, 4} ⊆ u) ↔
    ((∃ w : Finset (Fin 4), (w.Nonempty ∧ w ≠ Finset.univ) ∧ w.image Fin.castSucc = u) ∧
      ¬ {1, 2, 3} ⊆ u) ∨ (u.Nonempty ∧ u ⊆ {1, 2, 3} ∪ {4} ∧ ¬ {1, 2, 3} ⊆ u) := by
  decide

/-- The subdivided complex is the bistellar flip of the boundary of the tetrahedron along the
triangle `{1, 2, 3}` and the new vertex `4`. -/
theorem stellar_eq_bistellarFlip : stellar = tetra.bistellarFlip {1, 2, 3} {4} := by
  ext u
  exact flip_aux u

/-- Decided by enumeration: `{1, 2, 3}` is the image under `Fin.castSucc` of a proper nonempty
subset of `Fin 4`, the set `{4}` is nonempty, disjoint from `{1, 2, 3}` and not such an image, and
for a nonempty set `t` disjoint from `{1, 2, 3}` the union `{1, 2, 3} ∪ t` is such an image if and
only if `t` is a proper subset of `{4}`. -/
theorem pair_aux : (∃ w : Finset (Fin 4), (w.Nonempty ∧ w ≠ Finset.univ) ∧
      w.image Fin.castSucc = ({1, 2, 3} : Finset (Fin 5))) ∧
    ({4} : Finset (Fin 5)).Nonempty ∧ Disjoint ({1, 2, 3} : Finset (Fin 5)) {4} ∧
    (¬ ∃ w : Finset (Fin 4), (w.Nonempty ∧ w ≠ Finset.univ) ∧
      w.image Fin.castSucc = ({4} : Finset (Fin 5))) ∧
    ∀ t : Finset (Fin 5), t.Nonempty → Disjoint ({1, 2, 3} : Finset (Fin 5)) t →
      ((∃ w : Finset (Fin 4), (w.Nonempty ∧ w ≠ Finset.univ) ∧
        w.image Fin.castSucc = {1, 2, 3} ∪ t) ↔ t ⊂ {4}) := by
  decide

/-- The triangle `{1, 2, 3}` and the new vertex `4` support a bistellar move in the boundary of
the tetrahedron. -/
theorem isBistellarPair_tetra : tetra.IsBistellarPair {1, 2, 3} {4} :=
  pair_aux

/-! ### The subdivision map in standard coordinates -/

/-- The linear map `(Fin 5 →₀ ℝ) → (Fin 4 →₀ ℝ)` that fixes the vertices `0, 1, 2, 3` and sends
the new vertex `4` to the centre of the triangle `{1, 2, 3}`. -/
noncomputable def fold : (Fin 5 →₀ ℝ) →ₗ[ℝ] (Fin 4 →₀ ℝ) :=
  Finsupp.linearCombination ℝ
    ![Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1, Finsupp.single 3 1,
      Finsupp.single 1 (1 / 3) + Finsupp.single 2 (1 / 3) + Finsupp.single 3 (1 / 3)]

/-- The coordinate of `fold x` at the vertex `0` is `x 0`. -/
theorem fold_apply_zero (x : Fin 5 →₀ ℝ) : fold x 0 = x 0 := by
  simp [fold, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_five]

/-- The coordinate of `fold x` at the vertex `1` is `x 1 + x 4 / 3`. -/
theorem fold_apply_one (x : Fin 5 →₀ ℝ) : fold x 1 = x 1 + x 4 / 3 := by
  simp [fold, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_five]
  ring

/-- The coordinate of `fold x` at the vertex `2` is `x 2 + x 4 / 3`. -/
theorem fold_apply_two (x : Fin 5 →₀ ℝ) : fold x 2 = x 2 + x 4 / 3 := by
  simp [fold, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_five]
  ring

/-- The coordinate of `fold x` at the vertex `3` is `x 3 + x 4 / 3`. -/
theorem fold_apply_three (x : Fin 5 →₀ ℝ) : fold x 3 = x 3 + x 4 / 3 := by
  simp [fold, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_five]
  ring

/-- The polyhedron of the subdivided complex in coordinates. -/
theorem mem_space_onFinsupp_stellar (x : Fin 5 →₀ ℝ) :
    x ∈ (onFinsupp (𝕜 := ℝ) stellar).space ↔
      (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 + x 4 = 1 ∧
        (x 1 = 0 ∨ x 2 = 0 ∨ x 3 = 0) ∧ (x 0 = 0 ∨ x 4 = 0) := by
  rw [mem_space_onFinsupp_iff_sum, Fin.sum_univ_five]
  refine and_congr_right fun _ => and_congr_right fun hsum => ?_
  have hne : x.support.Nonempty :=
    support_nonempty_of_sum_eq_one (by rw [Fin.sum_univ_five]; exact hsum)
  show (x.support.Nonempty ∧ ¬ {1, 2, 3} ⊆ x.support ∧ ¬ {0, 4} ⊆ x.support) ↔ _
  simp only [hne, true_and, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finsupp.mem_support_iff, not_and_or, not_not]

/-- The subdivision map restricts to a bijection from the polyhedron of the subdivided complex
onto the boundary of the standard tetrahedron. -/
theorem bijOn_fold :
    BijOn fold (onFinsupp (𝕜 := ℝ) stellar).space (stdSimplexBoundary 3).space := by
  refine ⟨fun x hx => ?_, fun x hx x' hx' hxx' => ?_, fun y hy => ?_⟩
  · obtain ⟨h0, h1, h123, h04⟩ := (mem_space_onFinsupp_stellar x).1 hx
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    have a4 := h0 4
    refine (mem_space_stdSimplexBoundary 3 _).2 ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · show 0 ≤ fold x 0
        rw [fold_apply_zero]
        exact a0
      · show 0 ≤ fold x 1
        rw [fold_apply_one]
        linarith
      · show 0 ≤ fold x 2
        rw [fold_apply_two]
        linarith
      · show 0 ≤ fold x 3
        rw [fold_apply_three]
        linarith
    · rw [Fin.sum_univ_four, fold_apply_zero, fold_apply_one, fold_apply_two, fold_apply_three]
      linarith
    · rcases h04 with h | h
      · exact ⟨0, by rw [fold_apply_zero, h]⟩
      · rcases h123 with h' | h' | h'
        · exact ⟨1, by rw [fold_apply_one, h, h']; norm_num⟩
        · exact ⟨2, by rw [fold_apply_two, h, h']; norm_num⟩
        · exact ⟨3, by rw [fold_apply_three, h, h']; norm_num⟩
  · obtain ⟨h0, h1, h123, -⟩ := (mem_space_onFinsupp_stellar x).1 hx
    obtain ⟨h0', h1', h123', -⟩ := (mem_space_onFinsupp_stellar x').1 hx'
    have e0 := congrArg (fun z : Fin 4 →₀ ℝ => z 0) hxx'
    have e1 := congrArg (fun z : Fin 4 →₀ ℝ => z 1) hxx'
    have e2 := congrArg (fun z : Fin 4 →₀ ℝ => z 2) hxx'
    have e3 := congrArg (fun z : Fin 4 →₀ ℝ => z 3) hxx'
    simp only [fold_apply_zero, fold_apply_one, fold_apply_two, fold_apply_three] at e0 e1 e2 e3
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    have b1 := h0' 1
    have b2 := h0' 2
    have b3 := h0' 3
    ext i
    fin_cases i
    · show x 0 = x' 0
      exact e0
    · show x 1 = x' 1
      rcases h123 with h | h | h <;> rcases h123' with h' | h' | h' <;> linarith
    · show x 2 = x' 2
      rcases h123 with h | h | h <;> rcases h123' with h' | h' | h' <;> linarith
    · show x 3 = x' 3
      rcases h123 with h | h | h <;> rcases h123' with h' | h' | h' <;> linarith
    · show x 4 = x' 4
      rcases h123 with h | h | h <;> rcases h123' with h' | h' | h' <;> linarith
  · obtain ⟨h0, h1, hz⟩ := (mem_space_stdSimplexBoundary 3 y).1 hy
    rw [Fin.sum_univ_four] at h1
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    by_cases hy0 : y 0 = 0
    · obtain ⟨m, hm⟩ : ∃ m, m = min (y 1) (min (y 2) (y 3)) := ⟨_, rfl⟩
      have hm1 : m ≤ y 1 := hm ▸ min_le_left _ _
      have hm2 : m ≤ y 2 := hm ▸ (min_le_right _ _).trans (min_le_left _ _)
      have hm3 : m ≤ y 3 := hm ▸ (min_le_right _ _).trans (min_le_right _ _)
      have hm0 : 0 ≤ m := hm ▸ le_min a1 (le_min a2 a3)
      have hmin : m = y 1 ∨ m = y 2 ∨ m = y 3 := by
        rcases min_choice (y 1) (min (y 2) (y 3)) with h | h
        · exact Or.inl (hm.trans h)
        · rcases min_choice (y 2) (y 3) with h' | h'
          · exact Or.inr (Or.inl (hm.trans (h.trans h')))
          · exact Or.inr (Or.inr (hm.trans (h.trans h')))
      refine ⟨Finsupp.single 1 (y 1 - m) + Finsupp.single 2 (y 2 - m) +
        Finsupp.single 3 (y 3 - m) + Finsupp.single 4 (3 * m), ?_, ?_⟩
      · refine (mem_space_onFinsupp_stellar _).2 ⟨fun i => ?_, ?_, ?_, Or.inl ?_⟩
        · fin_cases i <;> simp <;> linarith
        · simp
          linarith
        · rcases hmin with h | h | h
          · exact Or.inl (by simp [h])
          · exact Or.inr (Or.inl (by simp [h]))
          · exact Or.inr (Or.inr (by simp [h]))
        · simp
      · ext i
        fin_cases i
        · simp [fold_apply_zero, hy0]
        · simp [fold_apply_one]
        · simp [fold_apply_two]
        · simp [fold_apply_three]
    · have hz' : y 1 = 0 ∨ y 2 = 0 ∨ y 3 = 0 := by
        obtain ⟨i, hi⟩ := hz
        fin_cases i
        · exact absurd hi hy0
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr hi)
      refine ⟨Finsupp.single 0 (y 0) + Finsupp.single 1 (y 1) + Finsupp.single 2 (y 2) +
        Finsupp.single 3 (y 3), ?_, ?_⟩
      · refine (mem_space_onFinsupp_stellar _).2 ⟨fun i => ?_, ?_, ?_, Or.inr ?_⟩
        · fin_cases i <;> simp <;> assumption
        · simp
          linarith
        · simpa using hz'
        · simp
      · ext i
        fin_cases i
        · simp [fold_apply_zero]
        · simp [fold_apply_one]
        · simp [fold_apply_two]
        · simp [fold_apply_three]

/-! ### The subdivided complex is a closed combinatorial surface -/

/-- Decided by enumeration: a set `u` of vertices is the image under `![1, 2, 3]` of a proper
nonempty subset of `Fin 3` if and only if `{0}` is disjoint from `u` and both `u` and `{0} ∪ u` are
nonempty and contain neither `{1, 2, 3}` nor `{0, 4}`. -/
theorem link_aux_zero : ∀ u : Finset (Fin 5),
    (∃ s : Finset (Fin 3), (s.Nonempty ∧ s ≠ Finset.univ) ∧ s.image ![1, 2, 3] = u) ↔
      (u.Nonempty ∧ ¬ {1, 2, 3} ⊆ u ∧ ¬ {0, 4} ⊆ u) ∧ Disjoint {0} u ∧
        (({0} ∪ u).Nonempty ∧ ¬ {1, 2, 3} ⊆ {0} ∪ u ∧ ¬ {0, 4} ⊆ {0} ∪ u) := by
  decide

/-- Decided by enumeration: a set `u` of vertices is the image under `![0, 2, 4, 3]` of a nonempty
subset of `Fin 4` containing neither `{0, 2}` nor `{1, 3}` if and only if `{1}` is disjoint from `u`
and both `u` and `{1} ∪ u` are nonempty and contain neither `{1, 2, 3}` nor `{0, 4}`. -/
theorem link_aux_one : ∀ u : Finset (Fin 5),
    (∃ s : Finset (Fin 4), (s.Nonempty ∧ ¬ {0, 2} ⊆ s ∧ ¬ {1, 3} ⊆ s) ∧
      s.image ![0, 2, 4, 3] = u) ↔
      (u.Nonempty ∧ ¬ {1, 2, 3} ⊆ u ∧ ¬ {0, 4} ⊆ u) ∧ Disjoint {1} u ∧
        (({1} ∪ u).Nonempty ∧ ¬ {1, 2, 3} ⊆ {1} ∪ u ∧ ¬ {0, 4} ⊆ {1} ∪ u) := by
  decide

/-- Decided by enumeration: a set `u` of vertices is the image under `![0, 1, 4, 3]` of a nonempty
subset of `Fin 4` containing neither `{0, 2}` nor `{1, 3}` if and only if `{2}` is disjoint from `u`
and both `u` and `{2} ∪ u` are nonempty and contain neither `{1, 2, 3}` nor `{0, 4}`. -/
theorem link_aux_two : ∀ u : Finset (Fin 5),
    (∃ s : Finset (Fin 4), (s.Nonempty ∧ ¬ {0, 2} ⊆ s ∧ ¬ {1, 3} ⊆ s) ∧
      s.image ![0, 1, 4, 3] = u) ↔
      (u.Nonempty ∧ ¬ {1, 2, 3} ⊆ u ∧ ¬ {0, 4} ⊆ u) ∧ Disjoint {2} u ∧
        (({2} ∪ u).Nonempty ∧ ¬ {1, 2, 3} ⊆ {2} ∪ u ∧ ¬ {0, 4} ⊆ {2} ∪ u) := by
  decide

/-- Decided by enumeration: a set `u` of vertices is the image under `![0, 1, 4, 2]` of a nonempty
subset of `Fin 4` containing neither `{0, 2}` nor `{1, 3}` if and only if `{3}` is disjoint from `u`
and both `u` and `{3} ∪ u` are nonempty and contain neither `{1, 2, 3}` nor `{0, 4}`. -/
theorem link_aux_three : ∀ u : Finset (Fin 5),
    (∃ s : Finset (Fin 4), (s.Nonempty ∧ ¬ {0, 2} ⊆ s ∧ ¬ {1, 3} ⊆ s) ∧
      s.image ![0, 1, 4, 2] = u) ↔
      (u.Nonempty ∧ ¬ {1, 2, 3} ⊆ u ∧ ¬ {0, 4} ⊆ u) ∧ Disjoint {3} u ∧
        (({3} ∪ u).Nonempty ∧ ¬ {1, 2, 3} ⊆ {3} ∪ u ∧ ¬ {0, 4} ⊆ {3} ∪ u) := by
  decide

/-- Decided by enumeration: a set `u` of vertices is the image under `![1, 2, 3]` of a proper
nonempty subset of `Fin 3` if and only if `{4}` is disjoint from `u` and both `u` and `{4} ∪ u` are
nonempty and contain neither `{1, 2, 3}` nor `{0, 4}`. -/
theorem link_aux_four : ∀ u : Finset (Fin 5),
    (∃ s : Finset (Fin 3), (s.Nonempty ∧ s ≠ Finset.univ) ∧ s.image ![1, 2, 3] = u) ↔
      (u.Nonempty ∧ ¬ {1, 2, 3} ⊆ u ∧ ¬ {0, 4} ⊆ u) ∧ Disjoint {4} u ∧
        (({4} ∪ u).Nonempty ∧ ¬ {1, 2, 3} ⊆ {4} ∪ u ∧ ¬ {0, 4} ⊆ {4} ∪ u) := by
  decide

/-- The standard realisation of the subdivided complex is a closed combinatorial surface: the
links of the vertices `0` and `4` are triangles, those of `1`, `2` and `3` are squares. -/
theorem isCombinatorialManifold_onFinsupp_stellar :
    (onFinsupp (𝕜 := ℝ) stellar).IsCombinatorialManifold 2 := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨i, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  fin_cases i
  · exact isCombinatorialSphere_link_of_triangle stellar 0 (f := ![1, 2, 3]) (by decide)
      link_aux_zero
  · exact isCombinatorialSphere_link_of_square stellar 1 (f := ![0, 2, 4, 3]) (by decide)
      link_aux_one
  · exact isCombinatorialSphere_link_of_square stellar 2 (f := ![0, 1, 4, 3]) (by decide)
      link_aux_two
  · exact isCombinatorialSphere_link_of_square stellar 3 (f := ![0, 1, 4, 2]) (by decide)
      link_aux_three
  · exact isCombinatorialSphere_link_of_triangle stellar 4 (f := ![1, 2, 3]) (by decide)
      link_aux_four

/-! ### Sequences -/

/-- The linear embedding of `Fin n →₀ ℝ` in `ℕ → ℝ` that sends the basis vector of `i` to the
coordinate sequence `eᵢ`. -/
noncomputable def toSeq (n : ℕ) : (Fin n →₀ ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  Finsupp.linearCombination ℝ fun i : Fin n => (Pi.single (i : ℕ) 1 : ℕ → ℝ)

/-- The embedding `toSeq n` sends the basis vector of `i` to the coordinate sequence `eᵢ`. -/
theorem toSeq_single (n : ℕ) (i : Fin n) :
    toSeq n (Finsupp.single i 1) = Pi.single (i : ℕ) 1 := by
  simp [toSeq]

/-- The coordinate of `toSeq n y` at an index `i < n` is `y i`. -/
theorem toSeq_apply (n : ℕ) (y : Fin n →₀ ℝ) (i : Fin n) : toSeq n y (i : ℕ) = y i := by
  simp [toSeq, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Finset.sum_apply,
    Pi.single_apply, Fin.val_inj]

/-- The embedding `toSeq n` is injective. -/
theorem toSeq_injective (n : ℕ) : Function.Injective (toSeq n) :=
  (Pi.linearIndependent_single_one ℕ ℝ).comp _ Fin.val_injective

/-- The first `n` coordinates of a sequence. -/
noncomputable def ofSeq (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (Fin n →₀ ℝ) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun i : Fin n => LinearMap.proj (i : ℕ)

/-- The coordinate of `ofSeq n x` at `i` is `x i`. -/
theorem ofSeq_apply (n : ℕ) (x : ℕ → ℝ) (i : Fin n) : ofSeq n x i = x i := by
  simp [ofSeq]

/-- The map `ofSeq n` is a left inverse of `toSeq n`. -/
theorem ofSeq_toSeq (n : ℕ) (y : Fin n →₀ ℝ) : ofSeq n (toSeq n y) = y := by
  ext i
  rw [ofSeq_apply, toSeq_apply]

/-- The subdivision map on sequences: the first five coordinates are folded and read as a
sequence again. It fixes `e₀, …, e₃` and sends `e₄` to `(e₁ + e₂ + e₃) / 3`. -/
noncomputable def foldSeq : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  (toSeq 4 ∘ₗ fold ∘ₗ (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 5)).symm.toLinearMap) ∘ₗ
    LinearMap.pi fun i : Fin 5 => LinearMap.proj (i : ℕ)

/-- The map `foldSeq` applies `fold` to the first five coordinates of a sequence and reads the
result as a sequence. -/
theorem foldSeq_eq (x : ℕ → ℝ) : foldSeq x = toSeq 4 (fold (ofSeq 5 x)) :=
  rfl

/-- On the image of `toSeq 5`, the map `foldSeq` is `fold` followed by `toSeq 4`. -/
theorem foldSeq_toSeq (x : Fin 5 →₀ ℝ) : foldSeq (toSeq 5 x) = toSeq 4 (fold x) := by
  rw [foldSeq_eq, ofSeq_toSeq]

/-- The subdivision map `foldSeq` is continuous. -/
theorem continuous_foldSeq : Continuous foldSeq :=
  (LinearMap.continuous_of_finiteDimensional
    (toSeq 4 ∘ₗ fold ∘ₗ (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 5)).symm.toLinearMap)).comp
    (continuous_pi fun i : Fin 5 => continuous_apply (i : ℕ))

/-- The first four coordinates of a sequence, as a point of `ℝ⁴`. -/
noncomputable def seqToR4 : (ℕ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun i : Fin 4 => LinearMap.proj (i : ℕ)

/-- The coordinate of `seqToR4 x` at `i` is `x i`. -/
theorem seqToR4_apply (x : ℕ → ℝ) (i : Fin 4) : seqToR4 x i = x i :=
  rfl

/-- The map `seqToR4` is continuous. -/
theorem continuous_seqToR4 : Continuous seqToR4 :=
  (LinearMap.continuous_of_finiteDimensional
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap).comp
    (continuous_pi fun i : Fin 4 => continuous_apply (i : ℕ))

/-- The identification of `Fin 4 →₀ ℝ` with `ℝ⁴`. -/
noncomputable def finsuppToR4 : (Fin 4 →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 4)).trans
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm).toLinearMap

/-- The coordinate of `finsuppToR4 y` at `i` is `y i`. -/
theorem finsuppToR4_apply (y : Fin 4 →₀ ℝ) (i : Fin 4) : finsuppToR4 y i = y i :=
  rfl

/-- The map `finsuppToR4` is injective. -/
theorem finsuppToR4_injective : Function.Injective finsuppToR4 :=
  ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 4)).trans
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm).injective

/-- The map `toSeq 4` followed by `seqToR4` is `finsuppToR4`. -/
theorem seqToR4_toSeq (y : Fin 4 →₀ ℝ) : seqToR4 (toSeq 4 y) = finsuppToR4 y := by
  ext i
  rw [seqToR4_apply, finsuppToR4_apply, toSeq_apply]

/-! ### The complexes -/

section Complexes

open scoped Classical

/-- The boundary of the tetrahedron with vertices `e₀, e₁, e₂, e₃` in `ℕ → ℝ`. -/
noncomputable def coarse : SimplicialComplex ℝ (ℕ → ℝ) :=
  (stdSimplexBoundary 3).imageOfInjOn (toSeq 4) (toSeq_injective 4).injOn

/-- The boundary of the tetrahedron with the triangle `{e₁, e₂, e₃}` subdivided at the new
vertex `e₄`, in `ℕ → ℝ`: the complex `stellar` on the coordinate sequences. -/
noncomputable def fine : SimplicialComplex ℝ (ℕ → ℝ) :=
  (onFinsupp (𝕜 := ℝ) stellar).imageOfInjOn (toSeq 5) (toSeq_injective 5).injOn

/-- The boundary of the tetrahedron spanned by the unit vectors of `ℝ⁴`. -/
noncomputable def tetraR4 : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (stdSimplexBoundary 3).imageOfInjOn finsuppToR4 finsuppToR4_injective.injOn

/-- The complex `coarse` is a combinatorial manifold of dimension `2`. -/
theorem isCombinatorialManifold_coarse : coarse.IsCombinatorialManifold 2 :=
  (stdSimplexBoundary.isCombinatorialManifold 1).imageOfInjOn (toSeq 4) (toSeq_injective 4)

/-- The complex `fine` is a combinatorial manifold of dimension `2`. -/
theorem isCombinatorialManifold_fine : fine.IsCombinatorialManifold 2 :=
  isCombinatorialManifold_onFinsupp_stellar.imageOfInjOn (toSeq 5) (toSeq_injective 5)

/-- The complex `tetraR4` is a combinatorial manifold of dimension `2`. -/
theorem isCombinatorialManifold_tetraR4 : tetraR4.IsCombinatorialManifold 2 :=
  (stdSimplexBoundary.isCombinatorialManifold 1).imageOfInjOn finsuppToR4 finsuppToR4_injective

/-- The piecewise linear structure of the 2-sphere `∂Δ³ ⊂ ℝ⁴` given by its own triangulation. -/
noncomputable def spherePL : PLManifold 2 tetraR4.space where
  N := 4
  complex := tetraR4
  isCombinatorialManifoldWithBoundary := ⟨isCombinatorialManifold_tetraR4.1, fun v hv =>
    Or.inl (isCombinatorialManifold_tetraR4.2 v hv)⟩
  homeo := Homeomorph.refl _

/-- The subset `{0, 1, 2}` of `Fin 4` is nonempty, proper and has three elements. -/
theorem face_aux : ({0, 1, 2} : Finset (Fin 4)).Nonempty ∧
    ({0, 1, 2} : Finset (Fin 4)) ≠ Finset.univ ∧ ({0, 1, 2} : Finset (Fin 4)).card = 3 := by
  decide

/-- The sphere `∂Δ³ ⊂ ℝ⁴` has a triangle. -/
theorem exists_mem_faces_tetraR4_card_eq_three : ∃ t ∈ tetraR4.faces, t.card = 3 := by
  refine ⟨(({0, 1, 2} : Finset (Fin 4)).image fun i => Finsupp.single i (1 : ℝ)).image
    finsuppToR4, ⟨_, ⟨{0, 1, 2}, ⟨face_aux.1, face_aux.2.1⟩, rfl⟩, rfl⟩, ?_⟩
  rw [Finset.card_image_of_injective _ finsuppToR4_injective,
    Finset.card_image_of_injective _ single_one_injective]
  exact face_aux.2.2

/-- A map `Φ` with `Φ ∘ J = R ∘ ρ`, where `ρ` is a bijection from `A` onto `B` and `R` is
injective, is a bijection from the image of `A` under `J` onto the image of `B` under `R`. -/
theorem bijOn_image_image {α β γ δ : Type*} {A : Set α} {B : Set β} {ρ : α → β}
    (hρ : BijOn ρ A B) {J : α → γ} {R : β → δ}
    (hR : Function.Injective R) {Φ : γ → δ} (hΦ : ∀ x, Φ (J x) = R (ρ x)) :
    BijOn Φ (J '' A) (R '' B) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨ρ x, hρ.mapsTo hx, (hΦ x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hxx'
    rw [hΦ, hΦ] at hxx'
    rw [hρ.injOn hx hx' (hR hxx')]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hρ.surjOn hy
    exact ⟨J x, ⟨x, hx, rfl⟩, hΦ x⟩

/-- The polyhedron of `coarse` is the image under `toSeq 4` of the polyhedron of the boundary of the
standard simplex. -/
theorem space_coarse : coarse.space = toSeq 4 '' (stdSimplexBoundary 3).space :=
  space_imageOfInjOn _ _ _

/-- The polyhedron of `fine` is the image under `toSeq 5` of the polyhedron of `stellar` in standard
coordinates. -/
theorem space_fine : fine.space = toSeq 5 '' (onFinsupp (𝕜 := ℝ) stellar).space :=
  space_imageOfInjOn _ _ _

/-- Reading the first four coordinates is a bijection from the boundary of the tetrahedron in
`ℕ → ℝ` onto that in `ℝ⁴`. -/
theorem bijOn_seqToR4 : BijOn seqToR4 coarse.space tetraR4.space :=
  bijOn_imageOfInjOn _ (toSeq 4) (toSeq_injective 4) finsuppToR4 finsuppToR4_injective seqToR4
    seqToR4_toSeq

/-- The subdivision map is a bijection from the polyhedron of the subdivided complex onto that
of the boundary of the tetrahedron. -/
theorem bijOn_foldSeq : BijOn foldSeq fine.space coarse.space := by
  rw [space_fine, space_coarse]
  exact bijOn_image_image bijOn_fold (toSeq_injective 4) foldSeq_toSeq

/-- The map `foldSeq` followed by `seqToR4` takes the polyhedron of `fine` bijectively onto the
polyhedron of `tetraR4`. -/
theorem bijOn_seqToR4_comp_foldSeq :
    BijOn (seqToR4 ∘ₗ foldSeq) fine.space tetraR4.space :=
  bijOn_seqToR4.comp bijOn_foldSeq

/-- The homeomorphism from the boundary of the tetrahedron in `ℕ → ℝ` to the sphere in `ℝ⁴`:
the first four coordinates. -/
noncomputable def coarseHomeo : coarse.space ≃ₜ tetraR4.space :=
  homeomorphOfLinearBijOn isCombinatorialManifold_coarse.1 seqToR4 continuous_seqToR4
    bijOn_seqToR4

/-- The homeomorphism from the subdivided boundary of the tetrahedron to the sphere in `ℝ⁴`: the
subdivision map followed by the first four coordinates. -/
noncomputable def fineHomeo : fine.space ≃ₜ tetraR4.space :=
  homeomorphOfLinearBijOn isCombinatorialManifold_fine.1 (seqToR4 ∘ₗ foldSeq)
    (continuous_seqToR4.comp continuous_foldSeq) bijOn_seqToR4_comp_foldSeq

/-- The homeomorphism `coarseHomeo` takes a point to its first four coordinates. -/
theorem coarseHomeo_apply (x : coarse.space) :
    (coarseHomeo x : EuclideanSpace ℝ (Fin 4)) = seqToR4 x :=
  rfl

/-- The homeomorphism `fineHomeo` takes a point `x` to the first four coordinates of `foldSeq x`. -/
theorem fineHomeo_apply (x : fine.space) :
    (fineHomeo x : EuclideanSpace ℝ (Fin 4)) = seqToR4 (foldSeq x) :=
  rfl

/-- The homeomorphism `coarseHomeo` is piecewise linear on `coarse`. -/
theorem isPLMap_coarseHomeo :
    coarse.IsPLMap fun x => (coarseHomeo x : EuclideanSpace ℝ (Fin 4)) :=
  isPLMap_homeomorphOfLinearBijOn _ _ _ _

/-- The inverse of `coarseHomeo` is piecewise linear on `tetraR4`. -/
theorem isPLMap_coarseHomeo_symm : tetraR4.IsPLMap fun y => (coarseHomeo.symm y : ℕ → ℝ) :=
  isPLMap_homeomorphOfLinearBijOn_symm _ isCombinatorialManifold_tetraR4.1 _ _ _

/-- The homeomorphism `fineHomeo` is piecewise linear on `fine`. -/
theorem isPLMap_fineHomeo : fine.IsPLMap fun x => (fineHomeo x : EuclideanSpace ℝ (Fin 4)) :=
  isPLMap_homeomorphOfLinearBijOn _ _ _ _

/-- The inverse of `fineHomeo` is piecewise linear on `tetraR4`. -/
theorem isPLMap_fineHomeo_symm : tetraR4.IsPLMap fun y => (fineHomeo.symm y : ℕ → ℝ) :=
  isPLMap_homeomorphOfLinearBijOn_symm _ isCombinatorialManifold_tetraR4.1 _ _ _

/-- The transition from the subdivided triangulation to the coarse one is the subdivision
map. -/
theorem coarseHomeo_symm_fineHomeo (x : fine.space) :
    (coarseHomeo.symm (fineHomeo x) : ℕ → ℝ) = foldSeq x :=
  congrArg Subtype.val ((coarseHomeo.symm_apply_eq
    (x := ⟨foldSeq x, bijOn_foldSeq.mapsTo x.2⟩)).2 (Subtype.ext rfl))

/-! ### The coordinate sequences -/

/-- The coordinate sequence `eᵢ` of `ℕ → ℝ`. -/
noncomputable def vertex (i : ℕ) : ℕ → ℝ :=
  Pi.single i 1

/-- The coordinate sequences `eᵢ` are pairwise distinct. -/
theorem vertex_injective : Function.Injective vertex := fun i j h => by
  by_contra hij
  have h1 := congrFun h i
  simp [vertex, hij] at h1

/-! ### Faces on the coordinate sequences -/

/-- The coordinate sequences `eᵢ` with `i < n` are pairwise distinct. -/
theorem vertex_fin_injective (n : ℕ) : Function.Injective fun i : Fin n => vertex i :=
  vertex_injective.comp Fin.val_injective

/-- The faces of the image in `ℕ → ℝ` of the standard realisation of a complex on `Fin n` are the
sets of coordinate sequences indexed by its faces. -/
theorem mem_faces_imageOfInjOn_toSeq {n : ℕ} (P : PreAbstractSimplicialComplex (Fin n))
    {t : Finset (ℕ → ℝ)} :
    t ∈ ((onFinsupp (𝕜 := ℝ) P).imageOfInjOn (toSeq n) (toSeq_injective n).injOn).faces ↔
      ∃ u ∈ P.faces, u.image (fun i : Fin n => vertex i) = t := by
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    beta_reduce
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => (toSeq_single n i).symm
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.image fun i => Finsupp.single i (1 : ℝ), ⟨u, hu, rfl⟩, ?_⟩
    beta_reduce
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => toSeq_single n i

/-- The faces of the boundary of the tetrahedron in `ℕ → ℝ`: the sets of at most three of the
coordinate sequences `e₀, e₁, e₂, e₃`. -/
theorem mem_faces_coarse {t : Finset (ℕ → ℝ)} :
    t ∈ coarse.faces ↔ ∃ u ∈ (properFaces 3).faces, u.image (fun i : Fin 4 => vertex i) = t :=
  mem_faces_imageOfInjOn_toSeq (properFaces 3)

/-- The faces of the subdivided complex in `ℕ → ℝ`: the sets of coordinate sequences indexed by
the faces of `stellar`. -/
theorem mem_faces_fine {t : Finset (ℕ → ℝ)} :
    t ∈ fine.faces ↔ ∃ u ∈ stellar.faces, u.image (fun i : Fin 5 => vertex i) = t :=
  mem_faces_imageOfInjOn_toSeq stellar

/-- The abstract complex of `fine` is `stellar` on the coordinate sequences `eᵢ`. -/
theorem toPreAbstractSimplicialComplex_fine :
    fine.toPreAbstractSimplicialComplex = stellar.map fun i : Fin 5 => vertex i := by
  ext t
  exact mem_faces_fine

/-- The abstract complex of `coarse` is `tetra` on the coordinate sequences `eᵢ`. -/
theorem toPreAbstractSimplicialComplex_coarse :
    coarse.toPreAbstractSimplicialComplex = tetra.map fun i : Fin 5 => vertex i := by
  ext t
  refine mem_faces_coarse.trans ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.image Fin.castSucc, ⟨w, hw, rfl⟩, by beta_reduce; rw [Finset.image_image]; rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, by beta_reduce; rw [Finset.image_image]; rfl⟩

/-- The subdivided complex is obtained from the boundary of the tetrahedron by a bistellar move:
the triangle `{e₁, e₂, e₃}` is replaced by the cone from `e₄` on its boundary. -/
theorem isBistellarMove_coarse_fine :
    coarse.toPreAbstractSimplicialComplex.IsBistellarMove fine.toPreAbstractSimplicialComplex := by
  rw [toPreAbstractSimplicialComplex_coarse, toPreAbstractSimplicialComplex_fine]
  refine ⟨_, _, isBistellarPair_tetra.map_of_injective (vertex_fin_injective 5), ?_⟩
  rw [stellar_eq_bistellarFlip,
    PreAbstractSimplicialComplex.bistellarFlip_map_of_injective _ (vertex_fin_injective 5)]

/-- The abstract complexes of `coarse` and `fine` are bistellar equivalent. -/
theorem bistellarEquivalent_coarse_fine :
    coarse.toPreAbstractSimplicialComplex.BistellarEquivalent
      fine.toPreAbstractSimplicialComplex :=
  ⟨isCombinatorialManifold_coarse.1,
    Relation.ReflTransGen.single (Or.inl isBistellarMove_coarse_fine)⟩

/-! ### The subdivided complex refines the boundary of the tetrahedron -/

/-- The map `fold` sends the basis vector of `i` to the `i`-th of the five vectors `e₀`, `e₁`, `e₂`,
`e₃`, `(e₁ + e₂ + e₃) / 3` of `Fin 4 →₀ ℝ`. -/
theorem fold_single (i : Fin 5) :
    fold (Finsupp.single i 1) =
      ![Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1, Finsupp.single 3 1,
        Finsupp.single 1 (1 / 3) + Finsupp.single 2 (1 / 3) + Finsupp.single 3 (1 / 3)] i := by
  simp [fold]

/-- Decided by enumeration: for every nonempty set `u` of vertices that contains neither `{1, 2, 3}`
nor `{0, 4}` there is a proper nonempty subset of `Fin 4` that contains `![{0}, {1}, {2}, {3}, {1,
2, 3}] i` for every `i` in `u`. -/
theorem fold_aux : ∀ u : Finset (Fin 5), (u.Nonempty ∧ ¬ {1, 2, 3} ⊆ u ∧ ¬ {0, 4} ⊆ u) →
    ∃ w : Finset (Fin 4), (w.Nonempty ∧ w ≠ Finset.univ) ∧
      ∀ i ∈ u, (![{0}, {1}, {2}, {3}, {1, 2, 3}] : Fin 5 → Finset (Fin 4)) i ⊆ w := by
  decide

/-- The subdivision map takes each vertex of the subdivided complex into the face of the standard
tetrahedron spanned by its support: a vertex for `0, 1, 2, 3`, the triangle `{1, 2, 3}` for the
new vertex `4`. -/
theorem fold_single_mem_convexHull (i : Fin 5) :
    fold (Finsupp.single i 1) ∈ convexHull ℝ
      ((((![{0}, {1}, {2}, {3}, {1, 2, 3}] : Fin 5 → Finset (Fin 4)) i).image
        fun j => Finsupp.single j (1 : ℝ) : Finset (Fin 4 →₀ ℝ)) : Set (Fin 4 →₀ ℝ)) := by
  rw [mem_convexHull_image_single, fold_single]
  fin_cases i
  · refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · fin_cases j <;> simp
    · simp
    · fin_cases j <;> simp at hj ⊢
  · refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · fin_cases j <;> simp
    · simp
    · fin_cases j <;> simp at hj ⊢
  · refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · fin_cases j <;> simp
    · simp
    · fin_cases j <;> simp at hj ⊢
  · refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · fin_cases j <;> simp
    · simp
    · fin_cases j <;> simp at hj ⊢
  · refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · fin_cases j <;> simp
    · simp
      norm_num
    · fin_cases j <;> simp at hj ⊢

/-- The subdivision map takes each face of the subdivided complex into a face of the boundary of
the standard tetrahedron. -/
theorem exists_fold_mem_convexHull {u : Finset (Fin 5)} (hu : u ∈ stellar.faces) :
    ∃ w ∈ (properFaces 3).faces, ∀ z ∈ convexHull ℝ
        ((u.image fun i => Finsupp.single i (1 : ℝ) : Finset (Fin 5 →₀ ℝ)) : Set (Fin 5 →₀ ℝ)),
      fold z ∈ convexHull ℝ
        ((w.image fun j => Finsupp.single j (1 : ℝ) : Finset (Fin 4 →₀ ℝ)) : Set (Fin 4 →₀ ℝ)) := by
  obtain ⟨w, hw, hsub⟩ := fold_aux u hu
  refine ⟨w, hw, fun z hz => ?_⟩
  have himg : fold '' convexHull ℝ
      ((u.image fun i => Finsupp.single i (1 : ℝ) : Finset (Fin 5 →₀ ℝ)) : Set (Fin 5 →₀ ℝ)) ⊆
      convexHull ℝ
        ((w.image fun j => Finsupp.single j (1 : ℝ) : Finset (Fin 4 →₀ ℝ)) : Set (Fin 4 →₀ ℝ)) := by
    rw [fold.image_convexHull]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨_, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image (hsub i hi)))
      (fold_single_mem_convexHull i)
  exact himg ⟨z, hz, rfl⟩

/-- The subdivided complex refines the boundary of the tetrahedron: the subdivision map takes each
of its faces into a face of the boundary of the tetrahedron. -/
theorem exists_foldSeq_mem_convexHull {s : Finset (ℕ → ℝ)} (hs : s ∈ fine.faces) :
    ∃ t ∈ coarse.faces, ∀ x ∈ convexHull ℝ (s : Set (ℕ → ℝ)),
      foldSeq x ∈ convexHull ℝ (t : Set (ℕ → ℝ)) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hs
  obtain ⟨w, hw, h⟩ := exists_fold_mem_convexHull hu
  refine ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, fun x hx => ?_⟩
  beta_reduce at hx ⊢
  rw [Finset.coe_image, ← (toSeq 5).image_convexHull] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [foldSeq_toSeq, Finset.coe_image, ← (toSeq 4).image_convexHull]
  exact ⟨fold z, h z hz, rfl⟩

/-! ### The boundary of the tetrahedron does not refine the subdivided complex -/

/-- The coordinate sequence `eᵢ` with `i < n` is the image under `toSeq n` of the basis vector of
`i`. -/
theorem vertex_eq_toSeq (n : ℕ) (i : Fin n) : vertex i = toSeq n (Finsupp.single i 1) :=
  (toSeq_single n i).symm

/-- The subdivision map fixes the old vertices `e₀, e₁, e₂, e₃`. -/
theorem foldSeq_vertex (j : Fin 4) : foldSeq (vertex j) = vertex j := by
  have h : vertex j = toSeq 5 (Finsupp.single j.castSucc 1) := vertex_eq_toSeq 5 j.castSucc
  rw [h, foldSeq_toSeq, fold_single, ← h, vertex_eq_toSeq 4 j]
  fin_cases j <;> rfl

/-- Every singleton `{i}` of `Fin 5` is nonempty and contains neither `{1, 2, 3}` nor `{0, 4}`. -/
theorem singleton_aux : ∀ i : Fin 5, ({i} : Finset (Fin 5)).Nonempty ∧
    ¬ {1, 2, 3} ⊆ ({i} : Finset (Fin 5)) ∧ ¬ {0, 4} ⊆ ({i} : Finset (Fin 5)) := by
  decide

/-- The coordinate sequence `eᵢ` with `i < 5` is a vertex of `fine`. -/
theorem vertex_mem_vertices_fine (i : Fin 5) : vertex i ∈ fine.vertices :=
  mem_vertices.2 (mem_faces_fine.2 ⟨{i}, singleton_aux i, Finset.image_singleton _ _⟩)

/-- The triangle `{e₁, e₂, e₃}`: the face of the boundary of the tetrahedron that is
subdivided. -/
noncomputable def triangle : Finset (ℕ → ℝ) :=
  ({1, 2, 3} : Finset (Fin 4)).image fun i : Fin 4 => vertex i

/-- The subset `{1, 2, 3}` of `Fin 4` is nonempty and proper. -/
theorem triangle_aux' : ({1, 2, 3} : Finset (Fin 4)).Nonempty ∧
    ({1, 2, 3} : Finset (Fin 4)) ≠ Finset.univ := by
  decide

/-- The set `triangle` is a face of `coarse`. -/
theorem triangle_mem_faces_coarse : triangle ∈ coarse.faces :=
  mem_faces_coarse.2 ⟨{1, 2, 3}, triangle_aux', rfl⟩

/-- Each of the vertices `1, 2, 3` of `Fin 5` is the image under `Fin.castSucc` of one of the
vertices `1, 2, 3` of `Fin 4`. -/
theorem triangle_aux : ∀ i : Fin 5, i ∈ ({1, 2, 3} : Finset (Fin 5)) →
    ∃ j : Fin 4, j ∈ ({1, 2, 3} : Finset (Fin 4)) ∧ j.castSucc = i := by
  decide

/-- The boundary of the tetrahedron does not refine the subdivided complex: the subdivision map
takes no face of the subdivided complex onto a set containing the triangle `{e₁, e₂, e₃}`. -/
theorem not_convexHull_triangle_subset_image_foldSeq {t : Finset (ℕ → ℝ)} (ht : t ∈ fine.faces) :
    ¬ convexHull ℝ (triangle : Set (ℕ → ℝ)) ⊆ foldSeq '' convexHull ℝ (t : Set (ℕ → ℝ)) := by
  intro hsub
  obtain ⟨u, hu, rfl⟩ := mem_faces_fine.1 ht
  refine hu.2.1 fun i hi => ?_
  obtain ⟨j, hj, rfl⟩ := triangle_aux i hi
  have hmem : vertex j ∈ convexHull ℝ (triangle : Set (ℕ → ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))
  obtain ⟨x, hx, hxj⟩ := hsub hmem
  have hxv : x = vertex j.castSucc :=
    bijOn_foldSeq.injOn (fine.convexHull_subset_space ht hx)
      (fine.vertices_subset_space (vertex_mem_vertices_fine j.castSucc))
      (hxj.trans (foldSeq_vertex j).symm)
  rw [hxv, vertex_mem_convexHull_iff (vertex_mem_vertices_fine j.castSucc) ht] at hx
  obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 hx
  exact vertex_fin_injective 5 hkj ▸ hk

/-! ### An edge, its midpoint, and the centre of the subdivided triangle -/

/-- The edge `{e₀, e₁}` of the boundary of the tetrahedron. -/
noncomputable def edge : Finset (ℕ → ℝ) :=
  ({0, 1} : Finset (Fin 4)).image fun i : Fin 4 => vertex i

/-- The subset `{0, 1}` of `Fin 4` is nonempty and proper. -/
theorem edge_aux : ({0, 1} : Finset (Fin 4)).Nonempty ∧
    ({0, 1} : Finset (Fin 4)) ≠ Finset.univ := by
  decide

/-- The set `edge` is a face of `coarse`. -/
theorem edge_mem_faces_coarse : edge ∈ coarse.faces :=
  mem_faces_coarse.2 ⟨{0, 1}, edge_aux, rfl⟩

/-- The coordinate sequence `e₀` is an element of `edge`. -/
theorem vertex_zero_mem_edge : vertex 0 ∈ edge :=
  Finset.mem_image.2 ⟨0, by decide, rfl⟩

/-- The coordinate sequence `e₁` is an element of `edge`. -/
theorem vertex_one_mem_edge : vertex 1 ∈ edge :=
  Finset.mem_image.2 ⟨1, by decide, rfl⟩

/-- The coordinate of `eᵢ` at `j` is `1` if `j = i` and `0` otherwise. -/
theorem vertex_apply (i j : ℕ) : vertex i j = if j = i then 1 else 0 := by
  simp [vertex, Pi.single_apply]

/-- The midpoint of the edge `{e₀, e₁}`. -/
noncomputable def edgeMidpoint : ℕ → ℝ :=
  (1 / 2 : ℝ) • vertex 0 + (1 / 2 : ℝ) • vertex 1

/-- The point `edgeMidpoint` lies in the convex hull of `edge`. -/
theorem edgeMidpoint_mem_convexHull : edgeMidpoint ∈ convexHull ℝ (edge : Set (ℕ → ℝ)) :=
  (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Finset.mem_coe.2 vertex_zero_mem_edge))
    (subset_convexHull ℝ _ (Finset.mem_coe.2 vertex_one_mem_edge)) (by norm_num) (by norm_num)
    (by norm_num)

/-- The point `edgeMidpoint` lies in the polyhedron of `coarse`. -/
theorem edgeMidpoint_mem_space_coarse : edgeMidpoint ∈ coarse.space :=
  coarse.convexHull_subset_space edge_mem_faces_coarse edgeMidpoint_mem_convexHull

/-- The midpoint of an edge is not a vertex. -/
theorem edgeMidpoint_ne_vertex (i : ℕ) : edgeMidpoint ≠ vertex i := by
  intro h
  have h0 := congrFun h 0
  have h1 : edgeMidpoint 0 = 1 / 2 := by simp [edgeMidpoint, vertex_apply]
  rw [h1, vertex_apply] at h0
  split_ifs at h0 <;> norm_num at h0

/-- Every point of a face of the boundary of the tetrahedron is a coordinate sequence. -/
theorem exists_eq_vertex_of_mem {t : Finset (ℕ → ℝ)} (ht : t ∈ coarse.faces) {p : ℕ → ℝ}
    (hp : p ∈ t) : ∃ i, p = vertex i := by
  obtain ⟨u, -, rfl⟩ := mem_faces_coarse.1 ht
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
  exact ⟨i, rfl⟩

/-- The new vertex `e₄` of the subdivided complex is sent to the centre of the triangle
`{e₁, e₂, e₃}`, which is not a vertex. -/
theorem foldSeq_vertex_four_ne_vertex (i : ℕ) : foldSeq (vertex 4) ≠ vertex i := by
  intro h
  have h4 : vertex 4 = toSeq 5 (Finsupp.single 4 1) := vertex_eq_toSeq 5 4
  rw [h4, foldSeq_toSeq, fold_single] at h
  have h1 := congrFun h ((1 : Fin 4) : ℕ)
  rw [toSeq_apply, vertex_apply] at h1
  simp at h1
  split_ifs at h1 <;> norm_num at h1

end Complexes

end Geometry.SimplicialComplex.StellarTetra
