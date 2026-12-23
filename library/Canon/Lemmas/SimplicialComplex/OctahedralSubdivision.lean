/-
The boundary of the octahedron as a subdivision of the boundary of the tetrahedron in `ℕ → ℝ`:
two opposite edges are subdivided at their midpoints, by four bistellar moves, two of them flips
of an edge.
-/
import Canon.Lemmas.SimplicialComplex.StellarTetrahedron

/-!
# The octahedron as a subdivision of the boundary of the tetrahedron

Subdividing the opposite edges `{0, 1}` and `{2, 3}` of the boundary of the tetrahedron at new
vertices `4` and `5` gives the boundary of the octahedron, with eight triangles. It is reached
from the boundary of the tetrahedron by four bistellar moves: a 1–3 move on the triangle
`{0, 1, 2}`, a 2–2 move that replaces the edge `{0, 1}` by `{3, 4}`, a 1–3 move on the triangle
`{0, 2, 3}`, and a 2–2 move that replaces the edge `{2, 3}` by `{1, 5}`. The 2–2 moves cannot be
avoided: a 1–3 move leaves a vertex with three neighbours, and every vertex of the octahedron has
four.

* `PreAbstractSimplicialComplex.HasTrivalentVertex`: a vertex with exactly three neighbours;
  `hasTrivalentVertex_bistellarFlip`, `HasTrivalentVertex.of_reflTransGen`: complexes reached by
  1–3 moves and relabellings have one.
* `tetraSix`, `octaOne`, `octaTwo`, `octaThree`, `octa`: the five abstract complexes on `Fin 6`,
  each a bistellar flip of the one before.
* `foldOcta`, `bijOn_foldOcta`: the subdivision map in standard coordinates, which sends the new
  vertices to the midpoints of the two edges.
* `isCombinatorialManifold_onFinsupp_octa`: the octahedron is a closed combinatorial surface, all
  vertex links being squares.
* `octahedron`, `octahedronHomeo`: the complex in `ℕ → ℝ` and its homeomorphism to the sphere in
  `ℝ⁴`, piecewise linear in both directions, with transition `foldOctaSeq` to `coarse`.
* `exists_foldOctaSeq_mem_convexHull`, `not_convexHull_edge_subset_image_foldOctaSeq`: the
  octahedron refines the boundary of the tetrahedron, and not conversely.
* `exists_bistellarFlip_coarse_octahedron`, `bistellarEquivalent_coarse_octahedron`: the four
  moves between the complexes in `ℕ → ℝ`.
* `not_reflTransGen_coarse_octahedron`: 1–3 moves and relabellings of the vertices do not lead
  from the boundary of the tetrahedron to the octahedron.
* `tetra_eq_bistellarFlip`, `isBistellarPair_stellar`, `bistellarEquivalent_fine_coarse`: the
  subdivision of a triangle is undone by a 3–1 move.
-/

open Set

/-! ### Vertices with three neighbours -/

namespace PreAbstractSimplicialComplex

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The complex `K` has a vertex with exactly three neighbours. -/
def HasTrivalentVertex (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ v a b c : ι, {v} ∈ K.faces ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ w, w ≠ v ∧ {v, w} ∈ K.faces ↔ w = a ∨ w = b ∨ w = c

/-- A 1–3 move leaves a vertex with exactly three neighbours: the new vertex, joined to the
vertices of the subdivided triangle. -/
theorem hasTrivalentVertex_bistellarFlip {K : PreAbstractSimplicialComplex ι} {A B : Finset ι}
    (h : K.IsBistellarPair A B) (hA : A.card = 3) (hB : B.card = 1) :
    (K.bistellarFlip A B).HasTrivalentVertex := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hA
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hB
  obtain ⟨-, -, hdisj, hv, -⟩ := h
  have hva : v ∉ ({a, b, c} : Finset ι) := fun hmem =>
    Finset.disjoint_left.1 hdisj hmem (Finset.mem_singleton_self v)
  have hcard : ∀ t : Finset ι, t.card ≤ 2 → ¬ ({a, b, c} : Finset ι) ⊆ t := fun t ht hsub => by
    have h3 := Finset.card_le_card hsub
    omega
  refine ⟨v, a, b, c, Or.inr ⟨Finset.singleton_nonempty v, Finset.subset_union_right,
    hcard _ (by simp)⟩, hab, hac, hbc, fun w => ⟨?_, fun hw => ?_⟩⟩
  · rintro ⟨hwv, hw | hw⟩
    · exact absurd ((K.isRelLowerSet_faces hw.1).2 (by simp) (Finset.singleton_nonempty v)) hv
    · have hw' : w ∈ ({a, b, c} : Finset ι) ∪ {v} := hw.2.1 (by simp)
      simpa [hwv] using hw'
  · have hwA : w ∈ ({a, b, c} : Finset ι) := by
      rcases hw with rfl | rfl | rfl <;> simp
    refine ⟨fun h => hva (h ▸ hwA),
      Or.inr ⟨Finset.insert_nonempty _ _, fun x hx => ?_, hcard _ Finset.card_le_two⟩⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (Finset.mem_singleton.1 hx ▸ hwA)

/-- An injective relabelling of the vertices takes a vertex with three neighbours to one. -/
theorem HasTrivalentVertex.map {K : PreAbstractSimplicialComplex ι} (h : K.HasTrivalentVertex)
    {g : ι → κ} (hg : Function.Injective g) : (K.map g).HasTrivalentVertex := by
  obtain ⟨v, a, b, c, hv, hab, hac, hbc, h⟩ := h
  refine ⟨g v, g a, g b, g c, ⟨{v}, hv, Finset.image_singleton _ _⟩, hg.ne hab, hg.ne hac,
    hg.ne hbc, fun w => ⟨?_, fun hw => ?_⟩⟩
  · rintro ⟨hwv, s, hs, hsw⟩
    replace hsw : s.image g = {g v, w} := hsw
    have hw : w ∈ s.image g := hsw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
    obtain ⟨w', -, rfl⟩ := Finset.mem_image.1 hw
    have hs' : s = {v, w'} := Finset.image_injective hg (by
      rw [hsw, Finset.image_insert, Finset.image_singleton])
    exact ((h w').1 ⟨fun h' => hwv (h' ▸ rfl), hs' ▸ hs⟩).imp (congrArg g)
      (Or.imp (congrArg g) (congrArg g))
  · obtain ⟨w', rfl, hw'⟩ : ∃ w', w = g w' ∧ (w' = a ∨ w' = b ∨ w' = c) := by
      rcases hw with rfl | rfl | rfl
      exacts [⟨a, rfl, Or.inl rfl⟩, ⟨b, rfl, Or.inr (Or.inl rfl)⟩, ⟨c, rfl, Or.inr (Or.inr rfl)⟩]
    obtain ⟨hne, hf⟩ := (h w').2 hw'
    exact ⟨hg.ne hne, {v, w'}, hf, by
      beta_reduce
      rw [Finset.image_insert, Finset.image_singleton]⟩

/-- A complex reached from one with a vertex with three neighbours by 1–3 moves and relabellings
of the vertices has such a vertex. -/
theorem HasTrivalentVertex.of_reflTransGen {K L : PreAbstractSimplicialComplex ι}
    (hK : K.HasTrivalentVertex)
    (h : Relation.ReflTransGen (fun X Y : PreAbstractSimplicialComplex ι =>
      (∃ A B, X.IsBistellarPair A B ∧ A.card = 3 ∧ B.card = 1 ∧ Y = X.bistellarFlip A B) ∨
        ∃ e : Equiv.Perm ι, Y = X.map e) K L) : L.HasTrivalentVertex := by
  induction h with
  | refl => exact hK
  | tail _ hstep ih =>
    rcases hstep with ⟨A, B, hAB, hA, hB, rfl⟩ | ⟨e, rfl⟩
    · exact hasTrivalentVertex_bistellarFlip hAB hA hB
    · exact ih.map e.injective

end PreAbstractSimplicialComplex

namespace Geometry.SimplicialComplex.StellarTetra

/-! ### The abstract complexes -/

/-- The faces of the boundary of the tetrahedron with vertices `0, 1, 2, 3`, among the sets of
vertices in `Fin 6`. -/
abbrev IsFaceTetraSix (u : Finset (Fin 6)) : Prop :=
  u.Nonempty ∧ u ⊆ {0, 1, 2, 3} ∧ ¬ {0, 1, 2, 3} ⊆ u

/-- The faces of the boundary of the tetrahedron with the triangle `{0, 1, 2}` subdivided at the
new vertex `4`. -/
abbrev IsFaceOctaOne (u : Finset (Fin 6)) : Prop :=
  u.Nonempty ∧ u ⊆ {0, 1, 2, 3, 4} ∧ ¬ {0, 1, 2} ⊆ u ∧ ¬ {3, 4} ⊆ u

/-- The faces of the boundary of the tetrahedron with the edge `{0, 1}` subdivided at the new
vertex `4`. -/
abbrev IsFaceOctaTwo (u : Finset (Fin 6)) : Prop :=
  u.Nonempty ∧ u ⊆ {0, 1, 2, 3, 4} ∧ ¬ {0, 1} ⊆ u ∧ ¬ {2, 3, 4} ⊆ u

/-- The faces of the boundary of the tetrahedron with the edge `{0, 1}` subdivided at `4` and the
triangle `{0, 2, 3}` subdivided at `5`. -/
abbrev IsFaceOctaThree (u : Finset (Fin 6)) : Prop :=
  u.Nonempty ∧ ¬ {0, 1} ⊆ u ∧ ¬ {1, 5} ⊆ u ∧ ¬ {4, 5} ⊆ u ∧ ¬ {0, 2, 3} ⊆ u ∧ ¬ {2, 3, 4} ⊆ u

/-- The faces of the boundary of the octahedron with the pairs of opposite vertices `{0, 1}`,
`{2, 3}` and `{4, 5}`: the nonempty sets of vertices that contain none of these pairs. -/
abbrev IsFaceOcta (u : Finset (Fin 6)) : Prop :=
  u.Nonempty ∧ ¬ {0, 1} ⊆ u ∧ ¬ {2, 3} ⊆ u ∧ ¬ {4, 5} ⊆ u

/-- The boundary of the tetrahedron with vertices `0, 1, 2, 3`, as a complex on `Fin 6`: the
vertices `4` and `5` are not used. -/
def tetraSix : PreAbstractSimplicialComplex (Fin 6) where
  faces := {u | IsFaceTetraSix u}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hts.trans hs.2.1, fun h => hs.2.2 (h.trans hts)⟩⟩

/-- The boundary of the tetrahedron with the triangle `{0, 1, 2}` subdivided at the new vertex
`4`, as a complex on `Fin 6`. -/
def octaOne : PreAbstractSimplicialComplex (Fin 6) where
  faces := {u | IsFaceOctaOne u}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hts.trans hs.2.1, fun h => hs.2.2.1 (h.trans hts), fun h => hs.2.2.2 (h.trans hts)⟩⟩

/-- The boundary of the tetrahedron with the edge `{0, 1}` subdivided at the new vertex `4`, as a
complex on `Fin 6`. -/
def octaTwo : PreAbstractSimplicialComplex (Fin 6) where
  faces := {u | IsFaceOctaTwo u}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hts.trans hs.2.1, fun h => hs.2.2.1 (h.trans hts), fun h => hs.2.2.2 (h.trans hts)⟩⟩

/-- The boundary of the tetrahedron with the edge `{0, 1}` subdivided at `4` and the triangle
`{0, 2, 3}` subdivided at `5`. -/
def octaThree : PreAbstractSimplicialComplex (Fin 6) where
  faces := {u | IsFaceOctaThree u}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, fun h => hs.2.1 (h.trans hts), fun h => hs.2.2.1 (h.trans hts),
      fun h => hs.2.2.2.1 (h.trans hts), fun h => hs.2.2.2.2.1 (h.trans hts),
      fun h => hs.2.2.2.2.2 (h.trans hts)⟩⟩

/-- The boundary of the tetrahedron with the opposite edges `{0, 1}` and `{2, 3}` subdivided at
the new vertices `4` and `5`. It is the boundary of the octahedron with the pairs of opposite
vertices `{0, 1}`, `{2, 3}` and `{4, 5}`. -/
def octa : PreAbstractSimplicialComplex (Fin 6) where
  faces := {u | IsFaceOcta u}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, fun h => hs.2.1 (h.trans hts), fun h => hs.2.2.1 (h.trans hts),
      fun h => hs.2.2.2 (h.trans hts)⟩⟩

theorem octaOne_flip_aux : ∀ u : Finset (Fin 6), IsFaceOctaOne u ↔
    (IsFaceTetraSix u ∧ ¬ {0, 1, 2} ⊆ u) ∨
      (u.Nonempty ∧ u ⊆ {0, 1, 2} ∪ {4} ∧ ¬ {0, 1, 2} ⊆ u) := by
  decide

theorem octaOne_eq_bistellarFlip : octaOne = tetraSix.bistellarFlip {0, 1, 2} {4} := by
  ext u
  exact octaOne_flip_aux u

theorem octaOne_pair_aux : IsFaceTetraSix {0, 1, 2} ∧ ({4} : Finset (Fin 6)).Nonempty ∧
    Disjoint ({0, 1, 2} : Finset (Fin 6)) {4} ∧ ¬ IsFaceTetraSix {4} ∧
    ∀ t : Finset (Fin 6), t.Nonempty → Disjoint ({0, 1, 2} : Finset (Fin 6)) t →
      (IsFaceTetraSix ({0, 1, 2} ∪ t) ↔ t ⊂ {4}) := by
  decide

/-- The step from `tetraSix` to `octaOne` is a 1–3 move: the triangle `{0, 1, 2}` is subdivided
at the new vertex `4`. -/
theorem isBistellarPair_tetraSix : tetraSix.IsBistellarPair {0, 1, 2} {4} :=
  octaOne_pair_aux

theorem octaTwo_flip_aux : ∀ u : Finset (Fin 6), IsFaceOctaTwo u ↔
    (IsFaceOctaOne u ∧ ¬ {0, 1} ⊆ u) ∨ (u.Nonempty ∧ u ⊆ {0, 1} ∪ {3, 4} ∧ ¬ {0, 1} ⊆ u) := by
  decide

theorem octaTwo_eq_bistellarFlip : octaTwo = octaOne.bistellarFlip {0, 1} {3, 4} := by
  ext u
  exact octaTwo_flip_aux u

theorem octaTwo_pair_aux : IsFaceOctaOne {0, 1} ∧ ({3, 4} : Finset (Fin 6)).Nonempty ∧
    Disjoint ({0, 1} : Finset (Fin 6)) {3, 4} ∧ ¬ IsFaceOctaOne {3, 4} ∧
    ∀ t : Finset (Fin 6), t.Nonempty → Disjoint ({0, 1} : Finset (Fin 6)) t →
      (IsFaceOctaOne ({0, 1} ∪ t) ↔ t ⊂ {3, 4}) := by
  decide

/-- The step from `octaOne` to `octaTwo` is a 2–2 move: the edge `{0, 1}` is replaced by the edge
`{3, 4}`. -/
theorem isBistellarPair_octaOne : octaOne.IsBistellarPair {0, 1} {3, 4} :=
  octaTwo_pair_aux

theorem octaThree_flip_aux : ∀ u : Finset (Fin 6), IsFaceOctaThree u ↔
    (IsFaceOctaTwo u ∧ ¬ {0, 2, 3} ⊆ u) ∨ (u.Nonempty ∧ u ⊆ {0, 2, 3} ∪ {5} ∧ ¬ {0, 2, 3} ⊆ u) := by
  decide

theorem octaThree_eq_bistellarFlip : octaThree = octaTwo.bistellarFlip {0, 2, 3} {5} := by
  ext u
  exact octaThree_flip_aux u

theorem octaThree_pair_aux : IsFaceOctaTwo {0, 2, 3} ∧ ({5} : Finset (Fin 6)).Nonempty ∧
    Disjoint ({0, 2, 3} : Finset (Fin 6)) {5} ∧ ¬ IsFaceOctaTwo {5} ∧
    ∀ t : Finset (Fin 6), t.Nonempty → Disjoint ({0, 2, 3} : Finset (Fin 6)) t →
      (IsFaceOctaTwo ({0, 2, 3} ∪ t) ↔ t ⊂ {5}) := by
  decide

/-- The step from `octaTwo` to `octaThree` is a 1–3 move: the triangle `{0, 2, 3}` is subdivided
at the new vertex `5`. -/
theorem isBistellarPair_octaTwo : octaTwo.IsBistellarPair {0, 2, 3} {5} :=
  octaThree_pair_aux

theorem octa_flip_aux : ∀ u : Finset (Fin 6), IsFaceOcta u ↔
    (IsFaceOctaThree u ∧ ¬ {2, 3} ⊆ u) ∨ (u.Nonempty ∧ u ⊆ {2, 3} ∪ {1, 5} ∧ ¬ {2, 3} ⊆ u) := by
  decide

theorem octa_eq_bistellarFlip : octa = octaThree.bistellarFlip {2, 3} {1, 5} := by
  ext u
  exact octa_flip_aux u

theorem octa_pair_aux₁ : IsFaceOctaThree {2, 3} ∧ ({1, 5} : Finset (Fin 6)).Nonempty ∧
    Disjoint ({2, 3} : Finset (Fin 6)) {1, 5} ∧ ¬ IsFaceOctaThree {1, 5} := by
  decide

theorem octa_pair_aux₂ : ∀ t : Finset (Fin 6), t.Nonempty →
    Disjoint ({2, 3} : Finset (Fin 6)) t → (IsFaceOctaThree ({2, 3} ∪ t) ↔ t ⊂ {1, 5}) := by
  decide

/-- The step from `octaThree` to `octa` is a 2–2 move: the edge `{2, 3}` is replaced by the edge
`{1, 5}`. -/
theorem isBistellarPair_octaThree : octaThree.IsBistellarPair {2, 3} {1, 5} :=
  ⟨octa_pair_aux₁.1, octa_pair_aux₁.2.1, octa_pair_aux₁.2.2.1, octa_pair_aux₁.2.2.2,
    octa_pair_aux₂⟩

theorem tetraSix_trivalent_aux : IsFaceTetraSix {0} ∧ (1 : Fin 6) ≠ 2 ∧ (1 : Fin 6) ≠ 3 ∧
    (2 : Fin 6) ≠ 3 ∧ ∀ w : Fin 6, w ≠ 0 ∧ IsFaceTetraSix {0, w} ↔ w = 1 ∨ w = 2 ∨ w = 3 := by
  decide

/-- In the boundary of the tetrahedron the vertex `0` has exactly the three neighbours `1`, `2`
and `3`. -/
theorem hasTrivalentVertex_tetraSix : tetraSix.HasTrivalentVertex :=
  ⟨0, 1, 2, 3, tetraSix_trivalent_aux⟩

/-- Every vertex of the octahedron has exactly four neighbours. -/
theorem card_filter_isFaceOcta : ∀ i : Fin 6,
    (Finset.univ.filter fun j : Fin 6 => j ≠ i ∧ IsFaceOcta {i, j}).card = 4 := by
  decide

/-! ### The subdivision map in standard coordinates -/

/-- The linear map `(Fin 6 →₀ ℝ) → (Fin 4 →₀ ℝ)` that fixes the vertices `0, 1, 2, 3` and sends
the new vertices `4` and `5` to the midpoints of the edges `{0, 1}` and `{2, 3}`. -/
noncomputable def foldOcta : (Fin 6 →₀ ℝ) →ₗ[ℝ] (Fin 4 →₀ ℝ) :=
  Finsupp.linearCombination ℝ
    ![Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1, Finsupp.single 3 1,
      Finsupp.single 0 (1 / 2) + Finsupp.single 1 (1 / 2),
      Finsupp.single 2 (1 / 2) + Finsupp.single 3 (1 / 2)]

theorem foldOcta_apply_zero (x : Fin 6 →₀ ℝ) : foldOcta x 0 = x 0 + x 4 / 2 := by
  simp [foldOcta, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_six]
  ring

theorem foldOcta_apply_one (x : Fin 6 →₀ ℝ) : foldOcta x 1 = x 1 + x 4 / 2 := by
  simp [foldOcta, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_six]
  ring

theorem foldOcta_apply_two (x : Fin 6 →₀ ℝ) : foldOcta x 2 = x 2 + x 5 / 2 := by
  simp [foldOcta, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_six]
  ring

theorem foldOcta_apply_three (x : Fin 6 →₀ ℝ) : foldOcta x 3 = x 3 + x 5 / 2 := by
  simp [foldOcta, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_six]
  ring

/-- The polyhedron of the octahedron in coordinates. -/
theorem mem_space_onFinsupp_octa (x : Fin 6 →₀ ℝ) :
    x ∈ (onFinsupp (𝕜 := ℝ) octa).space ↔
      (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 1 ∧
        (x 0 = 0 ∨ x 1 = 0) ∧ (x 2 = 0 ∨ x 3 = 0) ∧ (x 4 = 0 ∨ x 5 = 0) := by
  rw [mem_space_onFinsupp_iff_sum, Fin.sum_univ_six]
  refine and_congr_right fun _ => and_congr_right fun hsum => ?_
  have hne : x.support.Nonempty :=
    support_nonempty_of_sum_eq_one (by rw [Fin.sum_univ_six]; exact hsum)
  show (x.support.Nonempty ∧ ¬ {0, 1} ⊆ x.support ∧ ¬ {2, 3} ⊆ x.support ∧
    ¬ {4, 5} ⊆ x.support) ↔ _
  simp only [hne, true_and, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finsupp.mem_support_iff, not_and_or, not_not]

/-- The subdivision map restricts to a bijection from the polyhedron of the octahedron onto the
boundary of the standard tetrahedron. -/
theorem bijOn_foldOcta :
    BijOn foldOcta (onFinsupp (𝕜 := ℝ) octa).space (stdSimplexBoundary 3).space := by
  refine ⟨fun x hx => ?_, fun x hx x' hx' hxx' => ?_, fun y hy => ?_⟩
  · obtain ⟨h0, h1, h01, h23, h45⟩ := (mem_space_onFinsupp_octa x).1 hx
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    have a4 := h0 4
    have a5 := h0 5
    refine (mem_space_stdSimplexBoundary 3 _).2 ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · show 0 ≤ foldOcta x 0
        rw [foldOcta_apply_zero]
        linarith
      · show 0 ≤ foldOcta x 1
        rw [foldOcta_apply_one]
        linarith
      · show 0 ≤ foldOcta x 2
        rw [foldOcta_apply_two]
        linarith
      · show 0 ≤ foldOcta x 3
        rw [foldOcta_apply_three]
        linarith
    · rw [Fin.sum_univ_four, foldOcta_apply_zero, foldOcta_apply_one, foldOcta_apply_two,
        foldOcta_apply_three]
      linarith
    · rcases h45 with h | h
      · rcases h01 with h' | h'
        · exact ⟨0, by rw [foldOcta_apply_zero, h, h']; norm_num⟩
        · exact ⟨1, by rw [foldOcta_apply_one, h, h']; norm_num⟩
      · rcases h23 with h' | h'
        · exact ⟨2, by rw [foldOcta_apply_two, h, h']; norm_num⟩
        · exact ⟨3, by rw [foldOcta_apply_three, h, h']; norm_num⟩
  · obtain ⟨h0, -, h01, h23, -⟩ := (mem_space_onFinsupp_octa x).1 hx
    obtain ⟨h0', -, h01', h23', -⟩ := (mem_space_onFinsupp_octa x').1 hx'
    have e0 := congrArg (fun z : Fin 4 →₀ ℝ => z 0) hxx'
    have e1 := congrArg (fun z : Fin 4 →₀ ℝ => z 1) hxx'
    have e2 := congrArg (fun z : Fin 4 →₀ ℝ => z 2) hxx'
    have e3 := congrArg (fun z : Fin 4 →₀ ℝ => z 3) hxx'
    simp only [foldOcta_apply_zero, foldOcta_apply_one, foldOcta_apply_two,
      foldOcta_apply_three] at e0 e1 e2 e3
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
      rcases h01 with h | h <;> rcases h01' with h' | h' <;> linarith
    · show x 1 = x' 1
      rcases h01 with h | h <;> rcases h01' with h' | h' <;> linarith
    · show x 2 = x' 2
      rcases h23 with h | h <;> rcases h23' with h' | h' <;> linarith
    · show x 3 = x' 3
      rcases h23 with h | h <;> rcases h23' with h' | h' <;> linarith
    · show x 4 = x' 4
      rcases h01 with h | h <;> rcases h01' with h' | h' <;> linarith
    · show x 5 = x' 5
      rcases h23 with h | h <;> rcases h23' with h' | h' <;> linarith
  · obtain ⟨h0, h1, hz⟩ := (mem_space_stdSimplexBoundary 3 y).1 hy
    rw [Fin.sum_univ_four] at h1
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    obtain ⟨m, hm⟩ : ∃ m, m = min (y 0) (y 1) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, n = min (y 2) (y 3) := ⟨_, rfl⟩
    have hm0 : m ≤ y 0 := hm ▸ min_le_left _ _
    have hm1 : m ≤ y 1 := hm ▸ min_le_right _ _
    have hn2 : n ≤ y 2 := hn ▸ min_le_left _ _
    have hn3 : n ≤ y 3 := hn ▸ min_le_right _ _
    have hm' : 0 ≤ m := hm ▸ le_min a0 a1
    have hn' : 0 ≤ n := hn ▸ le_min a2 a3
    have hmin : m = y 0 ∨ m = y 1 := (min_choice (y 0) (y 1)).imp hm.trans hm.trans
    have hnin : n = y 2 ∨ n = y 3 := (min_choice (y 2) (y 3)).imp hn.trans hn.trans
    have hzero : m = 0 ∨ n = 0 := by
      obtain ⟨i, hi⟩ := hz
      fin_cases i
      · exact Or.inl (le_antisymm (hi ▸ hm0) hm')
      · exact Or.inl (le_antisymm (hi ▸ hm1) hm')
      · exact Or.inr (le_antisymm (hi ▸ hn2) hn')
      · exact Or.inr (le_antisymm (hi ▸ hn3) hn')
    refine ⟨Finsupp.single 0 (y 0 - m) + Finsupp.single 1 (y 1 - m) +
      Finsupp.single 2 (y 2 - n) + Finsupp.single 3 (y 3 - n) + Finsupp.single 4 (2 * m) +
      Finsupp.single 5 (2 * n), ?_, ?_⟩
    · refine (mem_space_onFinsupp_octa _).2 ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
      · fin_cases i <;> simp <;> linarith
      · simp
        linarith
      · rcases hmin with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
      · rcases hnin with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
      · rcases hzero with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
    · ext i
      fin_cases i
      · simp [foldOcta_apply_zero]
      · simp [foldOcta_apply_one]
      · simp [foldOcta_apply_two]
      · simp [foldOcta_apply_three]

/-! ### The octahedron is a closed combinatorial surface -/

theorem octa_link_aux_zero : ∀ u : Finset (Fin 6),
    (∃ s : Finset (Fin 4), (s.Nonempty ∧ ¬ {0, 2} ⊆ s ∧ ¬ {1, 3} ⊆ s) ∧
      s.image ![2, 4, 3, 5] = u) ↔
      (u.Nonempty ∧ ¬ {0, 1} ⊆ u ∧ ¬ {2, 3} ⊆ u ∧ ¬ {4, 5} ⊆ u) ∧ Disjoint {0} u ∧
        (({0} ∪ u).Nonempty ∧ ¬ {0, 1} ⊆ {0} ∪ u ∧ ¬ {2, 3} ⊆ {0} ∪ u ∧
          ¬ {4, 5} ⊆ {0} ∪ u) := by
  decide

theorem octa_link_aux_one : ∀ u : Finset (Fin 6),
    (∃ s : Finset (Fin 4), (s.Nonempty ∧ ¬ {0, 2} ⊆ s ∧ ¬ {1, 3} ⊆ s) ∧
      s.image ![2, 4, 3, 5] = u) ↔
      (u.Nonempty ∧ ¬ {0, 1} ⊆ u ∧ ¬ {2, 3} ⊆ u ∧ ¬ {4, 5} ⊆ u) ∧ Disjoint {1} u ∧
        (({1} ∪ u).Nonempty ∧ ¬ {0, 1} ⊆ {1} ∪ u ∧ ¬ {2, 3} ⊆ {1} ∪ u ∧
          ¬ {4, 5} ⊆ {1} ∪ u) := by
  decide

theorem octa_link_aux_two : ∀ u : Finset (Fin 6),
    (∃ s : Finset (Fin 4), (s.Nonempty ∧ ¬ {0, 2} ⊆ s ∧ ¬ {1, 3} ⊆ s) ∧
      s.image ![0, 4, 1, 5] = u) ↔
      (u.Nonempty ∧ ¬ {0, 1} ⊆ u ∧ ¬ {2, 3} ⊆ u ∧ ¬ {4, 5} ⊆ u) ∧ Disjoint {2} u ∧
        (({2} ∪ u).Nonempty ∧ ¬ {0, 1} ⊆ {2} ∪ u ∧ ¬ {2, 3} ⊆ {2} ∪ u ∧
          ¬ {4, 5} ⊆ {2} ∪ u) := by
  decide

theorem octa_link_aux_three : ∀ u : Finset (Fin 6),
    (∃ s : Finset (Fin 4), (s.Nonempty ∧ ¬ {0, 2} ⊆ s ∧ ¬ {1, 3} ⊆ s) ∧
      s.image ![0, 4, 1, 5] = u) ↔
      (u.Nonempty ∧ ¬ {0, 1} ⊆ u ∧ ¬ {2, 3} ⊆ u ∧ ¬ {4, 5} ⊆ u) ∧ Disjoint {3} u ∧
        (({3} ∪ u).Nonempty ∧ ¬ {0, 1} ⊆ {3} ∪ u ∧ ¬ {2, 3} ⊆ {3} ∪ u ∧
          ¬ {4, 5} ⊆ {3} ∪ u) := by
  decide

theorem octa_link_aux_four : ∀ u : Finset (Fin 6),
    (∃ s : Finset (Fin 4), (s.Nonempty ∧ ¬ {0, 2} ⊆ s ∧ ¬ {1, 3} ⊆ s) ∧
      s.image ![0, 2, 1, 3] = u) ↔
      (u.Nonempty ∧ ¬ {0, 1} ⊆ u ∧ ¬ {2, 3} ⊆ u ∧ ¬ {4, 5} ⊆ u) ∧ Disjoint {4} u ∧
        (({4} ∪ u).Nonempty ∧ ¬ {0, 1} ⊆ {4} ∪ u ∧ ¬ {2, 3} ⊆ {4} ∪ u ∧
          ¬ {4, 5} ⊆ {4} ∪ u) := by
  decide

theorem octa_link_aux_five : ∀ u : Finset (Fin 6),
    (∃ s : Finset (Fin 4), (s.Nonempty ∧ ¬ {0, 2} ⊆ s ∧ ¬ {1, 3} ⊆ s) ∧
      s.image ![0, 2, 1, 3] = u) ↔
      (u.Nonempty ∧ ¬ {0, 1} ⊆ u ∧ ¬ {2, 3} ⊆ u ∧ ¬ {4, 5} ⊆ u) ∧ Disjoint {5} u ∧
        (({5} ∪ u).Nonempty ∧ ¬ {0, 1} ⊆ {5} ∪ u ∧ ¬ {2, 3} ⊆ {5} ∪ u ∧
          ¬ {4, 5} ⊆ {5} ∪ u) := by
  decide

/-- The standard realisation of the octahedron is a closed combinatorial surface: the link of
each vertex is a square. -/
theorem isCombinatorialManifold_onFinsupp_octa :
    (onFinsupp (𝕜 := ℝ) octa).IsCombinatorialManifold 2 := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨i, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  fin_cases i
  · exact isCombinatorialSphere_link_of_square octa 0 (f := ![2, 4, 3, 5]) (by decide)
      octa_link_aux_zero
  · exact isCombinatorialSphere_link_of_square octa 1 (f := ![2, 4, 3, 5]) (by decide)
      octa_link_aux_one
  · exact isCombinatorialSphere_link_of_square octa 2 (f := ![0, 4, 1, 5]) (by decide)
      octa_link_aux_two
  · exact isCombinatorialSphere_link_of_square octa 3 (f := ![0, 4, 1, 5]) (by decide)
      octa_link_aux_three
  · exact isCombinatorialSphere_link_of_square octa 4 (f := ![0, 2, 1, 3]) (by decide)
      octa_link_aux_four
  · exact isCombinatorialSphere_link_of_square octa 5 (f := ![0, 2, 1, 3]) (by decide)
      octa_link_aux_five

/-! ### Sequences -/

/-- The subdivision map of the octahedron on sequences: the first six coordinates are folded and
read as a sequence again. It fixes `e₀, …, e₃` and sends `e₄` to `(e₀ + e₁) / 2` and `e₅` to
`(e₂ + e₃) / 2`. -/
noncomputable def foldOctaSeq : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  (toSeq 4 ∘ₗ foldOcta ∘ₗ (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 6)).symm.toLinearMap) ∘ₗ
    LinearMap.pi fun i : Fin 6 => LinearMap.proj (i : ℕ)

theorem foldOctaSeq_eq (x : ℕ → ℝ) : foldOctaSeq x = toSeq 4 (foldOcta (ofSeq 6 x)) :=
  rfl

theorem foldOctaSeq_toSeq (x : Fin 6 →₀ ℝ) :
    foldOctaSeq (toSeq 6 x) = toSeq 4 (foldOcta x) := by
  rw [foldOctaSeq_eq, ofSeq_toSeq]

theorem continuous_foldOctaSeq : Continuous foldOctaSeq :=
  (LinearMap.continuous_of_finiteDimensional
    (toSeq 4 ∘ₗ foldOcta ∘ₗ (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 6)).symm.toLinearMap)).comp
    (continuous_pi fun i : Fin 6 => continuous_apply (i : ℕ))

/-! ### The octahedron in `ℕ → ℝ` -/

section Complexes

open scoped Classical

/-- The boundary of the octahedron with vertices `e₀, …, e₅` in `ℕ → ℝ`, the pairs of opposite
vertices being `{e₀, e₁}`, `{e₂, e₃}` and `{e₄, e₅}`: the complex `octa` on the coordinate
sequences. -/
noncomputable def octahedron : SimplicialComplex ℝ (ℕ → ℝ) :=
  (onFinsupp (𝕜 := ℝ) octa).imageOfInjOn (toSeq 6) (toSeq_injective 6).injOn

theorem isCombinatorialManifold_octahedron : octahedron.IsCombinatorialManifold 2 :=
  isCombinatorialManifold_onFinsupp_octa.imageOfInjOn (toSeq 6) (toSeq_injective 6)

theorem space_octahedron : octahedron.space = toSeq 6 '' (onFinsupp (𝕜 := ℝ) octa).space :=
  space_imageOfInjOn _ _ _

/-- The subdivision map is a bijection from the polyhedron of the octahedron onto that of the
boundary of the tetrahedron. -/
theorem bijOn_foldOctaSeq : BijOn foldOctaSeq octahedron.space coarse.space := by
  rw [space_octahedron, space_coarse]
  exact bijOn_image_image bijOn_foldOcta (toSeq_injective 4) foldOctaSeq_toSeq

theorem bijOn_seqToR4_comp_foldOctaSeq :
    BijOn (seqToR4 ∘ₗ foldOctaSeq) octahedron.space tetraR4.space :=
  bijOn_seqToR4.comp bijOn_foldOctaSeq

/-- The homeomorphism from the octahedron to the sphere in `ℝ⁴`: the subdivision map followed by
the first four coordinates. -/
noncomputable def octahedronHomeo : octahedron.space ≃ₜ tetraR4.space :=
  homeomorphOfLinearBijOn isCombinatorialManifold_octahedron.1 (seqToR4 ∘ₗ foldOctaSeq)
    (continuous_seqToR4.comp continuous_foldOctaSeq) bijOn_seqToR4_comp_foldOctaSeq

theorem octahedronHomeo_apply (x : octahedron.space) :
    (octahedronHomeo x : EuclideanSpace ℝ (Fin 4)) = seqToR4 (foldOctaSeq x) :=
  rfl

theorem isPLMap_octahedronHomeo :
    octahedron.IsPLMap fun x => (octahedronHomeo x : EuclideanSpace ℝ (Fin 4)) :=
  isPLMap_homeomorphOfLinearBijOn _ _ _ _

theorem isPLMap_octahedronHomeo_symm :
    tetraR4.IsPLMap fun y => (octahedronHomeo.symm y : ℕ → ℝ) :=
  isPLMap_homeomorphOfLinearBijOn_symm _ isCombinatorialManifold_tetraR4.1 _ _ _

/-- The transition from the octahedral triangulation to the coarse one is the subdivision map. -/
theorem coarseHomeo_symm_octahedronHomeo (x : octahedron.space) :
    (coarseHomeo.symm (octahedronHomeo x) : ℕ → ℝ) = foldOctaSeq x :=
  congrArg Subtype.val ((coarseHomeo.symm_apply_eq
    (x := ⟨foldOctaSeq x, bijOn_foldOctaSeq.mapsTo x.2⟩)).2 (Subtype.ext rfl))

/-! ### The four bistellar moves -/

/-- The faces of the octahedron in `ℕ → ℝ`: the sets of coordinate sequences indexed by the faces
of `octa`. -/
theorem mem_faces_octahedron {t : Finset (ℕ → ℝ)} :
    t ∈ octahedron.faces ↔ ∃ u ∈ octa.faces, u.image (fun i : Fin 6 => vertex i) = t :=
  mem_faces_imageOfInjOn_toSeq octa

theorem toPreAbstractSimplicialComplex_octahedron :
    octahedron.toPreAbstractSimplicialComplex = octa.map fun i : Fin 6 => vertex i := by
  ext t
  exact mem_faces_octahedron

theorem tetraSix_aux : ∀ u : Finset (Fin 6), IsFaceTetraSix u ↔
    ∃ w : Finset (Fin 4), (w.Nonempty ∧ w ≠ Finset.univ) ∧
      w.image (Fin.castLE (by decide : 4 ≤ 6)) = u := by
  decide

theorem toPreAbstractSimplicialComplex_coarse_six :
    coarse.toPreAbstractSimplicialComplex = tetraSix.map fun i : Fin 6 => vertex i := by
  ext t
  refine mem_faces_coarse.trans ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.image (Fin.castLE (by decide : 4 ≤ 6)), (tetraSix_aux _).2 ⟨w, hw, rfl⟩, by
      beta_reduce
      rw [Finset.image_image]
      rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (tetraSix_aux u).1 hu
    exact ⟨w, hw, by
      beta_reduce
      rw [Finset.image_image]
      rfl⟩

theorem card_image_vertex (u : Finset (Fin 6)) :
    (u.image fun i : Fin 6 => vertex i).card = u.card :=
  Finset.card_image_of_injective _ (vertex_fin_injective 6)

/-- The octahedron is obtained from the boundary of the tetrahedron by four bistellar moves: a
1–3 move, a 2–2 move, a 1–3 move and a 2–2 move. -/
theorem exists_bistellarFlip_coarse_octahedron :
    ∃ K₁ K₂ K₃ : PreAbstractSimplicialComplex (ℕ → ℝ),
      (∃ A B, coarse.toPreAbstractSimplicialComplex.IsBistellarPair A B ∧ A.card = 3 ∧
        B.card = 1 ∧ K₁ = coarse.toPreAbstractSimplicialComplex.bistellarFlip A B) ∧
      (∃ A B, K₁.IsBistellarPair A B ∧ A.card = 2 ∧ B.card = 2 ∧ K₂ = K₁.bistellarFlip A B) ∧
      (∃ A B, K₂.IsBistellarPair A B ∧ A.card = 3 ∧ B.card = 1 ∧ K₃ = K₂.bistellarFlip A B) ∧
      ∃ A B, K₃.IsBistellarPair A B ∧ A.card = 2 ∧ B.card = 2 ∧
        octahedron.toPreAbstractSimplicialComplex = K₃.bistellarFlip A B := by
  have hv := vertex_fin_injective 6
  refine ⟨octaOne.map fun i : Fin 6 => vertex i, octaTwo.map fun i : Fin 6 => vertex i,
    octaThree.map fun i : Fin 6 => vertex i, ?_, ?_, ?_, ?_⟩
  · refine ⟨_, _, toPreAbstractSimplicialComplex_coarse_six ▸
      isBistellarPair_tetraSix.map_of_injective hv, ?_, ?_, ?_⟩
    · rw [card_image_vertex]
      rfl
    · rw [card_image_vertex]
      rfl
    · rw [toPreAbstractSimplicialComplex_coarse_six, octaOne_eq_bistellarFlip,
        PreAbstractSimplicialComplex.bistellarFlip_map_of_injective _ hv]
  · refine ⟨_, _, isBistellarPair_octaOne.map_of_injective hv, ?_, ?_, ?_⟩
    · rw [card_image_vertex]
      rfl
    · rw [card_image_vertex]
      rfl
    · rw [octaTwo_eq_bistellarFlip,
        PreAbstractSimplicialComplex.bistellarFlip_map_of_injective _ hv]
  · refine ⟨_, _, isBistellarPair_octaTwo.map_of_injective hv, ?_, ?_, ?_⟩
    · rw [card_image_vertex]
      rfl
    · rw [card_image_vertex]
      rfl
    · rw [octaThree_eq_bistellarFlip,
        PreAbstractSimplicialComplex.bistellarFlip_map_of_injective _ hv]
  · refine ⟨_, _, isBistellarPair_octaThree.map_of_injective hv, ?_, ?_, ?_⟩
    · rw [card_image_vertex]
      rfl
    · rw [card_image_vertex]
      rfl
    · rw [toPreAbstractSimplicialComplex_octahedron, octa_eq_bistellarFlip,
        PreAbstractSimplicialComplex.bistellarFlip_map_of_injective _ hv]

theorem bistellarEquivalent_coarse_octahedron :
    coarse.toPreAbstractSimplicialComplex.BistellarEquivalent
      octahedron.toPreAbstractSimplicialComplex := by
  obtain ⟨K₁, K₂, K₃, ⟨A₁, B₁, h₁, -, -, e₁⟩, ⟨A₂, B₂, h₂, -, -, e₂⟩, ⟨A₃, B₃, h₃, -, -, e₃⟩,
    A₄, B₄, h₄, -, -, e₄⟩ := exists_bistellarFlip_coarse_octahedron
  exact ⟨isCombinatorialManifold_coarse.1, .head (Or.inl ⟨A₁, B₁, h₁, e₁⟩)
    (.head (Or.inl ⟨A₂, B₂, h₂, e₂⟩) (.head (Or.inl ⟨A₃, B₃, h₃, e₃⟩)
      (.single (Or.inl ⟨A₄, B₄, h₄, e₄⟩))))⟩

/-! ### The 2–2 moves are needed -/

theorem hasTrivalentVertex_coarse :
    coarse.toPreAbstractSimplicialComplex.HasTrivalentVertex :=
  toPreAbstractSimplicialComplex_coarse_six ▸
    hasTrivalentVertex_tetraSix.map (vertex_fin_injective 6)

theorem not_hasTrivalentVertex_octahedron :
    ¬ octahedron.toPreAbstractSimplicialComplex.HasTrivalentVertex := by
  rintro ⟨v, a, b, c, hv, -, -, -, h⟩
  obtain ⟨u, hu, huv⟩ := mem_faces_octahedron.1 hv
  obtain ⟨i, rfl⟩ : ∃ i : Fin 6, vertex i = v := by
    obtain ⟨i, hi⟩ := hu.1
    exact ⟨i, Finset.mem_singleton.1 (huv ▸ Finset.mem_image_of_mem _ hi)⟩
  have hsub : (Finset.univ.filter fun j : Fin 6 => j ≠ i ∧ IsFaceOcta {i, j}).image
      (fun j : Fin 6 => vertex j) ⊆ {a, b, c} := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hji, hf⟩ := (Finset.mem_filter.1 hj).2
    have hw' := (h (vertex j)).1 ⟨fun h' => hji (vertex_fin_injective 6 h'),
      mem_faces_octahedron.2 ⟨{i, j}, hf, by
        rw [Finset.image_insert, Finset.image_singleton]⟩⟩
    simpa using hw'
  have hcard := Finset.card_le_card hsub
  rw [card_image_vertex, card_filter_isFaceOcta] at hcard
  exact absurd (hcard.trans Finset.card_le_three) (by norm_num)

/-- The octahedron is not reached from the boundary of the tetrahedron by 1–3 moves and
relabellings of the vertices alone: such moves leave a vertex with exactly three neighbours, and
every vertex of the octahedron has four. -/
theorem not_reflTransGen_coarse_octahedron :
    ¬ Relation.ReflTransGen (fun X Y : PreAbstractSimplicialComplex (ℕ → ℝ) =>
      (∃ A B, X.IsBistellarPair A B ∧ A.card = 3 ∧ B.card = 1 ∧ Y = X.bistellarFlip A B) ∨
        ∃ e : Equiv.Perm (ℕ → ℝ), Y = X.map e)
      coarse.toPreAbstractSimplicialComplex octahedron.toPreAbstractSimplicialComplex :=
  fun h => not_hasTrivalentVertex_octahedron (hasTrivalentVertex_coarse.of_reflTransGen h)

/-! ### The octahedron refines the boundary of the tetrahedron -/

theorem foldOcta_single (i : Fin 6) :
    foldOcta (Finsupp.single i 1) =
      ![Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1, Finsupp.single 3 1,
        Finsupp.single 0 (1 / 2) + Finsupp.single 1 (1 / 2),
        Finsupp.single 2 (1 / 2) + Finsupp.single 3 (1 / 2)] i := by
  simp [foldOcta]

theorem foldOcta_aux : ∀ u : Finset (Fin 6), IsFaceOcta u →
    ∃ w : Finset (Fin 4), (w.Nonempty ∧ w ≠ Finset.univ) ∧
      ∀ i ∈ u, (![{0}, {1}, {2}, {3}, {0, 1}, {2, 3}] : Fin 6 → Finset (Fin 4)) i ⊆ w := by
  decide

/-- The subdivision map takes each vertex of the octahedron into the face of the standard
tetrahedron spanned by its support: a vertex for `0, 1, 2, 3`, the edges `{0, 1}` and `{2, 3}`
for the new vertices `4` and `5`. -/
theorem foldOcta_single_mem_convexHull (i : Fin 6) :
    foldOcta (Finsupp.single i 1) ∈ convexHull ℝ
      ((((![{0}, {1}, {2}, {3}, {0, 1}, {2, 3}] : Fin 6 → Finset (Fin 4)) i).image
        fun j => Finsupp.single j (1 : ℝ) : Finset (Fin 4 →₀ ℝ)) : Set (Fin 4 →₀ ℝ)) := by
  rw [mem_convexHull_image_single, foldOcta_single]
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
  · refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · fin_cases j <;> simp
    · simp
      norm_num
    · fin_cases j <;> simp at hj ⊢

/-- The subdivision map takes each face of the octahedron into a face of the boundary of the
standard tetrahedron. -/
theorem exists_foldOcta_mem_convexHull {u : Finset (Fin 6)} (hu : u ∈ octa.faces) :
    ∃ w ∈ (properFaces 3).faces, ∀ z ∈ convexHull ℝ
        ((u.image fun i => Finsupp.single i (1 : ℝ) : Finset (Fin 6 →₀ ℝ)) : Set (Fin 6 →₀ ℝ)),
      foldOcta z ∈ convexHull ℝ
        ((w.image fun j => Finsupp.single j (1 : ℝ) : Finset (Fin 4 →₀ ℝ)) : Set (Fin 4 →₀ ℝ)) := by
  obtain ⟨w, hw, hsub⟩ := foldOcta_aux u hu
  refine ⟨w, hw, fun z hz => ?_⟩
  have himg : foldOcta '' convexHull ℝ
      ((u.image fun i => Finsupp.single i (1 : ℝ) : Finset (Fin 6 →₀ ℝ)) : Set (Fin 6 →₀ ℝ)) ⊆
      convexHull ℝ
        ((w.image fun j => Finsupp.single j (1 : ℝ) : Finset (Fin 4 →₀ ℝ)) : Set (Fin 4 →₀ ℝ)) := by
    rw [foldOcta.image_convexHull]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨_, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image (hsub i hi)))
      (foldOcta_single_mem_convexHull i)
  exact himg ⟨z, hz, rfl⟩

/-- The octahedron refines the boundary of the tetrahedron: the subdivision map takes each of its
faces into a face of the boundary of the tetrahedron. -/
theorem exists_foldOctaSeq_mem_convexHull {s : Finset (ℕ → ℝ)} (hs : s ∈ octahedron.faces) :
    ∃ t ∈ coarse.faces, ∀ x ∈ convexHull ℝ (s : Set (ℕ → ℝ)),
      foldOctaSeq x ∈ convexHull ℝ (t : Set (ℕ → ℝ)) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hs
  obtain ⟨w, hw, h⟩ := exists_foldOcta_mem_convexHull hu
  refine ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, fun x hx => ?_⟩
  beta_reduce at hx ⊢
  rw [Finset.coe_image, ← (toSeq 6).image_convexHull] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [foldOctaSeq_toSeq, Finset.coe_image, ← (toSeq 4).image_convexHull]
  exact ⟨foldOcta z, h z hz, rfl⟩

/-! ### The boundary of the tetrahedron does not refine the octahedron -/

/-- The subdivision map fixes the old vertices `e₀, e₁, e₂, e₃`. -/
theorem foldOctaSeq_vertex (j : Fin 4) : foldOctaSeq (vertex j) = vertex j := by
  have h : vertex j = toSeq 6 (Finsupp.single (Fin.castLE (by decide : 4 ≤ 6) j) 1) :=
    vertex_eq_toSeq 6 (Fin.castLE (by decide : 4 ≤ 6) j)
  rw [h, foldOctaSeq_toSeq, foldOcta_single, ← h, vertex_eq_toSeq 4 j]
  fin_cases j <;> rfl

theorem octa_singleton_aux : ∀ i : Fin 6, IsFaceOcta {i} := by
  decide

theorem vertex_mem_vertices_octahedron (i : Fin 6) : vertex i ∈ octahedron.vertices :=
  mem_vertices.2 (mem_faces_octahedron.2 ⟨{i}, octa_singleton_aux i, Finset.image_singleton _ _⟩)

theorem edge_aux' : ∀ i : Fin 6, i ∈ ({0, 1} : Finset (Fin 6)) →
    ∃ j : Fin 4, j ∈ ({0, 1} : Finset (Fin 4)) ∧ Fin.castLE (by decide : 4 ≤ 6) j = i := by
  decide

/-- The boundary of the tetrahedron does not refine the octahedron: the subdivision map takes no
face of the octahedron onto a set containing the edge `{e₀, e₁}`. -/
theorem not_convexHull_edge_subset_image_foldOctaSeq {t : Finset (ℕ → ℝ)}
    (ht : t ∈ octahedron.faces) :
    ¬ convexHull ℝ (edge : Set (ℕ → ℝ)) ⊆ foldOctaSeq '' convexHull ℝ (t : Set (ℕ → ℝ)) := by
  intro hsub
  obtain ⟨u, hu, rfl⟩ := mem_faces_octahedron.1 ht
  refine hu.2.1 fun i hi => ?_
  obtain ⟨j, hj, rfl⟩ := edge_aux' i hi
  have hmem : vertex j ∈ convexHull ℝ (edge : Set (ℕ → ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))
  obtain ⟨x, hx, hxj⟩ := hsub hmem
  have hxv : x = vertex (Fin.castLE (by decide : 4 ≤ 6) j) :=
    bijOn_foldOctaSeq.injOn (octahedron.convexHull_subset_space ht hx)
      (octahedron.vertices_subset_space (vertex_mem_vertices_octahedron _))
      (hxj.trans (foldOctaSeq_vertex j).symm)
  rw [hxv, vertex_mem_convexHull_iff (vertex_mem_vertices_octahedron _) ht] at hx
  obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 hx
  exact vertex_fin_injective 6 hkj ▸ hk

end Complexes

/-! ### The inverse of the subdivision of a triangle -/

theorem unflip_aux : ∀ u : Finset (Fin 5),
    (∃ w : Finset (Fin 4), (w.Nonempty ∧ w ≠ Finset.univ) ∧ w.image Fin.castSucc = u) ↔
      ((u.Nonempty ∧ ¬ {1, 2, 3} ⊆ u ∧ ¬ {0, 4} ⊆ u) ∧ ¬ {4} ⊆ u) ∨
        (u.Nonempty ∧ u ⊆ {4} ∪ {1, 2, 3} ∧ ¬ {4} ⊆ u) := by
  decide

/-- The boundary of the tetrahedron is the bistellar flip of the subdivided complex along the new
vertex `4` and the triangle `{1, 2, 3}`: a 3–1 move, the inverse of the subdivision. -/
theorem tetra_eq_bistellarFlip : tetra = stellar.bistellarFlip {4} {1, 2, 3} := by
  ext u
  exact unflip_aux u

theorem unpair_aux : (({4} : Finset (Fin 5)).Nonempty ∧ ¬ {1, 2, 3} ⊆ ({4} : Finset (Fin 5)) ∧
      ¬ {0, 4} ⊆ ({4} : Finset (Fin 5))) ∧
    ({1, 2, 3} : Finset (Fin 5)).Nonempty ∧ Disjoint ({4} : Finset (Fin 5)) {1, 2, 3} ∧
    ¬ (({1, 2, 3} : Finset (Fin 5)).Nonempty ∧ ¬ {1, 2, 3} ⊆ ({1, 2, 3} : Finset (Fin 5)) ∧
      ¬ {0, 4} ⊆ ({1, 2, 3} : Finset (Fin 5))) ∧
    ∀ t : Finset (Fin 5), t.Nonempty → Disjoint ({4} : Finset (Fin 5)) t →
      ((({4} ∪ t : Finset (Fin 5)).Nonempty ∧ ¬ {1, 2, 3} ⊆ {4} ∪ t ∧ ¬ {0, 4} ⊆ {4} ∪ t) ↔
        t ⊂ {1, 2, 3}) := by
  decide

/-- The new vertex `4` and the triangle `{1, 2, 3}` support a bistellar move in the subdivided
complex. -/
theorem isBistellarPair_stellar : stellar.IsBistellarPair {4} {1, 2, 3} :=
  unpair_aux

section Complexes

open scoped Classical

/-- The boundary of the tetrahedron is obtained from the subdivided complex by a bistellar move:
the cone from `e₄` is replaced by the triangle `{e₁, e₂, e₃}`. -/
theorem isBistellarMove_fine_coarse :
    fine.toPreAbstractSimplicialComplex.IsBistellarMove coarse.toPreAbstractSimplicialComplex := by
  rw [toPreAbstractSimplicialComplex_coarse, toPreAbstractSimplicialComplex_fine]
  refine ⟨_, _, isBistellarPair_stellar.map_of_injective (vertex_fin_injective 5), ?_⟩
  rw [tetra_eq_bistellarFlip,
    PreAbstractSimplicialComplex.bistellarFlip_map_of_injective _ (vertex_fin_injective 5)]

theorem bistellarEquivalent_fine_coarse :
    fine.toPreAbstractSimplicialComplex.BistellarEquivalent
      coarse.toPreAbstractSimplicialComplex :=
  ⟨isCombinatorialManifold_fine.1,
    Relation.ReflTransGen.single (Or.inl isBistellarMove_fine_coarse)⟩

end Complexes

end Geometry.SimplicialComplex.StellarTetra
