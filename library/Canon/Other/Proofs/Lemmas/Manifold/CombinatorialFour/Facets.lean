import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.VertexLink
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFourManifold

/-!
# The 4-simplices of a combinatorial 4-manifold

Every simplex is a face of a 4-simplex, since the link of a vertex is a triangulated sphere, and
each side of a tetrahedron has its own 4-simplex.

## Main definitions

* `Canon.OrientedCombinatorialFourManifold.coface`: the 4-simplex on a side of a tetrahedron, with
  the position of the tetrahedron in it.

## Main results

* `Canon.OrientedCombinatorialFourManifold.exists_simplex_four_superset`
* `Canon.OrientedCombinatorialFourManifold.five_le_card_of_mem_faces`
-/

noncomputable section

namespace Canon

namespace OrientedCombinatorialFourManifold

open OrderedSimplicialComplex

variable {V : Type} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)

/-- Every simplex is a face of a 4-simplex. -/
theorem exists_simplex_four_superset {g : Finset V} (hg : g ∈ W.faces) :
    ∃ t : W.Simplex 4, g ⊆ t.vertices := by
  classical
  obtain ⟨v, hv⟩ := (W.isRelLowerSet_faces hg).1
  obtain ⟨u, hu, hgu⟩ : ∃ u ∈ (W.linkComplex v).faces, g ⊆ insert v (u.map (W.linkEmb v)) := by
    obtain ⟨s, hs⟩ := W.exists_map_linkEmb_eq v hg hv
    rcases s.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨h⟩ := W.nonempty_homeomorph_linkComplex v
      obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty
        (E := EuclideanSpace ℝ (Fin 4)) (x := 0)).2 zero_le_one
      obtain ⟨x, -⟩ := h.surjective ⟨w, hw⟩
      refine ⟨PLSmoothing.positiveSupport x.1, PLSmoothing.positiveSupport_mem_faces x.2,
        fun a ha => ?_⟩
      rcases eq_or_ne a v with hav | hav
      · exact Finset.mem_insert.2 (Or.inl hav)
      · have hmem := hs.symm ▸ Finset.mem_erase.2 ⟨hav, ha⟩
        simp at hmem
    · exact ⟨s, ⟨hne, by rwa [hs, Finset.insert_erase hv]⟩,
        by rw [hs, Finset.insert_erase hv]⟩
  have hM : IsTopologicalManifoldWithBoundary 3 SphereThree :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨q, hq, huq⟩ := Triangulation.exists_tet_superset
    ((W.linkTriangulation v).isPLManifoldSet_geometricComplex hM) (s := u) hu
  obtain ⟨hqf, hqc⟩ := (W.linkTriangulation v).mem_tets.1 hq
  have hvq : v ∉ q.map (W.linkEmb v) := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    exact W.linkEmb_ne v i hi
  obtain ⟨t, ht⟩ := exists_simplex (K := W.toOrderedSimplicialComplex) (n := 4)
    (hqf : q ∈ (W.linkComplex v).faces).2
    ((Finset.card_insert_of_notMem hvq).trans
      (congrArg (· + 1) ((Finset.card_map _).trans hqc)))
  exact ⟨t, ht ▸ hgu.trans (Finset.insert_subset_insert _ (Finset.map_subset_map.2 huq))⟩

/-- A complex with a simplex has five vertices. -/
theorem five_le_card_of_mem_faces {g : Finset V} (hg : g ∈ W.faces) : 5 ≤ Fintype.card V := by
  obtain ⟨t, -⟩ := W.exists_simplex_four_superset hg
  exact (Nat.le_of_eq t.card_vertices.symm).trans (Finset.card_le_univ _)

/-- The 4-simplex that induces on a tetrahedron the sign `+` (for `true`) or `-`, with the
position in it of the tetrahedron. -/
def coface (τ : W.Simplex 3) (b : Bool) : W.Simplex 4 × Fin 5 :=
  (W.existsUnique_coface τ (if b then 1 else -1)).choose

/-- The coface has the tetrahedron as the face at its position. -/
theorem face_coface (τ : W.Simplex 3) (b : Bool) :
    (W.coface τ b).1.face (W.coface τ b).2 = τ :=
  (W.existsUnique_coface τ _).choose_spec.1.1

/-- The coface induces the sign of its side. -/
theorem sign_coface (τ : W.Simplex 3) (b : Bool) :
    W.sign (W.coface τ b).1 * (-1) ^ ((W.coface τ b).2 : ℕ) = if b then 1 else -1 :=
  (W.existsUnique_coface τ _).choose_spec.1.2

/-- A tetrahedron of a 4-simplex has it on the side of the sign induced on it. -/
theorem coface_face (t : W.Simplex 4) (i : Fin 5) :
    W.coface (t.face i) (decide (W.sign t * (-1) ^ (i : ℕ) = 1)) = (t, i) := by
  refine (W.existsUnique_coface _ _).unique ⟨W.face_coface _ _, W.sign_coface _ _⟩ ⟨rfl, ?_⟩
  rcases Int.units_eq_one_or (W.sign t * (-1) ^ (i : ℕ)) with h | h <;> simp [h]

end OrientedCombinatorialFourManifold

end Canon
