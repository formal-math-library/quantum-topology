import Canon.Lemmas.Triangulation.StellarSubdivision
import Canon.Lemmas.Triangulation.SimplexBoundary
import Canon.Lemmas.Topology.SimplexBallHomeomorph

/-!
# An infinite family of triangulations of the sphere

The boundary of a tetrahedron triangulates the sphere with four vertices. Subdividing one
triangle at a time, always a triangle with the vertices `0` and `1`, gives for every `N` a
triangulation of the same sphere with `N + 4` vertices, in which the vertex `0` is joined to all
the other vertices.

## Main declarations

* `SphereFan m`: a complex on `m + 1` vertices with a homeomorphism from its realisation onto
  the unit sphere of `ℝ³`, in which `{0, 1, m}` is a maximal face and `0` is joined to every
  vertex.
* `SphereFan.base`: the boundary of the tetrahedron.
* `SphereFan.step`: the subdivision of the face `{0, 1, m}`.
* `sphereFan N`: such a complex with `N + 4` vertices.
* `exists_triangulation_sphere_fan`: the triangulations of the sphere that they give.
-/

open Finset

/-- The realisation of the boundary of a simplex is the set of the points of the standard
simplex with a vanishing coordinate. -/
theorem AbstractSimplicialComplex.stdRealization_simplexBoundaryB (n : ℕ) :
    (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization =
      {x : Fin (n + 2) → ℝ | x ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ j, x j = 0} := by
  ext x
  simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, closedFace,
    mem_faces_simplexBoundary]
  constructor
  · rintro ⟨s, ⟨-, hs⟩, hx, h0⟩
    obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
      by_contra h
      push Not at h
      exact hs (eq_univ_of_forall h)
    exact ⟨hx, j, h0 j hj⟩
  · rintro ⟨hx, j, hj⟩
    refine ⟨univ.erase j, ⟨?_, fun h => ?_⟩, hx, fun i hi => ?_⟩
    · rw [← card_pos, card_erase_univ]
      omega
    · exact notMem_erase j univ (by rw [h]; exact mem_univ j)
    · have : i = j := by
        by_contra hij
        exact hi (mem_erase.2 ⟨hij, mem_univ i⟩)
      rw [this, hj]

/-- A complex on the vertices `0, …, m` whose realisation is homeomorphic to the unit sphere of
`ℝ³`, in which `{0, 1, m}` is a face contained in no larger face and the vertex `0` is joined to
every vertex. -/
structure SphereFan (m : ℕ) where
  /-- The complex. -/
  complex : AbstractSimplicialComplex (Fin (m + 1))
  /-- The homeomorphism from its realisation onto the sphere. -/
  homeo : complex.stdRealization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- There are at least three vertices. -/
  two_le : 2 ≤ m
  /-- The set `{0, 1, m}` is a face. -/
  mem : {0, 1, Fin.last m} ∈ complex.faces
  /-- No larger face contains `{0, 1, m}`. -/
  maximal : ∀ s ∈ complex.faces, {0, 1, Fin.last m} ⊆ s → s = {0, 1, Fin.last m}
  /-- The vertex `0` is joined to every vertex. -/
  adj : ∀ w, {0, w} ∈ complex.faces

namespace SphereFan

variable {m : ℕ}

/-- The vertices `0`, `1` and `m` are distinct when `2 ≤ m`. -/
theorem ne_of_two_le (h2 : 2 ≤ m) :
    (0 : Fin (m + 1)) ≠ 1 ∧ (0 : Fin (m + 1)) ≠ Fin.last m ∧ (1 : Fin (m + 1)) ≠ Fin.last m := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Ne, Fin.ext_iff]
    simp only [Fin.val_zero, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Ne, Fin.ext_iff]
    simp only [Fin.val_zero, Fin.val_last]
    omega
  · rw [Ne, Fin.ext_iff]
    simp only [Fin.val_one', Fin.val_last]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The face `{0, 1, m}` has three vertices. -/
theorem card_face (F : SphereFan m) : ({0, 1, Fin.last m} : Finset (Fin (m + 1))).card = 3 := by
  obtain ⟨h01, h0, h1⟩ := ne_of_two_le F.two_le
  rw [card_insert_of_notMem (by simp [h01, h0]), card_insert_of_notMem (by simp [h1]),
    card_singleton]

/-- The boundary of the tetrahedron: four vertices, and every triangle is a maximal face. -/
noncomputable def base : SphereFan 3 where
  complex := AbstractSimplicialComplex.simplexBoundaryB 2
  homeo := (Homeomorph.setCongr (AbstractSimplicialComplex.stdRealization_simplexBoundaryB 2)).trans
    (Classical.choice (SimplexBall.nonempty_homeomorph_sphere 2))
  two_le := by norm_num
  mem := by
    rw [AbstractSimplicialComplex.mem_faces_simplexBoundary]
    decide
  maximal := by
    have key : ∀ s : Finset (Fin 4), s.Nonempty ∧ s ≠ univ → {0, 1, Fin.last 3} ⊆ s →
        s = {0, 1, Fin.last 3} := by decide
    exact fun s hs => key s (AbstractSimplicialComplex.mem_faces_simplexBoundary.1 hs)
  adj := by
    have key : ∀ w : Fin 4, ({0, w} : Finset (Fin 4)).Nonempty ∧ ({0, w} : Finset (Fin 4)) ≠ univ :=
      by decide
    exact fun w => AbstractSimplicialComplex.mem_faces_simplexBoundary.2 (key w)

/-- The vertex `1` among `m + 2` vertices is the vertex `1` among the first `m + 1`. -/
theorem castSucc_one_of_two_le (h2 : 2 ≤ m) :
    Fin.castSucc (1 : Fin (m + 1)) = (1 : Fin (m + 1 + 1)) := by
  rw [Fin.ext_iff]
  simp only [Fin.val_one', Fin.val_castSucc]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The set `{0, 1, m + 1}` is the new vertex `m + 1` added to the old set `{0, 1}`. -/
theorem face_succ (h2 : 2 ≤ m) :
    ({0, 1, Fin.last (m + 1)} : Finset (Fin (m + 1 + 1))) =
      insert (Fin.last (m + 1)) (({0, 1} : Finset (Fin (m + 1))).map Fin.castSuccEmb) := by
  rw [map_insert, map_singleton, Fin.castSuccEmb_apply, Fin.castSuccEmb_apply,
    Fin.castSucc_zero, castSucc_one_of_two_le h2]
  ext j
  simp only [mem_insert, mem_singleton]
  tauto

/-- The subdivision of the face `{0, 1, m}`: the new vertex `m + 1` is joined to `0` and `1`,
and `{0, 1, m + 1}` is a maximal face of the new complex. -/
noncomputable def step (F : SphereFan m) : SphereFan (m + 1) where
  complex := F.complex.stellar {0, 1, Fin.last m} F.mem (by rw [F.card_face]; norm_num)
  homeo := (F.complex.stellarHomeomorph _ F.mem (by rw [F.card_face]; norm_num) F.maximal).trans
    F.homeo
  two_le := Nat.le_succ_of_le F.two_le
  mem := by
    obtain ⟨h01, h0, h1⟩ := ne_of_two_le F.two_le
    refine AbstractSimplicialComplex.mem_stellar.2 (Or.inr ⟨{0, 1}, ⟨?_, fun h => ?_⟩,
      face_succ F.two_le⟩)
    · simp [insert_subset_iff]
    · have := h (show Fin.last m ∈ ({0, 1, Fin.last m} : Finset (Fin (m + 1))) by simp)
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact h0 h.symm
      · exact h1 h.symm
  maximal := by
    intro s hs hsub
    obtain ⟨h01, h0, h1⟩ := ne_of_two_le F.two_le
    have hlast : Fin.last (m + 1) ∈ s := hsub (by simp)
    rcases AbstractSimplicialComplex.mem_stellar.1 hs with ⟨t, -, -, rfl⟩ | ⟨t, ht, rfl⟩
    · obtain ⟨i, -, hi⟩ := mem_map.1 hlast
      exact absurd hi (Fin.castSucc_ne_last i)
    · have hmem : ∀ i : Fin (m + 1), i.castSucc ∈ ({0, 1, Fin.last (m + 1)} :
          Finset (Fin (m + 1 + 1))) → i ∈ t := by
        intro i hi
        rcases mem_insert.1 (hsub hi) with h | h
        · exact absurd h (Fin.castSucc_ne_last i)
        · obtain ⟨i', hi', h⟩ := mem_map.1 h
          rwa [← Fin.castSuccEmb.injective h]
      have h0t : (0 : Fin (m + 1)) ∈ t := hmem 0 (by simp)
      have h1t : (1 : Fin (m + 1)) ∈ t :=
        hmem 1 (by rw [castSucc_one_of_two_le F.two_le]; simp)
      have hsub' : ({0, 1} : Finset (Fin (m + 1))) ⊆ t := by
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact h0t
        · rw [mem_singleton.1 hi]
          exact h1t
      have hcard : t.card < 3 := by
        rw [← F.card_face]
        exact card_lt_card ht
      have h2 : ({0, 1} : Finset (Fin (m + 1))).card = 2 := card_pair h01
      have ht' : ({0, 1} : Finset (Fin (m + 1))) = t :=
        eq_of_subset_of_card_le hsub' (by omega)
      rw [face_succ F.two_le, ht']
  adj := by
    intro w
    refine Fin.lastCases ?_ (fun v => ?_) w
    · obtain ⟨h01, h0, h1⟩ := ne_of_two_le F.two_le
      refine AbstractSimplicialComplex.mem_stellar.2 (Or.inr ⟨{0}, ⟨?_, fun h => ?_⟩, ?_⟩)
      · simp
      · have := h (show (1 : Fin (m + 1)) ∈ ({0, 1, Fin.last m} : Finset (Fin (m + 1))) by simp)
        exact h01 (mem_singleton.1 this).symm
      · rw [map_singleton, Fin.castSuccEmb_apply, Fin.castSucc_zero, pair_comm]
    · refine AbstractSimplicialComplex.mem_stellar.2 (Or.inl ⟨{0, v}, F.adj v, fun h => ?_, ?_⟩)
      · have h3 := card_le_card h
        rw [F.card_face] at h3
        have := card_le_two (a := (0 : Fin (m + 1))) (b := v)
        omega
      · rw [map_insert, map_singleton, Fin.castSuccEmb_apply, Fin.castSuccEmb_apply,
          Fin.castSucc_zero]

end SphereFan

/-- A complex on `N + 4` vertices whose realisation is homeomorphic to the sphere, in which the
vertex `0` is joined to every vertex: the boundary of the tetrahedron, subdivided `N` times. -/
noncomputable def sphereFan : (N : ℕ) → SphereFan (N + 3)
  | 0 => SphereFan.base
  | N + 1 => (sphereFan N).step

/-- For every `n ≥ 4` the unit sphere of `ℝ³` has a triangulation with `n` vertices in which
one vertex is joined to every vertex. -/
theorem exists_triangulation_sphere_fan (n : ℕ) (hn : 4 ≤ n) :
    ∃ T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      T.numVertices = n ∧ ∃ v : Fin T.numVertices, ∀ w, {v, w} ∈ T.complex.faces := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  exact ⟨.ofHomeomorph (sphereFan N).complex (sphereFan N).homeo, rfl, 0, (sphereFan N).adj⟩
