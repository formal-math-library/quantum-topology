import Canon.Lemmas.Triangulation.SphereFan

/-!
# Triangulations of the sphere with a vertex joined to all vertices but one

The triangulations `sphereFan N` of the sphere have a vertex `0` joined to every vertex.
Subdividing once more, at a triangle away from `0`, gives triangulations with arbitrarily many
vertices in which the vertex `0` is joined to every vertex but the new one: the part of the
sphere within one edge of `0` is then everything but the open star of the new vertex, a disk.

## Main declarations

* `SphereFan.cornerComplex`: the complex `F.step` subdivided at its face `{1, m, m + 1}`.
* `SphereFan.cornerHomeo`: its realisation is homeomorphic to the sphere.
* `exists_triangulation_sphere_apex`: the triangulations of the sphere that it gives.
-/

open Finset

namespace SphereFan

variable {m : ℕ}

/-- The set `{1, m, m + 1}` is the new vertex `m + 1` added to the old set `{1, m}`. -/
theorem corner_succ (h2 : 2 ≤ m) :
    ({1, (Fin.last m).castSucc, Fin.last (m + 1)} : Finset (Fin (m + 1 + 1))) =
      insert (Fin.last (m + 1)) (({1, Fin.last m} : Finset (Fin (m + 1))).map Fin.castSuccEmb) := by
  rw [map_insert, map_singleton, Fin.castSuccEmb_apply, Fin.castSuccEmb_apply,
    castSucc_one_of_two_le h2]
  ext j
  simp only [mem_insert, mem_singleton]
  tauto

/-- The set `{1, m}` is a proper subset of `{0, 1, m}`. -/
theorem pair_ssubset_face (h2 : 2 ≤ m) :
    ({1, Fin.last m} : Finset (Fin (m + 1))) ⊂ {0, 1, Fin.last m} := by
  obtain ⟨h01, h0, h1⟩ := ne_of_two_le h2
  refine ⟨by simp, fun h => ?_⟩
  have := h (show (0 : Fin (m + 1)) ∈ ({0, 1, Fin.last m} : Finset (Fin (m + 1))) by simp)
  simp only [mem_insert, mem_singleton] at this
  rcases this with h | h
  · exact h01 h
  · exact h0 h

/-- The faces of the subdivided complex: the old faces that do not contain `{0, 1, m}`, and the
new vertex `m + 1` with a proper subset of `{0, 1, m}`. -/
theorem mem_step_faces (F : SphereFan m) {s : Finset (Fin (m + 1 + 1))} :
    s ∈ F.step.complex.faces ↔
      (∃ t ∈ F.complex.faces, ¬ {0, 1, Fin.last m} ⊆ t ∧ s = t.map Fin.castSuccEmb) ∨
        ∃ t : Finset (Fin (m + 1)), t ⊂ {0, 1, Fin.last m} ∧
          s = insert (Fin.last (m + 1)) (t.map Fin.castSuccEmb) :=
  Iff.rfl

/-- The set `{1, m, m + 1}` is a face of the subdivided complex. -/
theorem corner_mem (F : SphereFan m) :
    {1, (Fin.last m).castSucc, Fin.last (m + 1)} ∈ F.step.complex.faces :=
  F.mem_step_faces.2 (Or.inr ⟨{1, Fin.last m}, pair_ssubset_face F.two_le, corner_succ F.two_le⟩)

/-- The face `{1, m, m + 1}` has three vertices. -/
theorem card_corner (F : SphereFan m) :
    ({1, (Fin.last m).castSucc, Fin.last (m + 1)} : Finset (Fin (m + 1 + 1))).card = 3 := by
  obtain ⟨h01, h0, h1⟩ := ne_of_two_le F.two_le
  rw [corner_succ F.two_le, card_insert_of_notMem, card_map, card_pair h1]
  intro h
  obtain ⟨i, -, hi⟩ := mem_map.1 h
  exact Fin.castSucc_ne_last i hi

/-- No larger face of the subdivided complex contains `{1, m, m + 1}`. -/
theorem corner_maximal (F : SphereFan m) (s : Finset (Fin (m + 1 + 1)))
    (hs : s ∈ F.step.complex.faces)
    (hsub : {1, (Fin.last m).castSucc, Fin.last (m + 1)} ⊆ s) :
    s = {1, (Fin.last m).castSucc, Fin.last (m + 1)} := by
  obtain ⟨h01, h0, h1⟩ := ne_of_two_le F.two_le
  have hlast : Fin.last (m + 1) ∈ s := hsub (by simp)
  rcases F.mem_step_faces.1 hs with ⟨t, -, -, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨i, -, hi⟩ := mem_map.1 hlast
    exact absurd hi (Fin.castSucc_ne_last i)
  · have hmem : ∀ i : Fin (m + 1), i.castSucc ∈ ({1, (Fin.last m).castSucc, Fin.last (m + 1)} :
        Finset (Fin (m + 1 + 1))) → i ∈ t := by
      intro i hi
      rcases mem_insert.1 (hsub hi) with h | h
      · exact absurd h (Fin.castSucc_ne_last i)
      · obtain ⟨i', hi', h⟩ := mem_map.1 h
        rwa [← Fin.castSuccEmb.injective h]
    have h1t : (1 : Fin (m + 1)) ∈ t :=
      hmem 1 (by rw [castSucc_one_of_two_le F.two_le]; simp)
    have hmt : Fin.last m ∈ t := hmem (Fin.last m) (by simp)
    have hsub' : ({1, Fin.last m} : Finset (Fin (m + 1))) ⊆ t := by
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · exact h1t
      · rw [mem_singleton.1 hi]
        exact hmt
    have hcard : t.card < 3 := by
      rw [← F.card_face]
      exact card_lt_card ht
    have h2 : ({1, Fin.last m} : Finset (Fin (m + 1))).card = 2 := card_pair h1
    have ht' : ({1, Fin.last m} : Finset (Fin (m + 1))) = t :=
      eq_of_subset_of_card_le hsub' (by omega)
    rw [corner_succ F.two_le, ht']

/-- The subdivision of the face `{1, m, m + 1}` of the subdivided complex: a complex on `m + 3`
vertices in which the new vertex `m + 2` is joined to `1`, `m` and `m + 1` only. -/
noncomputable def cornerComplex (F : SphereFan m) :
    AbstractSimplicialComplex (Fin (m + 1 + 1 + 1)) :=
  F.step.complex.stellar _ F.corner_mem (by rw [F.card_corner]; norm_num)

/-- The realisation of the complex with the subdivided corner is homeomorphic to the sphere. -/
noncomputable def cornerHomeo (F : SphereFan m) :
    F.cornerComplex.stdRealization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (F.step.complex.stellarHomeomorph _ F.corner_mem (by rw [F.card_corner]; norm_num)
    F.corner_maximal).trans F.step.homeo

/-- The faces of the complex with the subdivided corner: the faces of the subdivided complex that
do not contain `{1, m, m + 1}`, and the new vertex `m + 2` with a proper subset of
`{1, m, m + 1}`. -/
theorem mem_cornerComplex_faces (F : SphereFan m) {s : Finset (Fin (m + 1 + 1 + 1))} :
    s ∈ F.cornerComplex.faces ↔
      (∃ t ∈ F.step.complex.faces, ¬ {1, (Fin.last m).castSucc, Fin.last (m + 1)} ⊆ t ∧
        s = t.map Fin.castSuccEmb) ∨
        ∃ t : Finset (Fin (m + 1 + 1)), t ⊂ {1, (Fin.last m).castSucc, Fin.last (m + 1)} ∧
          s = insert (Fin.last (m + 1 + 1)) (t.map Fin.castSuccEmb) :=
  Iff.rfl

/-- In the complex with the subdivided corner the vertex `0` is joined to every vertex but the
new one. -/
theorem pair_mem_cornerComplex (F : SphereFan m) (x : Fin (m + 1 + 1 + 1))
    (hx : x ≠ Fin.last (m + 1 + 1)) : {0, x} ∈ F.cornerComplex.faces := by
  obtain ⟨y, rfl⟩ := Fin.exists_castSucc_eq.2 hx
  refine F.mem_cornerComplex_faces.2 (Or.inl ⟨{0, y}, F.step.adj y, fun h => ?_, ?_⟩)
  · have h3 := card_le_card h
    rw [F.card_corner] at h3
    have := card_le_two (a := (0 : Fin (m + 1 + 1))) (b := y)
    omega
  · rw [map_insert, map_singleton, Fin.castSuccEmb_apply, Fin.castSuccEmb_apply,
      Fin.castSucc_zero]

/-- In the complex with the subdivided corner no face contains the vertex `0` and the new
vertex. -/
theorem zero_notMem_of_last_mem_cornerComplex (F : SphereFan m) {s : Finset (Fin (m + 1 + 1 + 1))}
    (hs : s ∈ F.cornerComplex.faces) (h0 : (0 : Fin (m + 1 + 1 + 1)) ∈ s) :
    Fin.last (m + 1 + 1) ∉ s := by
  intro hlast
  obtain ⟨h01, h0m, h1m⟩ := ne_of_two_le F.two_le
  rcases F.mem_cornerComplex_faces.1 hs with ⟨t, -, -, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨i, -, hi⟩ := mem_map.1 hlast
    exact Fin.castSucc_ne_last i hi
  · rcases mem_insert.1 h0 with h | h
    · exact (Fin.last_pos).ne h
    · obtain ⟨i, hi, h⟩ := mem_map.1 h
      have hi0 : i = 0 := Fin.castSucc_injective _ (by rwa [Fin.castSucc_zero])
      subst hi0
      have := ht.1 hi
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · rw [← castSucc_one_of_two_le F.two_le, ← Fin.castSucc_zero] at h
        exact h01 (Fin.castSucc_injective _ h)
      · rw [← Fin.castSucc_zero] at h
        exact h0m (Fin.castSucc_injective _ h)
      · exact (Fin.last_pos).ne h

end SphereFan

/-- For every `n` the unit sphere of `ℝ³` has a triangulation with at least `n` vertices in
which one vertex `v` is joined to every vertex but one, `w`, and lies in no face with `w`. -/
theorem exists_triangulation_sphere_apex (n : ℕ) :
    ∃ T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      n ≤ T.numVertices ∧ ∃ v w : Fin T.numVertices, (∀ x, x ≠ w → {v, x} ∈ T.complex.faces) ∧
        (∀ s ∈ T.complex.faces, v ∈ s → w ∉ s) ∧ ∃ u, u ≠ v ∧ u ≠ w := by
  refine ⟨.ofHomeomorph (sphereFan n).cornerComplex (sphereFan n).cornerHomeo, ?_, 0,
    Fin.last _, (sphereFan n).pair_mem_cornerComplex,
    fun s hs h0 => (sphereFan n).zero_notMem_of_last_mem_cornerComplex hs h0, 1, ?_, ?_⟩
  · show n ≤ n + 3 + 1 + 1 + 1
    omega
  · rw [Ne, Fin.ext_iff]
    simp
  · rw [Ne, Fin.ext_iff]
    simp
