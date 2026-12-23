import Canon.Lemmas.NormalSurfaces.Knottedness.StartTable
import Canon.NormalSurfaces.Knottedness.Proofs.StageComplex
import Canon.Other.Proofs.Lemmas.Manifold.ListedTetrahedra.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra

/-!
# Oriented lists of the tetrahedra of a listed triangulation

When a triangulation is written by the faces of different lists of four increasing numbers, the
lists, reordered by orientations, are the tetrahedra of the triangulation, each once, up to the
numbering of the vertices that occur.

## Main results

* `NormalSurfaces.Knottedness.exists_isListing_oriented`.
-/

namespace NormalSurfaces.Knottedness

open Canon StageList

variable {ts : List (List ℕ)}

/-- An oriented list has the numbers of its list. -/
theorem exists_vertices_oriented_iff (h4 : ∀ t ∈ ts, t.length = 4) (v : List ℕ)
    (i : Fin (oriented ts v).length) (u : ℕ) :
    (∃ a, vertices (oriented ts v) i a = u) ↔ u ∈ ts.getD i [] := by
  have hi : (i : ℕ) < ts.length := by simpa [oriented] using i.isLt
  have hmem : ts.getD i [] ∈ ts := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  obtain ⟨p, q, r, s, hl⟩ : ∃ p q r s, ts.getD i [] = [p, q, r, s] :=
    List.length_eq_four.1 (h4 _ hmem)
  have ho : (oriented ts v).getD i [] = if v.getD i 0 = 0 then [p, q, r, s] else [q, p, r, s] := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    simp only [oriented, List.getElem_map, List.getElem_range, vertexAt, hl]
    rfl
  have hv : ∀ a : Fin 4, vertices (oriented ts v) i a =
      (if v.getD i 0 = 0 then [p, q, r, s] else [q, p, r, s]).getD a 0 := fun a => by
    simp only [vertices, vertexAt, ho]
  simp only [hv, hl, Fin.exists_fin_succ, Fin.exists_fin_zero, List.mem_cons, List.not_mem_nil]
  split <;> simp [eq_comm, or_left_comm, or_comm]

/-- **The oriented lists of a triangulation written by its tetrahedra list them**, once each, up
to the numbering of the vertices that occur. -/
theorem exists_isListing_oriented {M : Type*} [TopologicalSpace M] (T : Triangulation M) {K : ℕ}
    (hT : T.IsListedBy (compactFaceList K ts)) (hts : ∀ t ∈ ts, t.Pairwise (· < ·))
    (hK : ∀ t ∈ ts, ∀ u ∈ t, u < K) (h4 : ∀ t ∈ ts, t.length = 4) (hnd : ts.Nodup)
    (v : List ℕ) :
    ∃ w : Fin (oriented ts v).length → Fin 4 → Fin T.numVertices,
      IsListing w T.tetraComplex ∧ ∀ i a j b,
        w i a = w j b ↔ vertices (oriented ts v) i a = vertices (oriented ts v) j b := by
  obtain ⟨hn, hl⟩ := hT
  set U := usedNumbers K ts
  have hmemU : ∀ t ∈ ts, ∀ u ∈ t, u ∈ U := fun t ht u hu =>
    mem_usedNumbers.2 ⟨hK t ht u hu, t, ht, hu⟩
  have hlt : ∀ i : Fin (oriented ts v).length, (i : ℕ) < ts.length := fun i => by
    simpa [oriented] using i.isLt
  have hget : ∀ i : Fin (oriented ts v).length, ts.getD i [] ∈ ts := fun i => by
    rw [List.getD_eq_getElem _ _ (hlt i)]
    exact List.getElem_mem _
  have hx : ∀ i a, vertices (oriented ts v) i a ∈ U := fun i a =>
    hmemU _ (hget i) _ ((exists_vertices_oriented_iff h4 v i _).1 ⟨a, rfl⟩)
  let w : Fin (oriented ts v).length → Fin 4 → Fin T.numVertices := fun i a =>
    ⟨U.idxOf (vertices (oriented ts v) i a),
      (List.idxOf_lt_length_iff.2 (hx i a)).trans_eq hn⟩
  have hw : ∀ i a j b,
      w i a = w j b ↔ vertices (oriented ts v) i a = vertices (oriented ts v) j b :=
    fun i a j b => Fin.ext_iff.trans (List.idxOf_inj (hx i a))
  have himage : ∀ i (z : Fin T.numVertices),
      z ∈ Finset.univ.image (w i) ↔ (z : ℕ) ∈ (ts.getD i []).map U.idxOf := fun i z => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_map,
      ← exists_vertices_oriented_iff h4 v i, exists_exists_eq_and, Fin.ext_iff, w]
  refine ⟨w, ⟨fun i j e => ?_, Finset.ext fun s => ?_⟩, hw⟩
  · have key : ∀ i j, Finset.univ.image (w i) = Finset.univ.image (w j) →
        ∀ u ∈ ts.getD i [], u ∈ ts.getD j [] := fun i j e u hu => by
      obtain ⟨a, rfl⟩ := (exists_vertices_oriented_iff h4 v i u).2 hu
      have ha : w i a ∈ Finset.univ.image (w j) :=
        e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 ha
      exact (exists_vertices_oriented_iff h4 v j _).1 ⟨b, (hw _ _ _ _).1 hb⟩
    have he := eq_of_pairwise_lt_of_mem_iff (hts _ (hget i)) (hts _ (hget j))
      fun u => ⟨key i j e u, key j i e.symm u⟩
    rw [List.getD_eq_getElem _ _ (hlt i), List.getD_eq_getElem _ _ (hlt j),
      hnd.getElem_inj_iff] at he
    exact Fin.ext he
  · rw [T.mem_tets]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hcard : ∀ (t : List ℕ) (s : Finset (Fin T.numVertices)),
        s.sort.map Fin.val = t → s.card = t.length := fun t s e => by
      rw [← e, List.length_map, Finset.length_sort]
    constructor
    · rintro ⟨hs, h₄⟩
      obtain ⟨l', hl', e⟩ := List.mem_map.1 ((hl _).2 ⟨s, hs, rfl⟩)
      obtain ⟨t, ht, hsub⟩ := List.mem_flatMap.1 (List.mem_filter.1 hl').1
      have hlen : l'.length = t.length := by
        rw [h4 t ht, ← h₄, hcard _ s e.symm, List.length_map]
      obtain rfl := (List.mem_sublists.1 hsub).eq_of_length hlen
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ht
      refine ⟨⟨k, by simpa [oriented] using hk⟩, Finset.ext fun z => ?_⟩
      rw [himage, List.getD_eq_getElem _ _ hk, e, List.mem_map_of_injective Fin.val_injective,
        Finset.mem_sort]
    · rintro ⟨i, rfl⟩
      obtain ⟨s, hs, e⟩ := (hl _).1 (List.mem_map.2 ⟨ts.getD i [], List.mem_filter.2
        ⟨List.mem_flatMap.2 ⟨_, hget i, List.mem_sublists.2 (List.Sublist.refl _)⟩, by
          rw [Bool.not_eq_true', ← Bool.not_eq_true, List.isEmpty_iff]
          exact fun e0 => absurd (h4 _ (hget i)) (by rw [e0]; simp)⟩, rfl⟩)
      obtain rfl : Finset.univ.image (w i) = s := Finset.ext fun z => by
        rw [himage, ← e, List.mem_map_of_injective Fin.val_injective, Finset.mem_sort]
      exact ⟨hs, by rw [hcard _ _ e, List.length_map, h4 _ (hget i)]⟩

end NormalSurfaces.Knottedness
