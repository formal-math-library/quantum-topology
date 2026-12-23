import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Count

/-!
# Open faces and edge stars of an ideal triangulation

Each face is cut into three sectors by the segments from its barycentre to its vertices. The open
faces, together with the star of each edge, which is the open edge with the sectors along it, form
an open cover of the surface less the marked points; two stars are disjoint and a star meets an
open face in the sectors along its edge.
-/

noncomputable section

open scoped Topology
open Set

namespace Canon

/-- The open sector of the standard triangle along its `k`-th side: the points whose coordinate at
the opposite vertex is the strictly smallest one. -/
def stdTriangleSector (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z ∈ stdTriangleInterior ∧ stdTriangleCoord (k + 2) z < stdTriangleCoord k z ∧
    stdTriangleCoord (k + 2) z < stdTriangleCoord (k + 1) z}

/-- The closed sector of the standard triangle along its `k`-th side. -/
def stdTriangleClosedSector (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z ∈ stdTriangle ∧ stdTriangleCoord (k + 2) z ≤ stdTriangleCoord k z ∧
    stdTriangleCoord (k + 2) z ≤ stdTriangleCoord (k + 1) z}

/-- A point of the open triangle lies in the triangle. -/
lemma stdTriangleInterior_subset : stdTriangleInterior ⊆ stdTriangle := fun _ hz =>
  ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

/-- A point of an open side lies in the triangle. -/
lemma stdTriangleSide_subset (k : Fin 3) : stdTriangleSide k ⊆ stdTriangle := fun z hz => by
  rw [← sidePath_image] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  exact sidePath_mem_stdTriangle k (Ioo_subset_Icc_self hs)

/-- An open sector lies in the closed one. -/
lemma stdTriangleSector_subset_closedSector (k : Fin 3) :
    stdTriangleSector k ⊆ stdTriangleClosedSector k := fun _ hz =>
  ⟨stdTriangleInterior_subset hz.1, hz.2.1.le, hz.2.2.le⟩

/-- A closed sector is compact. -/
lemma isCompact_stdTriangleClosedSector (k : Fin 3) : IsCompact (stdTriangleClosedSector k) :=
  isCompact_stdTriangle.inter_right
    ((isClosed_le (continuous_stdTriangleCoord _) (continuous_stdTriangleCoord _)).inter
      (isClosed_le (continuous_stdTriangleCoord _) (continuous_stdTriangleCoord _)))

/-- The three closed sectors cover the triangle. -/
lemma exists_mem_stdTriangleClosedSector {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle) :
    ∃ k, z ∈ stdTriangleClosedSector k := by
  obtain ⟨n, -, hn⟩ := Finset.exists_min_image Finset.univ (fun j => stdTriangleCoord j z)
    Finset.univ_nonempty
  have e : ∀ j : Fin 3, j + 1 + 2 = j := by decide
  refine ⟨n + 1, hz, ?_, ?_⟩ <;> rw [e] <;> exact hn _ (Finset.mem_univ _)

/-- Two different open sectors are disjoint, and an open sector avoids the other closed ones. -/
lemma stdTriangleSector_inj {j k : Fin 3} {z : EuclideanSpace ℝ (Fin 2)}
    (hj : z ∈ stdTriangleSector j) (hk : z ∈ stdTriangleClosedSector k) : j = k := by
  obtain ⟨-, a, b⟩ := hj
  obtain ⟨-, c, d⟩ := hk
  fin_cases j <;> fin_cases k <;> simp [Fin.add_def] at * <;> linarith

/-- A point of the open triangle in one closed sector only lies in the open sector. -/
lemma mem_stdTriangleSector_of_unique {k : Fin 3} {z : EuclideanSpace ℝ (Fin 2)}
    (hi : z ∈ stdTriangleInterior) (hk : z ∈ stdTriangleClosedSector k)
    (hu : ∀ j, z ∈ stdTriangleClosedSector j → j = k) : z ∈ stdTriangleSector k := by
  obtain ⟨hz, a, b⟩ := hk
  have e : ∀ j : Fin 3, j + 1 + 2 = j ∧ j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 1 + 1 = j + 2 ∧
      j + 2 + 1 = j ∧ j + 2 + 2 = j + 1 := by decide
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e k
  refine ⟨hi, a.lt_of_ne fun h => e₂ (hu (k + 1) ⟨hz, ?_, ?_⟩),
    b.lt_of_ne fun h => e₃ (hu (k + 2) ⟨hz, ?_, ?_⟩)⟩
  · rw [e₁]; linarith
  · rw [e₁, e₄]; linarith
  · rw [e₆]; linarith
  · rw [e₆, e₅]; linarith

/-- An open side meets only the closed sector along it. -/
lemma eq_of_mem_side_of_mem_closedSector {j k : Fin 3} {z : EuclideanSpace ℝ (Fin 2)}
    (hj : z ∈ stdTriangleSide j) (hk : z ∈ stdTriangleClosedSector k) : j = k := by
  rw [← sidePath_image] at hj
  obtain ⟨s, ⟨hs₀, hs₁⟩, rfl⟩ := hj
  obtain ⟨-, a, b⟩ := hk
  simp only [stdTriangleCoord_sidePath] at a b
  fin_cases j <;> fin_cases k <;> simp [Fin.add_def] at * <;> linarith

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The sectors of the faces along an edge, with the open edge: the star of the edge. -/
def edgeStar (i : Fin T.numEdges) : Set S.carrier :=
  (T.edge i).inner ∪
    ⋃ (p : Fin T.numFaces × Fin 3) (_ : T.side p.1 p.2 = i), T.face p.1 '' stdTriangleSector p.2

/-- The image of the open face. -/
def openFace (f : Fin T.numFaces) : Set S.carrier := T.face f '' stdTriangleInterior

/-- A point of the open triangle is the only point of any triangle with its image. -/
lemma eq_of_face_eq_interior {f g : Fin T.numFaces} {z w : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ stdTriangle) (hw : w ∈ stdTriangleInterior) (h : T.face f z = T.face g w) :
    f = g ∧ z = w := by
  rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨k, rfl⟩
  · have hfg : f = g := by_contra fun hne =>
      disjoint_left.1 (T.face_disjoint hne) ⟨z, hi, rfl⟩ ⟨w, hw, h.symm⟩
    subst hfg
    exact ⟨rfl, T.face_injOn f hi hw h⟩
  · exact (disjoint_left.1 (T.edge_face_disjoint _ g) ((T.face_side f k).mapsTo hk)
      ⟨w, hw, h.symm⟩).elim
  · exact (T.notMem_marked g w hw (h ▸ T.face_vertex_mem_marked f k)).elim

/-- A point of the triangle sent into an open edge lies on a side along this edge. -/
lemma exists_side_of_face_mem_inner {f : Fin T.numFaces} {z : EuclideanSpace ℝ (Fin 2)}
    {i : Fin T.numEdges} (hz : z ∈ stdTriangle) (h : T.face f z ∈ (T.edge i).inner) :
    ∃ k, z ∈ stdTriangleSide k ∧ T.side f k = i := by
  rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨k, rfl⟩
  · exact (disjoint_left.1 (T.edge_face_disjoint i f) h ⟨z, hi, rfl⟩).elim
  · refine ⟨k, hk, by_contra fun hne => ?_⟩
    exact disjoint_left.1 (T.edge_disjoint hne) ((T.face_side f k).mapsTo hk) h
  · obtain ⟨t, ht, e⟩ := h
    exact ((T.edge i).notMem_marked t ht (e ▸ T.face_vertex_mem_marked f k)).elim

/-- Every edge is a side of some face. -/
lemma exists_side_eq (i : Fin T.numEdges) :
    ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = i := by
  rcases (T.edge i).isInterior_or_isBoundary with h | h
  · exact nonempty_of_ncard_ne_zero (s := {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = i})
      (by rw [T.ncard_interior i h]; omega)
  · exact nonempty_of_ncard_ne_zero (s := {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = i})
      (by rw [T.ncard_boundary i h]; omega)

/-- The points outside the union of the images of all triangles are marked, and every other point
is in an open face or on an open edge. -/
lemma mem_marked_or_exists_face (x : S.carrier) :
    x ∈ S.marked ∨ ∃ f, ∃ z ∈ stdTriangle, T.face f z = x := by
  rcases T.cover x with h | ⟨i, h⟩ | ⟨f, z, hz, rfl⟩
  · exact .inl h
  · obtain ⟨⟨f, k⟩, hp⟩ := T.exists_side_eq i
    obtain ⟨z, hz, rfl⟩ := (T.face_side f k).surjOn (hp ▸ h)
    exact .inr ⟨f, z, stdTriangleSide_subset k hz, rfl⟩
  · exact .inr ⟨f, z, stdTriangleInterior_subset hz, rfl⟩

/-- An open face is open. -/
lemma isOpen_openFace (f : Fin T.numFaces) : IsOpen (T.openFace f) := by
  classical
  let C : Set S.carrier := (S.marked : Set S.carrier) ∪ (⋃ i, (T.edge i).image) ∪
    ⋃ (g) (_ : g ≠ f), T.face g '' stdTriangle
  have hC : IsClosed C := by
    refine ((S.marked.finite_toSet.isClosed).union (isClosed_iUnion_of_finite fun i => ?_)).union
      (isClosed_iUnion_of_finite fun g => isClosed_iUnion_of_finite fun _ => ?_)
    · exact (isCompact_Icc.image_of_continuousOn (T.edge i).continuousOn).isClosed
    · exact (isCompact_stdTriangle.image_of_continuousOn (T.face_continuousOn g)).isClosed
  convert hC.isOpen_compl using 1
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩ ((h | h) | h)
    · exact T.notMem_marked f w hw h
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      · exact T.notMem_marked f w hw (e ▸ (T.edge i).zero_mem)
      · exact T.notMem_marked f w hw (e ▸ (T.edge i).one_mem)
      · exact disjoint_left.1 (T.edge_face_disjoint i f) ⟨t, ht', e⟩ ⟨w, hw, rfl⟩
    · simp only [mem_iUnion] at h
      obtain ⟨g, hg, z, hz, e⟩ := h
      exact hg (T.eq_of_face_eq_interior hz hw e).1
  · intro hx
    simp only [C, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hx
    obtain ⟨⟨hm, he⟩, hf⟩ := hx
    rcases T.cover x with h | ⟨i, t, ht, e⟩ | ⟨g, w, hw, e⟩
    · exact (hm h).elim
    · exact (he i ⟨t, Ioo_subset_Icc_self ht, e⟩).elim
    · obtain rfl : g = f := by_contra fun hg => hf g hg ⟨w, stdTriangleInterior_subset hw, e⟩
      exact ⟨w, hw, e⟩

/-- The star of an edge is open. -/
lemma isOpen_edgeStar (i : Fin T.numEdges) : IsOpen (T.edgeStar i) := by
  classical
  let R : Fin T.numFaces → Fin 3 → Set S.carrier := fun f k =>
    if T.side f k = i then
      T.face f '' ⋃ (j) (_ : j ≠ k), stdTriangleClosedSector k ∩ stdTriangleClosedSector j
    else T.face f '' stdTriangleClosedSector k
  let C : Set S.carrier := (S.marked : Set S.carrier) ∪ ⋃ (f) (k), R f k
  have hC : IsClosed C := by
    refine (S.marked.finite_toSet.isClosed).union (isClosed_iUnion_of_finite fun f =>
      isClosed_iUnion_of_finite fun k => ?_)
    simp only [R]
    split_ifs
    · refine (IsCompact.image_of_continuousOn ?_ ((T.face_continuousOn f).mono ?_)).isClosed
      · exact isCompact_iUnion fun j => isCompact_iUnion fun _ =>
          (isCompact_stdTriangleClosedSector k).inter (isCompact_stdTriangleClosedSector j)
      · exact iUnion₂_subset fun j _ z hz => hz.1.1
    · exact ((isCompact_stdTriangleClosedSector k).image_of_continuousOn
        ((T.face_continuousOn f).mono fun z hz => hz.1)).isClosed
  convert hC.isOpen_compl using 1
  ext x
  simp only [edgeStar, C, mem_union, mem_compl_iff, mem_iUnion, not_or, not_exists, R]
  constructor
  · rintro (hx | ⟨⟨f, k⟩, hp, w, hw, rfl⟩)
    · refine ⟨?_, fun g j h => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := hx
        exact (T.edge i).notMem_marked t ht
      · split_ifs at h with hg <;> obtain ⟨z, hz, rfl⟩ := h
        · simp only [mem_iUnion] at hz
          obtain ⟨l, hl, hz, hz'⟩ := hz
          obtain ⟨n, hn, -⟩ := T.exists_side_of_face_mem_inner hz.1 hx
          exact hl ((eq_of_mem_side_of_mem_closedSector hn hz').symm.trans
            (eq_of_mem_side_of_mem_closedSector hn hz))
        · obtain ⟨n, hn, hn'⟩ := T.exists_side_of_face_mem_inner hz.1 hx
          exact hg (eq_of_mem_side_of_mem_closedSector hn hz ▸ hn')
    · refine ⟨T.notMem_marked f w hw.1, fun g j h => ?_⟩
      split_ifs at h with hg <;> obtain ⟨z, hz, e⟩ := h
      · simp only [mem_iUnion] at hz
        obtain ⟨l, hl, hz, hz'⟩ := hz
        obtain ⟨rfl, rfl⟩ := T.eq_of_face_eq_interior hz.1 hw.1 e
        exact hl ((stdTriangleSector_inj hw hz').symm.trans (stdTriangleSector_inj hw hz))
      · obtain ⟨rfl, rfl⟩ := T.eq_of_face_eq_interior hz.1 hw.1 e
        exact hg (stdTriangleSector_inj hw hz ▸ hp)
  · rintro ⟨hm, hx⟩
    obtain ⟨f, z, hz, rfl⟩ := (T.mem_marked_or_exists_face x).resolve_left hm
    obtain ⟨k, hk⟩ := exists_mem_stdTriangleClosedSector hz
    have hki : T.side f k = i := by_contra fun hne =>
      hx f k (by rw [if_neg hne]; exact mem_image_of_mem _ hk)
    rcases mem_stdTriangle_cases hz with hi | ⟨n, hn⟩ | ⟨n, rfl⟩
    · refine .inr ⟨(f, k), hki, z, mem_stdTriangleSector_of_unique hi hk fun j hj => ?_, rfl⟩
      by_contra hne
      refine hx f k ?_
      rw [if_pos hki]
      exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨j, hne, hk, hj⟩)
    · exact .inl (hki ▸ eq_of_mem_side_of_mem_closedSector hn hk ▸ (T.face_side f n).mapsTo hn)
    · exact (hm (T.face_vertex_mem_marked f n)).elim

/-- The image of an open sector is open. -/
lemma isOpen_face_image_sector (f : Fin T.numFaces) (k : Fin 3) :
    IsOpen (T.face f '' stdTriangleSector k) := by
  classical
  let C : Set S.carrier :=
    ⋃ (j) (_ : j ≠ k), T.face f '' stdTriangleClosedSector j
  have hC : IsClosed C := isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
    ((isCompact_stdTriangleClosedSector j).image_of_continuousOn
      ((T.face_continuousOn f).mono fun z hz => hz.1)).isClosed
  convert (T.isOpen_openFace f).inter hC.isOpen_compl using 1
  ext x
  simp only [openFace, C, mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, hz.1, rfl⟩, fun j hj => ?_⟩
    rintro ⟨w, hw, e⟩
    obtain ⟨-, rfl⟩ := T.eq_of_face_eq_interior hw.1 hz.1 e
    exact hj (stdTriangleSector_inj hz hw).symm
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    have hu : ∀ j, z ∈ stdTriangleClosedSector j → j = k := fun j hj =>
      by_contra fun hne => h j hne ⟨z, hj, rfl⟩
    obtain ⟨n, hn⟩ := exists_mem_stdTriangleClosedSector (stdTriangleInterior_subset hz)
    exact ⟨z, mem_stdTriangleSector_of_unique hz (hu n hn ▸ hn) hu, rfl⟩

/-- A star meets an open face in the sectors along its edge. -/
lemma exists_sector_of_mem_edgeStar {i : Fin T.numEdges} {f : Fin T.numFaces} {x : S.carrier}
    (hi : x ∈ T.edgeStar i) (hf : x ∈ T.openFace f) :
    ∃ k, T.side f k = i ∧ x ∈ T.face f '' stdTriangleSector k := by
  obtain ⟨z, hz, rfl⟩ := hf
  simp only [edgeStar, mem_union, mem_iUnion] at hi
  rcases hi with hi | ⟨⟨g, k⟩, hp, w, hw, e⟩
  · exact (disjoint_left.1 (T.edge_face_disjoint i f) hi ⟨z, hz, rfl⟩).elim
  · obtain ⟨rfl, rfl⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hw.1) hz e
    exact ⟨k, hp, w, hw, rfl⟩

/-- The stars of two different edges are disjoint. -/
lemma edgeStar_disjoint {i j : Fin T.numEdges} (h : i ≠ j) :
    Disjoint (T.edgeStar i) (T.edgeStar j) := by
  refine disjoint_left.2 fun x hi hj => ?_
  simp only [edgeStar, mem_union, mem_iUnion] at hi
  rcases hi with hi | ⟨⟨f, k⟩, hp, hx⟩
  · simp only [edgeStar, mem_union, mem_iUnion] at hj
    rcases hj with hj | ⟨⟨f, k⟩, -, w, hw, rfl⟩
    · exact disjoint_left.1 (T.edge_disjoint h) hi hj
    · exact disjoint_left.1 (T.edge_face_disjoint i f) hi ⟨w, hw.1, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨l, hl, z, hz, e⟩ := T.exists_sector_of_mem_edgeStar hj ⟨w, hw.1, rfl⟩
    obtain ⟨-, rfl⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hz.1) hw.1 e
    exact h (hp.symm.trans
      (stdTriangleSector_inj hw (stdTriangleSector_subset_closedSector l hz) ▸ hl))

/-- The open faces and the stars cover the surface less the marked points. -/
lemma exists_mem_openFace_or_edgeStar {x : S.carrier} (hx : x ∉ S.marked) :
    (∃ f, x ∈ T.openFace f) ∨ ∃ i, x ∈ T.edgeStar i := by
  rcases T.cover x with h | ⟨i, h⟩ | ⟨f, h⟩
  exacts [(hx h).elim, .inr ⟨i, .inl h⟩, .inl ⟨f, h⟩]

end IdealTriangulation

end Canon

end
