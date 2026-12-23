/-
Lifted vertices near the points of the universal covering of a triangulated space.
-/
import Canon.Lemmas.Triangulation.UniversalChains.Lifted
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The lifted vertex near a point of the universal covering

A point of a triangulated space has a nearest vertex, one with the largest coordinate; it lies in
the open star of that vertex, and the closed star is star-shaped about it. A point of the
universal covering, given by a class of paths from the base point, gets as label the nearest
vertex with the class of loops that runs along the path, straight to the vertex and back along
the chosen path. Two points joined by a short path get labels that follow an edge.

* `TriangulationB.nearVertex`: a vertex with the largest coordinate.
* `TriangulationB.homotopic_of_mem_closedStar`: paths in a closed star with the same ends are
  homotopic.
* `TriangulationB.pathLabel`: the lifted vertex near a point of the universal covering.
* `TriangulationB.pathLabel_trans`: the labels at the ends of a short path follow an edge.
-/

open AbstractSimplicialComplex Set

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The barycentric coordinates of a point of a triangulated space. -/
noncomputable def coords (x : X) : Fin T.numVertices → ℝ :=
  (T.toHomeomorph.symm x : Fin T.numVertices → ℝ)

/-- The barycentric coordinates are continuous. -/
theorem continuous_coords : Continuous T.coords :=
  continuous_subtype_val.comp T.toHomeomorph.symm.continuous

/-- The coordinates lie in the standard simplex. -/
theorem coords_mem_stdSimplex (x : X) : T.coords x ∈ stdSimplex ℝ (Fin T.numVertices) :=
  T.complex.realization_subset_stdSimplex (T.toHomeomorph.symm x).2

/-- The coordinates of a vertex. -/
theorem coords_vertex (v : Fin T.numVertices) : T.coords (T.vertex v) = Pi.single v 1 := by
  rw [coords, vertex, T.toHomeomorph.symm_apply_apply, coe_vertex]

/-- A vertex at which the coordinate of a point is largest exists. -/
theorem exists_coords_le (x : X) : ∃ a, ∀ l, T.coords x l ≤ T.coords x a := by
  have : Nonempty X := ⟨x⟩
  have := T.nonempty_fin_numVertices
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (T.coords x) Finset.univ_nonempty
  exact ⟨a, fun l => ha l (Finset.mem_univ l)⟩

/-- A nearest vertex to a point: one with the largest coordinate. -/
noncomputable def nearVertex (x : X) : Fin T.numVertices := (T.exists_coords_le x).choose

/-- The coordinate at a nearest vertex is at least the reciprocal of the number of vertices. -/
theorem inv_numVertices_le_coords_nearVertex (x : X) :
    (T.numVertices : ℝ)⁻¹ ≤ T.coords x (T.nearVertex x) := by
  have hpos : (0 : ℝ) < T.numVertices := by
    exact_mod_cast Fin.pos (T.nearVertex x)
  have h : ∑ l, T.coords x l ≤ ∑ _l : Fin T.numVertices, T.coords x (T.nearVertex x) :=
    Finset.sum_le_sum fun l _ => (T.exists_coords_le x).choose_spec l
  rw [(T.coords_mem_stdSimplex x).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [inv_eq_one_div, div_le_iff₀' hpos]
  exact h

/-- The coordinate at a nearest vertex is positive. -/
theorem coords_nearVertex_pos (x : X) : 0 < T.coords x (T.nearVertex x) :=
  lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast Fin.pos (T.nearVertex x)))
    (T.inv_numVertices_le_coords_nearVertex x)

/-- The nearest vertex to a vertex is itself. -/
theorem nearVertex_vertex (v : Fin T.numVertices) : T.nearVertex (T.vertex v) = v := by
  by_contra h
  have := T.coords_nearVertex_pos (T.vertex v)
  rw [coords_vertex, Pi.single_eq_of_ne h] at this
  exact lt_irrefl _ this

/-- The closed star of a vertex, in barycentric coordinates. -/
def closedStar (v : Fin T.numVertices) : Set (Fin T.numVertices → ℝ) :=
  ⋃ s ∈ {s : Finset (Fin T.numVertices) | s ∈ T.complex.faces ∧ v ∈ s}, closedFace s

/-- The closed star lies in the realisation. -/
theorem closedStar_subset (v : Fin T.numVertices) : T.closedStar v ⊆ T.complex.stdRealization :=
  iUnion₂_subset fun _ hs => closedFace_subset_realization _ hs.1

/-- The closed star is star-shaped about its vertex. -/
theorem starConvex_closedStar (v : Fin T.numVertices) :
    StarConvex ℝ (Pi.single v 1) (T.closedStar v) :=
  starConvex_iUnion fun s => starConvex_iUnion fun hs =>
    (convex_closedFace s).starConvex (single_mem_closedFace hs.2)

/-- A point with a positive coordinate at `v` lies in the closed star of `v`, and so does the
segment from it to any other vertex with a positive coordinate at it. -/
theorem lineMap_mem_closedStar {x : X} {v b : Fin T.numVertices} (hv : 0 < T.coords x v)
    (hb : 0 < T.coords x b) (t : unitInterval) :
    (1 - (t : ℝ)) • T.coords x + (t : ℝ) • Pi.single b 1 ∈ T.closedStar v := by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  exact mem_iUnion₂.2 ⟨s, ⟨hs, mem_of_mem_closedFace_of_ne_zero hxs hv.ne'⟩,
    lineMap_single_mem_closedFace hxs hb.ne' t⟩

/-- A point with a positive coordinate at `v` lies in the closed star of `v`. -/
theorem coords_mem_closedStar {x : X} {v : Fin T.numVertices} (hv : 0 < T.coords x v) :
    T.coords x ∈ T.closedStar v := by
  simpa using T.lineMap_mem_closedStar hv hv 0

/-- Two paths in the closed star of a vertex with the same ends are homotopic. -/
theorem homotopic_of_mem_closedStar {x y : X} (q q' : Path x y) (v : Fin T.numVertices)
    (h : ∀ t, T.coords (q t) ∈ T.closedStar v) (h' : ∀ t, T.coords (q' t) ∈ T.closedStar v) :
    q.Homotopic q' := by
  have hne : (T.closedStar v).Nonempty := ⟨_, h 0⟩
  have : ContractibleSpace (T.closedStar v) :=
    (T.starConvex_closedStar v).contractibleSpace hne
  have hx : T.coords x ∈ T.closedStar v := by simpa using h 0
  have hy : T.coords y ∈ T.closedStar v := by simpa using h 1
  let P : ∀ (q : Path x y), (∀ t, T.coords (q t) ∈ T.closedStar v) →
      Path (⟨T.coords x, hx⟩ : T.closedStar v) ⟨T.coords y, hy⟩ := fun q hq =>
    { toFun := fun t => ⟨T.coords (q t), hq t⟩
      continuous_toFun := (T.continuous_coords.comp q.continuous).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let φ : C(T.closedStar v, X) :=
    ⟨fun c => T.toHomeomorph ⟨c, T.closedStar_subset v c.2⟩,
      T.toHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hφ : ∀ (z : X) (hz : T.coords z ∈ T.closedStar v), φ ⟨T.coords z, hz⟩ = z := fun z _ =>
    T.toHomeomorph.apply_symm_apply z
  have key := ((SimplyConnectedSpace.paths_homotopic (P q h) (P q' h')).map φ).pathCast
    (hφ x hx).symm (hφ y hy).symm
  refine (congrArg₂ Path.Homotopic ?_ ?_).mp key <;>
    exact Path.ext (funext fun t => hφ _ _)

/-- The segment from a point to a vertex at which its coordinate is positive. -/
noncomputable def toVertex (x : X) (v : Fin T.numVertices) (h : 0 < T.coords x v) :
    Path x (T.vertex v) :=
  ((T.complex.linePath (T.toHomeomorph.symm x) (T.complex.vertex v)
    (T.complex.lineMap_vertex_mem_realization h)).map T.toHomeomorph.continuous).cast
    (T.toHomeomorph.apply_symm_apply x).symm rfl

/-- The coordinates along the segment to a vertex. -/
theorem coords_toVertex (x : X) (v : Fin T.numVertices) (h : 0 < T.coords x v) (t : unitInterval) :
    T.coords (T.toVertex x v h t) = (1 - (t : ℝ)) • T.coords x + (t : ℝ) • Pi.single v 1 := by
  change ((T.toHomeomorph.symm (T.toHomeomorph _) : T.complex.stdRealization) :
    Fin T.numVertices → ℝ) = _
  rw [T.toHomeomorph.symm_apply_apply]
  exact (linePath_apply _ _ _ _ t).trans (by rw [coe_vertex]; rfl)

/-- Along a short path the segments to the vertices at its ends agree with the edge between
these vertices. -/
theorem toVertex_trans_edgePath {x y : X} (q : Path x y) {a b : Fin T.numVertices}
    (hq : ∀ t, 0 < T.coords (q t) a) (hb : 0 < T.coords y b) (hab : {a, b} ∈ T.complex.faces) :
    (Path.Homotopic.Quotient.mk (T.toVertex x a (by simpa using hq 0))).trans
        (Path.Homotopic.Quotient.mk (T.edgePath hab)) =
      (Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk (T.toVertex y b hb)) := by
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq]
  refine T.homotopic_of_mem_closedStar _ _ a (fun t => ?_) fun t => ?_
  · rw [Path.trans_apply]
    split_ifs
    · rw [coords_toVertex]
      exact T.lineMap_mem_closedStar (by simpa using hq 0) (by simpa using hq 0) _
    · refine mem_iUnion₂.2 ⟨{a, b}, ⟨hab, Finset.mem_insert_self a {b}⟩, ?_⟩
      change ((T.toHomeomorph.symm (T.toHomeomorph _) : T.complex.stdRealization) :
        Fin T.numVertices → ℝ) ∈ _
      rw [T.toHomeomorph.symm_apply_apply]
      exact T.linePath_vertex_mem_closedFace _ (Finset.mem_insert_self a {b})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) _
  · rw [Path.trans_apply]
    split_ifs
    · exact T.coords_mem_closedStar (hq _)
    · rw [coords_toVertex]
      exact T.lineMap_mem_closedStar (by simpa using hq 1) hb _

variable {x₀ : X} (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- The lifted vertex near the point of the universal covering given by a class of paths from
the base point. -/
noncomputable def pathLabel {x : X} (a : Path.Homotopic.Quotient x₀ x) :
    Fin T.numVertices × FundamentalGroup X x₀ :=
  (T.nearVertex x, FundamentalGroup.fromPath
    ((a.trans (Path.Homotopic.Quotient.mk (T.toVertex x _ (T.coords_nearVertex_pos x)))).trans
      (γ (T.vertex (T.nearVertex x))).symm))

/-- The label of a lifted vertex is that vertex. -/
theorem pathLabel_vertex (v : Fin T.numVertices) (g : FundamentalGroup X x₀) :
    T.pathLabel γ ((FundamentalGroup.toPath g).trans (γ (T.vertex v))) = (v, g) := by
  have h := T.nearVertex_vertex v
  refine Prod.ext h ?_
  have hmk : ∀ (b : Fin T.numVertices) (_ : b = v) (hb : 0 < T.coords (T.vertex v) b),
      (Path.Homotopic.Quotient.mk (T.toVertex (T.vertex v) b hb)).trans
        (γ (T.vertex b)).symm = (γ (T.vertex v)).symm := by
    rintro b rfl hb
    rw [show T.toVertex (T.vertex b) b hb = Path.refl _ from Path.ext (funext fun t => ?_),
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
    refine T.toHomeomorph.symm.injective (Subtype.ext ?_)
    change T.coords (T.toVertex (T.vertex b) b hb t) = T.coords (T.vertex b)
    rw [coords_toVertex, coords_vertex, ← add_smul, sub_add_cancel, one_smul]
  simp only [pathLabel, Path.Homotopic.Quotient.trans_assoc, hmk _ h]
  rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- The labels at the ends of a short path follow an edge. -/
theorem pathLabel_trans {x y : X} (a : Path.Homotopic.Quotient x₀ x) (q : Path x y)
    (hq : ∀ t, 0 < T.coords (q t) (T.nearVertex x)) :
    (T.pathLabel γ (a.trans (Path.Homotopic.Quotient.mk q))).2 =
      T.edgeLoop γ (T.nearVertex x) (T.nearVertex y) * (T.pathLabel γ a).2 := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm y).2
  have hab : {T.nearVertex x, T.nearVertex y} ∈ T.complex.faces :=
    T.pair_mem_faces hs (mem_of_mem_closedFace_of_ne_zero hys (by simpa [coords] using (hq 1).ne'))
      (mem_of_mem_closedFace_of_ne_zero hys (T.coords_nearVertex_pos y).ne')
  rw [edgeLoop, dif_pos hab]
  simp only [pathLabel, FundamentalGroup.mul_def]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (γ _).symm (γ _), Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (T.toVertex x (T.nearVertex x) _)),
    T.toVertex_trans_edgePath q hq (T.coords_nearVertex_pos y) hab,
    Path.Homotopic.Quotient.trans_assoc]

end TriangulationB
