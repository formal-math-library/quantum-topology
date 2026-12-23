/-
The cells of the CW structure of a triangulated space, and their barycentres.
-/
import Canon.Lemmas.Triangulation.HomologyVanishing

/-!
# The cells of a triangulated space and their barycentres

For the CW structure `TriangulationB.cwComplex` of a triangulated space, the closed cells are the
closed simplices, the structure is finite, and the barycentre of every simplex lies in its open
cell.

## Main definitions

* `TriangulationB.barycentreCoord T s hs`, `TriangulationB.barycentre T s hs`: the barycentre of
  the simplex `s` of the triangulation `T`, with barycentric coordinates `1 / card s` on `s`, as
  a point of the realisation and as a point of the triangulated space.
-/

universe u

open Set Metric Topology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X}

variable (T) in
/-- The CW structure of a triangulated space is finite. -/
theorem finite_cwComplex :
    letI := T.cwComplex
    Topology.RelCWComplex.Finite (univ : Set X) :=
  letI := T.cwComplex
  { eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨T.numVertices, fun n hn =>
      ⟨fun s => absurd s.down.succ_le_numVertices (by omega)⟩⟩
    finite_cell := fun n => (inferInstance : Finite (ULift.{u} (T.Simplex n))) }

/-- The closed cells of the CW structure of a triangulated space are the closed simplices. -/
theorem closedCell_cwComplex {n : ℕ} (s : T.Simplex n) :
    letI := T.cwComplex
    Topology.RelCWComplex.closedCell (C := (univ : Set X)) (D := ∅) n (ULift.up s) =
      T.simplex s.1 := by
  show s.cellFun '' closedBall 0 1 = _
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, -⟩ := s.cellFun_eq hy
    rw [hx]
    exact ⟨_, AbstractSimplicialComplex.map_mem_closedFace s.vertex
      (Finset.orderEmbOfFin_mem _ _) x, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := s.mem_range_toSingular hy
    obtain ⟨z, hz, hzx⟩ := s.exists_cellFun_eq x
    exact ⟨z, hz, hzx.trans hx⟩

/-- A point of a simplex all of whose barycentric coordinates are positive lies in the open cell
of the simplex. -/
theorem Simplex.toSingular_mem_openCell {n : ℕ} (s : T.Simplex n)
    {x : stdSimplex ℝ (Fin (n + 1))} (hx : ∀ i, 0 < x i) :
    letI := T.cwComplex
    s.toSingular x ∈
      Topology.RelCWComplex.openCell (C := (univ : Set X)) (D := ∅) n (ULift.up s) := by
  obtain ⟨z, hz, hzx⟩ := s.exists_cellFun_eq x
  obtain ⟨x', hx', hball, -⟩ := s.cellFun_eq hz
  obtain rfl : x' = x := s.isEmbedding_toSingular.injective (hx'.symm.trans hzx)
  exact ⟨z, hball.2 hx, hzx⟩

/-- The point with barycentric coordinates `1 / card s` at the vertices of the simplex `s` and
`0` elsewhere lies on the closed face spanned by `s`. -/
theorem barycentre_mem_closedFace {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) :
    (fun i => if i ∈ s then ((s.card : ℝ))⁻¹ else 0) ∈
      AbstractSimplicialComplex.closedFace s := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => if_neg hi⟩
  · show 0 ≤ (if i ∈ s then ((s.card : ℝ))⁻¹ else 0)
    split_ifs
    · exact inv_nonneg.2 (Nat.cast_nonneg _)
    · exact le_rfl
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_pos.2 hs).ne')

variable (T) in
/-- The barycentre of the simplex `s` of a triangulation, as a point of the realisation: its
barycentric coordinates are `1 / card s` at the vertices of `s` and `0` elsewhere. -/
noncomputable def barycentreCoord (s : Finset (Fin T.numVertices)) (hs : s ∈ T.faces) :
    T.complex.stdRealization :=
  ⟨fun i => if i ∈ s then ((s.card : ℝ))⁻¹ else 0,
    mem_biUnion hs (barycentre_mem_closedFace (T.nonempty_of_mem s hs))⟩

variable (T) in
/-- The barycentre of the simplex `s` of a triangulation, as a point of the triangulated
space. -/
noncomputable def barycentre (s : Finset (Fin T.numVertices)) (hs : s ∈ T.faces) : X :=
  T.toHomeomorph (T.barycentreCoord s hs)

/-- The barycentre of a simplex is the image under its singular simplex of the barycentre of the
standard simplex. -/
theorem Simplex.toSingular_barycenter {n : ℕ} (s : T.Simplex n) :
    s.toSingular stdSimplex.barycenter = T.barycentre s.1 s.2.1 := by
  classical
  show T.toHomeomorph _ = T.toHomeomorph _
  congr 1
  apply Subtype.ext
  funext i
  show (stdSimplex.map s.vertex stdSimplex.barycenter : Fin T.numVertices → ℝ) i =
    if i ∈ s.1 then ((s.1.card : ℝ))⁻¹ else 0
  split_ifs with hi
  · obtain ⟨j, rfl⟩ : ∃ j, s.vertex j = i := by
      have := (Finset.range_orderEmbOfFin s.1 s.2.2) ▸ (Finset.mem_coe.2 hi)
      exact this
    rw [s.map_vertex_apply, s.2.2]
    show ((Fintype.card (Fin (n + 1)) : ℝ))⁻¹ = _
    rw [Fintype.card_fin]
  · exact (AbstractSimplicialComplex.map_mem_closedFace s.vertex
      (Finset.orderEmbOfFin_mem _ _) _).2 i hi

/-- The barycentre of a simplex lies in the open cell of the simplex. -/
theorem Simplex.barycentre_mem_openCell {n : ℕ} (s : T.Simplex n) :
    letI := T.cwComplex
    T.barycentre s.1 s.2.1 ∈
      Topology.RelCWComplex.openCell (C := (univ : Set X)) (D := ∅) n (ULift.up s) := by
  rw [← s.toSingular_barycenter]
  refine s.toSingular_mem_openCell fun i => ?_
  show 0 < ((Fintype.card (Fin (n + 1)) : ℝ))⁻¹
  exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

/-- A simplex of a triangulation whose closed simplex lies in the closed simplex spanned by a set
of vertices has its vertices in this set. -/
theorem subset_of_simplex_subset {s s' : Finset (Fin T.numVertices)} (hs : s ∈ T.faces)
    (h : T.simplex s ⊆ T.simplex s') : s ⊆ s' := by
  intro i hi
  obtain ⟨y, hy, hyb⟩ := h ⟨T.barycentreCoord s hs,
    barycentre_mem_closedFace (T.nonempty_of_mem s hs), rfl⟩
  obtain rfl : y = T.barycentreCoord s hs := T.toHomeomorph.injective hyb
  by_contra hi'
  have h0 : (if i ∈ s then ((s.card : ℝ))⁻¹ else 0) = 0 := hy.2 i hi'
  rw [if_pos hi] at h0
  exact (inv_ne_zero (Nat.cast_ne_zero.2
    (Finset.card_pos.2 (T.nonempty_of_mem s hs)).ne')) h0

/-- Two simplices of a triangulation with the same closed simplex are equal. -/
theorem eq_of_simplex_eq {s s' : Finset (Fin T.numVertices)} (hs : s ∈ T.faces)
    (hs' : s' ∈ T.faces) (h : T.simplex s = T.simplex s') : s = s' :=
  Finset.Subset.antisymm (subset_of_simplex_subset hs h.subset)
    (subset_of_simplex_subset hs' h.superset)

end TriangulationB
