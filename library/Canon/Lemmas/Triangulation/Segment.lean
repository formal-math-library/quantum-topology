/-
The triangulation of the cylinder over a point by one edge, and flat colourings of
triangulations with at most two vertices.
-/
import Canon.FiniteGauge.StateSum
import Canon.Lemmas.Triangulation.Point

/-!
# The segment over a point

The cylinder over the one-point space is an interval.  It is triangulated by one edge, whose
first vertex lies at the height `0` and whose second vertex lies at the height `1`.  This is the
smallest triangulated cylinder, over the triangulation of a point by one vertex.

* `TriangulationB.segment`: the triangulation of `PUnit × [0, 1]` by one edge.
* `TriangulationB.segment.snd_toSingular_of_forall_eq_zero`,
  `TriangulationB.segment.snd_toSingular_of_forall_eq_one`: the heights of its two vertices.
* `TriangulationB.FlatColouring.subsingleton_of_numVertices_le_one`,
  `TriangulationB.FlatColouring.natCard_of_numVertices_eq_two`: a triangulation with one vertex has
  one flat colouring, and a triangulation with two vertices and an edge has one for each element
  of the group.
-/

universe u

open AbstractSimplicialComplex

namespace TriangulationB

/-- The homeomorphism from the standard `1`-simplex onto the cylinder over a point: the point
with barycentric coordinates `(1 - t, t)` goes to the height `t`. -/
noncomputable def segmentHomeomorph :
    (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization ≃ₜ PUnit.{u + 1} × unitInterval where
  toFun w := (PUnit.unit, ⟨w.1 1,
    ((⊤ : AbstractSimplicialComplex (Fin 2)).realization_subset_stdSimplex w.2).1 1, by
      have h := ((⊤ : AbstractSimplicialComplex (Fin 2)).realization_subset_stdSimplex w.2)
      have h2 := h.2
      rw [Fin.sum_univ_two] at h2
      linarith [h.1 0]⟩)
  invFun q := ⟨![1 - (q.2 : ℝ), q.2], Set.mem_iUnion₂.2 ⟨Finset.univ, Finset.univ_nonempty,
    ⟨fun i => by
      fin_cases i
      · exact sub_nonneg.2 q.2.2.2
      · exact q.2.2.1, by
      rw [Fin.sum_univ_two]
      simp⟩, fun i hi => absurd (Finset.mem_univ i) hi⟩⟩
  left_inv w := by
    have h := ((⊤ : AbstractSimplicialComplex (Fin 2)).realization_subset_stdSimplex w.2).2
    rw [Fin.sum_univ_two] at h
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · change 1 - w.1 1 = w.1 0
      linarith
    · rfl
  right_inv q := Prod.ext rfl (Subtype.ext rfl)
  continuous_toFun := by
    refine Continuous.prodMk continuous_const (Continuous.subtype_mk ?_ _)
    exact (continuous_apply 1).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_snd)
    · exact continuous_subtype_val.comp continuous_snd

/-- The triangulation of the cylinder over a point by one edge: two vertices, at the heights `0`
and `1`, and the edge joining them. -/
noncomputable abbrev segment : TriangulationB (PUnit.{u + 1} × unitInterval) :=
  TriangulationB.ofHomeomorph (⊤ : AbstractSimplicialComplex (Fin 2)) segmentHomeomorph

namespace segment

/-- Every nonempty set of vertices of the segment is a simplex. -/
theorem mem_faces {s : Finset (Fin 2)} (hs : s.Nonempty) : s ∈ segment.{u}.faces :=
  hs

/-- The height of a point of a simplex of the segment is its barycentric coordinate at the
second vertex. -/
theorem snd_toSingular {d : ℕ} (Δ : segment.{u}.Simplex d) (p : stdSimplex ℝ (Fin (d + 1))) :
    ((Δ.toSingular p).2 : ℝ) = (stdSimplex.map Δ.vertex p : Fin 2 → ℝ) 1 :=
  rfl

/-- A simplex of the segment all of whose vertices are the first vertex lies at the height
`0`. -/
theorem snd_toSingular_of_forall_eq_zero {d : ℕ} (Δ : segment.{u}.Simplex d)
    (h : ∀ i, Δ.vertex i = 0) (p : stdSimplex ℝ (Fin (d + 1))) : (Δ.toSingular p).2 = 0 := by
  apply Subtype.ext
  rw [snd_toSingular, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_filter, h i] at hi
  exact absurd hi.2 (by decide)

/-- A simplex of the segment all of whose vertices are the second vertex lies at the height
`1`. -/
theorem snd_toSingular_of_forall_eq_one {d : ℕ} (Δ : segment.{u}.Simplex d)
    (h : ∀ i, Δ.vertex i = 1) (p : stdSimplex ℝ (Fin (d + 1))) : (Δ.toSingular p).2 = 1 := by
  apply Subtype.ext
  rw [snd_toSingular, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have : (Finset.univ.filter fun i => (Δ.vertex i : Fin 2) = 1) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => h i
  rw [this]
  exact p.2.2

end segment

section Small

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- A triangulation has no simplex with more vertices than it has. -/
theorem isEmpty_simplex_of_numVertices_lt {T : TriangulationB X} {d : ℕ}
    (h : T.numVertices < d + 1) : IsEmpty (T.Simplex d) :=
  ⟨fun s => absurd ((s.2.2.symm.trans_le (Finset.card_le_univ s.1)).trans_eq
    (Fintype.card_fin _)) (not_le.2 h)⟩

/-- A triangulation with `d + 1` vertices has at most one simplex of dimension `d`. -/
theorem subsingleton_simplex_of_numVertices_eq {T : TriangulationB X} {d : ℕ}
    (h : T.numVertices = d + 1) : Subsingleton (T.Simplex d) :=
  ⟨fun s s' => Subtype.ext ((Finset.eq_univ_of_card s.1
    (s.2.2.trans (h.symm.trans (Fintype.card_fin _).symm))).trans
      (Finset.eq_univ_of_card s'.1
        (s'.2.2.trans (h.symm.trans (Fintype.card_fin _).symm))).symm)⟩

/-- A triangulation with at most one vertex has at most one flat colouring: it has no edge. -/
theorem FlatColouring.subsingleton_of_numVertices_le_one {T : TriangulationB X}
    (h : T.numVertices ≤ 1) : Subsingleton (T.FlatColouring G) :=
  ⟨fun _ _ => Subtype.ext (funext fun t =>
    (isEmpty_simplex_of_numVertices_lt (Nat.lt_succ_of_le h)).elim t)⟩

/-- A triangulation with two vertices and an edge has one flat colouring for each element of
the group, the colour of the edge. -/
theorem FlatColouring.natCard_of_numVertices_eq_two {T : TriangulationB X}
    (h : T.numVertices = 2) (Δ : T.Simplex 1) : Nat.card (T.FlatColouring G) = Nat.card G := by
  have h1 : Subsingleton (T.Simplex 1) := subsingleton_simplex_of_numVertices_eq h
  have h2 : IsEmpty (T.Simplex 2) := isEmpty_simplex_of_numVertices_lt (by omega)
  let φ : T.FlatColouring G ≃ G :=
    ⟨fun c => c.1 Δ, fun x => ⟨fun _ => x, fun s => h2.elim s⟩,
      fun c => Subtype.ext (funext fun t => congrArg c.1 (Subsingleton.elim Δ t)), fun _ => rfl⟩
  exact Nat.card_congr φ

end Small

section Edge

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- A simplex of dimension `1` is the pair of its two vertices. -/
theorem Simplex.coe_eq_pair (Δ : T.Simplex 1) : Δ.1 = {Δ.vertex 0, Δ.vertex 1} := by
  have h := Finset.map_orderEmbOfFin_univ Δ.1 Δ.2.2
  have h2 : (Finset.univ : Finset (Fin (1 + 1))) = {0, 1} := rfl
  rw [h2, Finset.map_insert, Finset.map_singleton] at h
  exact h.symm

/-- Removing the first vertex of an edge leaves its second vertex. -/
theorem Simplex.erase_vertex_zero (Δ : T.Simplex 1) : Δ.1.erase (Δ.vertex 0) = {Δ.vertex 1} := by
  have hne : Δ.vertex 0 ≠ Δ.vertex 1 := (Δ.vertex.strictMono (by decide : (0 : Fin 2) < 1)).ne
  conv_lhs => rw [Δ.coe_eq_pair]
  exact Finset.erase_insert (Finset.notMem_singleton.2 hne)

/-- Removing the second vertex of an edge leaves its first vertex. -/
theorem Simplex.erase_vertex_one (Δ : T.Simplex 1) : Δ.1.erase (Δ.vertex 1) = {Δ.vertex 0} := by
  have hne : Δ.vertex 1 ≠ Δ.vertex 0 := (Δ.vertex.strictMono (by decide : (0 : Fin 2) < 1)).ne'
  conv_lhs => rw [Δ.coe_eq_pair, Finset.pair_comm]
  exact Finset.erase_insert (Finset.notMem_singleton.2 hne)

/-- The coefficient of a vertex `t` in the boundary of `x` times an edge: `x` if `t` is the
second vertex of the edge, `-x` if it is the first. -/
theorem Simplex.sum_boundary_edge (Δ : T.Simplex 1) (x : ℤ) (t : Finset (Fin T.numVertices)) :
    ∑ i : Fin 2, (if Δ.1.erase (Δ.vertex i) = t then (-1) ^ (i : ℕ) * x else 0) =
      (if {Δ.vertex 1} = t then x else 0) - (if {Δ.vertex 0} = t then x else 0) := by
  rw [Fin.sum_univ_two, Δ.erase_vertex_zero, Δ.erase_vertex_one]
  by_cases h1 : {Δ.vertex 1} = t <;> by_cases h0 : {Δ.vertex 0} = t <;> simp [h0, h1]

end Edge

namespace segment

/-- The edge of the segment. -/
noncomputable def edge : segment.{u}.Simplex 1 :=
  ⟨Finset.univ, Finset.univ_nonempty, rfl⟩

/-- The edge is the only simplex of dimension `1` of the segment. -/
theorem eq_edge (Δ : segment.{u}.Simplex 1) : Δ = edge.{u} :=
  (subsingleton_simplex_of_numVertices_eq rfl).elim _ _

/-- The vertices of the edge of the segment are its two vertices, in their order. -/
theorem vertex_edge (i : Fin 2) : edge.{u}.vertex i = i :=
  (congrFun (Finset.orderEmbOfFin_unique edge.{u}.2.2 (f := id) (fun _ => Finset.mem_univ _)
    strictMono_id) i).symm

/-- The boundary of a chain of the segment: the coefficient of a vertex `t` in the boundary of
`f edge` times the edge is `f edge` if `t` is the second vertex and `-f edge` if it is the
first. -/
theorem finsum_boundary (f : segment.{u}.Simplex 1 → ℤ) (t : Finset (Fin 2)) :
    ∑ᶠ s : segment.{u}.Simplex 1, ∑ i : Fin 2,
      (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * f s else 0) =
      (if ({1} : Finset (Fin 2)) = t then f edge.{u} else 0) -
        (if ({0} : Finset (Fin 2)) = t then f edge.{u} else 0) := by
  have : Unique (segment.{u}.Simplex 1) := ⟨⟨edge.{u}⟩, eq_edge.{u}⟩
  rw [finsum_unique, eq_edge.{u} default, Simplex.sum_boundary_edge, vertex_edge, vertex_edge]

end segment

namespace punit

/-- The vertex of the triangulation of a point, as a simplex of dimension `0`. -/
noncomputable def vertexSimplex : punit.{u}.Simplex 0 :=
  ⟨Finset.univ, Finset.univ_nonempty, rfl⟩

/-- The vertex is the only simplex of dimension `0` of the triangulation of a point. -/
theorem eq_vertexSimplex (s : punit.{u}.Simplex 0) : s = vertexSimplex.{u} :=
  (subsingleton_simplex_of_numVertices_eq rfl).elim _ _

/-- A sum over the simplices of dimension `0` of the triangulation of a point has one term. -/
theorem finsum_simplex_zero (F : punit.{u}.Simplex 0 → ℤ) :
    ∑ᶠ s, F s = F vertexSimplex.{u} := by
  have : Unique (punit.{u}.Simplex 0) := ⟨⟨vertexSimplex.{u}⟩, eq_vertexSimplex.{u}⟩
  exact (finsum_unique F).trans (congrArg F (eq_vertexSimplex _))

/-- Every vertex of a simplex of the triangulation of a point is its one vertex. -/
theorem vertex_eq_zero {d : ℕ} (s : punit.{u}.Simplex d) (i : Fin (d + 1)) :
    s.vertex i = (0 : Fin 1) :=
  Fin.ext (Nat.lt_one_iff.1 (s.vertex i).isLt)

/-- The orientation of the triangulation of a point in dimension `0` with a given sign of the
point: in dimension `0` there is no condition. -/
def orientationZero (σ : ℤˣ) : punit.{u}.Orientation 0 where
  sign _ := σ
  boundary_eq_zero t ht := by
    refine finsum_eq_zero_of_forall_eq_zero fun s => Finset.sum_eq_zero fun i _ => if_neg ?_
    intro h
    have h1 : (s.1.erase (s.vertex i)).card = 0 := by
      rw [Finset.card_erase_of_mem
        (show s.vertex i ∈ s.1 from Finset.orderEmbOfFin_mem s.1 s.2.2 i), s.2.2]
    rw [h, Finset.card_eq_zero] at h1
    exact (punit.nonempty_of_mem t ht).ne_empty h1

end punit

end TriangulationB
