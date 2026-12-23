/-
The vertices of the component of a vertex of a complex beyond a distance from it: when they are
joined to one another, a sphere with seven vertices in which they are not, and the disjoint
union of two triangulations.
-/
import Canon.Quantum.HamiltonianSchema
import Canon.Lemmas.Triangulation.FacetComplex
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.SimplexBoundary
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The vertices beyond a distance from a vertex

The part of a complex within `k` edges of a vertex `v` encloses no hole when the vertices of
the component of `v` farther than `k` edges from `v` span a connected graph. This file proves
that they do when one of them is joined to all the others, in particular on the boundary of
the tetrahedron, gives a triangulation of the sphere with seven vertices in which they do not,
and treats the disjoint union of two triangulations, where no path of edges leads from the
vertices of the first to those of the second.

## Main declarations

* `Quantum.preconnected_induce_of_forall_adj_left`: a set of vertices of a graph with a vertex
  joined to all the others spans a connected graph.
* `Quantum.preconnected_induce_reachable_beyond_iff`: in a connected complex the condition of
  being joined to `v` can be left out.
* `Quantum.preconnected_induce_skeleton_beyond_zero`: the vertices of a complex other than `v`
  span a connected graph when one of them is joined to every vertex.
* `Quantum.sevenVertexSphere`: the boundary of the tetrahedron with three triangles subdivided.
* `Quantum.not_preconnected_induce_sevenVertexSphere_zero`: the two vertices farther than one
  edge from the vertex `0` are not joined.
* `Quantum.preconnected_induce_sevenVertexSphere_five`: the three vertices farther than one
  edge from the vertex `5` are joined.
* `Quantum.mem_range_castAdd_of_reachable_sum`: in a disjoint union of two triangulations a
  path of edges from a vertex of the first ends at a vertex of the first.
* `Quantum.adj_sum_castAdd`: an edge of the first triangulation is an edge of the union.
* `Quantum.not_preconnected_induce_sum_beyond_zero`: the vertices of the union other than a
  vertex are not joined to one another.
* `Quantum.simplex_sum_map_castAdd`: a simplex of the first triangulation is a simplex of the
  union, in the first of the two spaces.
* `Quantum.exists_isOpen_image_inl_subset`: an open subset of the first of two spaces is an
  open subset of their disjoint union, up to a homeomorphism.
-/

universe u

namespace Quantum

section Graphs

variable {V : Type*} {G : SimpleGraph V}

/-- A set of vertices of a graph one of which is joined to all the others spans a connected
graph. -/
theorem preconnected_induce_of_forall_adj_left {s : Set V} {a : V} (has : a ∈ s)
    (h : ∀ w ∈ s, w ≠ a → G.Adj a w) : (G.induce s).Preconnected := by
  have key : ∀ x : s, (G.induce s).Reachable ⟨a, has⟩ x := fun x => by
    by_cases hx : (x : V) = a
    · rw [show x = ⟨a, has⟩ from Subtype.ext hx]
    · exact SimpleGraph.Adj.reachable (show G.Adj a x from h x x.2 hx)
  exact fun x y => (key x).symm.trans (key y)

/-- Every set of vertices of a graph in which any two distinct vertices are joined spans a
connected graph. -/
theorem preconnected_induce_of_forall_adj (h : ∀ x y : V, x ≠ y → G.Adj x y) (s : Set V) :
    (G.induce s).Preconnected := fun x y => by
  by_cases hxy : x = y
  · rw [hxy]
  · exact SimpleGraph.Adj.reachable
      (show G.Adj x y from h x y fun e => hxy (Subtype.ext e))

/-- A set of vertices of a graph any two of which are joined by an edge spans a connected
graph. -/
theorem preconnected_induce_of_forall_mem_adj {s : Set V}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y) : (G.induce s).Preconnected := fun x y => by
  by_cases hxy : x = y
  · rw [hxy]
  · exact SimpleGraph.Adj.reachable
      (show G.Adj x y from h x x.2 y y.2 fun e => hxy (Subtype.ext e))

/-- A vertex of a set of vertices that is joined to no vertex of the set is joined to none of
them by a path through the set. -/
theorem eq_of_reachable_induce_of_forall_not_adj {s : Set V} {a : V}
    (h : ∀ w ∈ s, ¬ G.Adj a w) {x y : s} (hxy : (G.induce s).Reachable x y) (hx : (x : V) = a) :
    (y : V) = a := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact hx
  | @cons u w _ hadj _ _ =>
    have h1 : G.Adj (u : V) (w : V) := hadj
    rw [hx] at h1
    exact absurd h1 (h w w.2)

/-- A set of vertices of a graph that contains every neighbour of each of its vertices contains
every vertex that a path joins to one of its vertices. -/
theorem mem_of_reachable_of_forall_adj {s : Set V} (h : ∀ a b, G.Adj a b → a ∈ s → b ∈ s)
    {x y : V} (hxy : G.Reachable x y) (hx : x ∈ s) : y ∈ s := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih (h _ _ hadj hx)

end Graphs

section Skeleton

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}

/-- In a complex whose vertices are all joined to one another by paths of edges, the vertices
joined to `v` and farther than `k` edges from it are the vertices farther than `k` edges from
it: the condition of being joined to `v` can be left out. -/
theorem preconnected_induce_reachable_beyond_iff (hK : (skeleton K).Preconnected) (v : Fin n)
    (k : ℕ) :
    ((skeleton K).induce
        {x | (skeleton K).Reachable v x ∧ (k : ℕ∞) < (skeleton K).edist v x}).Preconnected ↔
      ((skeleton K).induce {x | (k : ℕ∞) < (skeleton K).edist v x}).Preconnected := by
  have hset : {x | (skeleton K).Reachable v x ∧ (k : ℕ∞) < (skeleton K).edist v x} =
      {x | (k : ℕ∞) < (skeleton K).edist v x} :=
    Set.ext fun x => and_iff_right (hK v x)
  rw [hset]

/-- The vertices of a complex other than the vertex `v` span a connected graph when a vertex
other than `v` is joined to every vertex. -/
theorem preconnected_induce_skeleton_beyond_zero {a v : Fin n} (ha : ∀ w, {a, w} ∈ K.faces)
    (hav : a ≠ v) :
    ((skeleton K).induce {x | (skeleton K).Reachable v x ∧
      ((0 : ℕ) : ℕ∞) < (skeleton K).edist v x}).Preconnected :=
  preconnected_induce_of_forall_adj_left
    (show (skeleton K).Reachable v a ∧ ((0 : ℕ) : ℕ∞) < (skeleton K).edist v a from
      ⟨(SimpleGraph.Adj.reachable (⟨hav, ha v⟩ : a ≠ v ∧ {a, v} ∈ K.faces)).symm,
        SimpleGraph.edist_pos_of_ne fun e => hav e.symm⟩)
    fun w _ hw => (⟨fun e => hw e.symm, ha w⟩ : a ≠ w ∧ {a, w} ∈ K.faces)

/-- Every set of vertices of a complex in which any two vertices span an edge spans a
connected graph. -/
theorem preconnected_induce_skeleton_of_forall_mem_faces
    (h : ∀ x y : Fin n, x ≠ y → {x, y} ∈ K.faces) (s : Set (Fin n)) :
    ((skeleton K).induce s).Preconnected :=
  preconnected_induce_of_forall_adj (G := skeleton K)
    (fun x y hxy => (⟨hxy, h x y hxy⟩ : x ≠ y ∧ {x, y} ∈ K.faces)) s

/-- Any two vertices of the boundary of the tetrahedron span an edge. -/
theorem pair_mem_faces_simplexBoundary (x y : Fin 4) :
    {x, y} ∈ (AbstractSimplicialComplex.simplexBoundaryB 2).faces := by
  refine AbstractSimplicialComplex.mem_faces_simplexBoundary.2
    ⟨Finset.insert_nonempty _ _, fun h => ?_⟩
  have h4 := congrArg Finset.card h
  rw [Finset.card_univ, Fintype.card_fin] at h4
  have h2 := Finset.card_le_two (a := x) (b := y)
  omega

/-- Every set of vertices of the boundary of the tetrahedron spans a connected graph. -/
theorem preconnected_induce_skeleton_simplexBoundary (s : Set (Fin 4)) :
    ((skeleton (AbstractSimplicialComplex.simplexBoundaryB 2)).induce s).Preconnected :=
  preconnected_induce_skeleton_of_forall_mem_faces (fun x y _ => pair_mem_faces_simplexBoundary x y)
    s

end Skeleton

section SevenVertices

/-- The ten triangles of the sphere with seven vertices, each with its vertices in increasing
order. -/
def sevenVertexTable : Fin 10 → Fin 3 → Fin 7 :=
  ![![0, 1, 3], ![0, 2, 3], ![0, 1, 4], ![0, 2, 4], ![1, 2, 5], ![1, 3, 5], ![2, 3, 5],
    ![1, 2, 6], ![1, 4, 6], ![2, 4, 6]]

/-- A triangulation of the sphere with seven vertices: the boundary of the tetrahedron `0123`
with the triangle `012` subdivided at a new vertex `4`, and then the triangles `123` and `124`
subdivided at new vertices `5` and `6`. The vertex `0` is joined to `1`, `2`, `3` and `4`, and
the part of the sphere within one edge of it, the four triangles at `0` and the edge `12`,
separates the vertex `5` from the vertex `6`. -/
def sevenVertexSphere : AbstractSimplicialComplex (Fin 7) :=
  AbstractSimplicialComplex.ofFacets sevenVertexTable (by decide)

/-- Two vertices of the sphere with seven vertices are joined when they are distinct and lie
in one of the ten triangles. -/
theorem skeleton_sevenVertexSphere_adj_iff (a b : Fin 7) :
    (skeleton sevenVertexSphere).Adj a b ↔
      a ≠ b ∧ ∃ i, (∃ j, sevenVertexTable i j = a) ∧ ∃ j, sevenVertexTable i j = b := by
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ⟨Finset.insert_nonempty _ _, ?_⟩⟩
  · obtain ⟨i, hi⟩ := h.2
    exact ⟨i, hi a (Finset.mem_insert_self _ _),
      hi b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  · obtain ⟨i, hia, hib⟩ := h
    refine ⟨i, fun v hv => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hia
    · rw [Finset.mem_singleton.1 hv]
      exact hib

/-- The vertices of the sphere with seven vertices farther than one edge from the vertex `0`
are `5` and `6`. -/
theorem one_lt_edist_sevenVertexSphere_zero_iff (x : Fin 7) :
    ((1 : ℕ) : ℕ∞) < (skeleton sevenVertexSphere).edist 0 x ↔ x = 5 ∨ x = 6 := by
  rw [Nat.cast_one, ← not_le, SimpleGraph.edist_le_one_iff_adj_or_eq,
    skeleton_sevenVertexSphere_adj_iff]
  revert x
  decide

/-- The vertices of the sphere with seven vertices farther than one edge from the vertex `5`
are `0`, `4` and `6`. -/
theorem one_lt_edist_sevenVertexSphere_five_iff (x : Fin 7) :
    ((1 : ℕ) : ℕ∞) < (skeleton sevenVertexSphere).edist 5 x ↔ x = 0 ∨ x = 4 ∨ x = 6 := by
  rw [Nat.cast_one, ← not_le, SimpleGraph.edist_le_one_iff_adj_or_eq,
    skeleton_sevenVertexSphere_adj_iff]
  revert x
  decide

/-- Any two vertices of the sphere with seven vertices are joined by a path of edges: the
vertex `1` is joined to every other vertex by an edge. -/
theorem preconnected_skeleton_sevenVertexSphere : (skeleton sevenVertexSphere).Preconnected := by
  have key : ∀ x : Fin 7, (skeleton sevenVertexSphere).Reachable 1 x := fun x => by
    by_cases hx : x = 1
    · rw [hx]
    · refine SimpleGraph.Adj.reachable ((skeleton_sevenVertexSphere_adj_iff 1 x).2 ?_)
      revert x
      decide
  exact fun a b => (key a).symm.trans (key b)

/-- A hole. On the sphere with seven vertices the two vertices farther than one edge from the
vertex `0`, which are `5` and `6`, are not joined to one another: the part of the sphere
within one edge of `0` separates them. -/
theorem not_preconnected_induce_sevenVertexSphere_zero :
    ¬ ((skeleton sevenVertexSphere).induce
      {x | (skeleton sevenVertexSphere).Reachable 0 x ∧
        ((1 : ℕ) : ℕ∞) < (skeleton sevenVertexSphere).edist 0 x}).Preconnected := by
  rw [preconnected_induce_reachable_beyond_iff preconnected_skeleton_sevenVertexSphere]
  intro h
  have h5 : (5 : Fin 7) ∈ {x | ((1 : ℕ) : ℕ∞) < (skeleton sevenVertexSphere).edist 0 x} :=
    (one_lt_edist_sevenVertexSphere_zero_iff 5).2 (Or.inl rfl)
  have h6 : (6 : Fin 7) ∈ {x | ((1 : ℕ) : ℕ∞) < (skeleton sevenVertexSphere).edist 0 x} :=
    (one_lt_edist_sevenVertexSphere_zero_iff 6).2 (Or.inr rfl)
  have key : ∀ w ∈ {x | ((1 : ℕ) : ℕ∞) < (skeleton sevenVertexSphere).edist 0 x},
      ¬ (skeleton sevenVertexSphere).Adj 5 w := by
    intro w hw
    rw [skeleton_sevenVertexSphere_adj_iff]
    rcases (one_lt_edist_sevenVertexSphere_zero_iff w).1 hw with rfl | rfl <;> decide
  have h65 : (6 : Fin 7) = 5 :=
    eq_of_reachable_induce_of_forall_not_adj key (h ⟨5, h5⟩ ⟨6, h6⟩) rfl
  exact absurd h65 (by decide)

/-- No hole. On the sphere with seven vertices the three vertices farther than one edge from
the vertex `5`, which are `0`, `4` and `6`, are joined to one another: `4` is joined to `0`
and to `6`. The part of the sphere within one edge of `5` is the triangle `123`, subdivided. -/
theorem preconnected_induce_sevenVertexSphere_five :
    ((skeleton sevenVertexSphere).induce
      {x | (skeleton sevenVertexSphere).Reachable 5 x ∧
        ((1 : ℕ) : ℕ∞) < (skeleton sevenVertexSphere).edist 5 x}).Preconnected := by
  rw [preconnected_induce_reachable_beyond_iff preconnected_skeleton_sevenVertexSphere]
  refine preconnected_induce_of_forall_adj_left (a := 4)
    ((one_lt_edist_sevenVertexSphere_five_iff 4).2 (Or.inr (Or.inl rfl))) fun w hw hw4 => ?_
  rw [skeleton_sevenVertexSphere_adj_iff]
  rcases (one_lt_edist_sevenVertexSphere_five_iff w).1 hw with rfl | rfl | rfl
  · decide
  · exact absurd rfl hw4
  · decide

end SevenVertices

section Sum

open TriangulationB

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (T₁ : TriangulationB X)
  (T₂ : TriangulationB Y)

/-- An edge of the disjoint union of two triangulations that starts at a vertex of the first
ends at a vertex of the first. -/
theorem mem_range_castAdd_of_adj_sum {a b : Fin (T₁.numVertices + T₂.numVertices)}
    (h : (skeleton (T₁.sum T₂).complex).Adj a b)
    (ha : a ∈ Set.range (Fin.castAdd T₂.numVertices)) :
    b ∈ Set.range (Fin.castAdd T₂.numVertices) := by
  obtain ⟨a', rfl⟩ := ha
  rcases h.2 with ⟨t, -, e⟩ | ⟨t, -, e⟩
  · have e' : t.map (Fin.castAddEmb T₂.numVertices) = {Fin.castAdd T₂.numVertices a', b} := e
    have hb : b ∈ t.map (Fin.castAddEmb T₂.numVertices) := by
      rw [e']
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    obtain ⟨b', -, rfl⟩ := Finset.mem_map.1 hb
    exact ⟨b', rfl⟩
  · have e' : t.map (Fin.natAddEmb T₁.numVertices) = {Fin.castAdd T₂.numVertices a', b} := e
    have ha : Fin.castAdd T₂.numVertices a' ∈ t.map (Fin.natAddEmb T₁.numVertices) := by
      rw [e']
      exact Finset.mem_insert_self _ _
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 ha
    exact absurd hj.symm (castAdd_ne_natAdd a' j)

/-- A path of edges of the disjoint union of two triangulations that starts at a vertex of the
first ends at a vertex of the first. -/
theorem mem_range_castAdd_of_reachable_sum {a : Fin T₁.numVertices}
    {x : Fin (T₁.numVertices + T₂.numVertices)}
    (h : (skeleton (T₁.sum T₂).complex).Reachable (Fin.castAdd T₂.numVertices a) x) :
    x ∈ Set.range (Fin.castAdd T₂.numVertices) :=
  mem_of_reachable_of_forall_adj (fun _ _ hab => mem_range_castAdd_of_adj_sum T₁ T₂ hab) h
    ⟨a, rfl⟩

/-- An edge of the first of two triangulations is an edge of their disjoint union. -/
theorem adj_sum_castAdd {a b : Fin T₁.numVertices} (h : (skeleton T₁.complex).Adj a b) :
    (skeleton (T₁.sum T₂).complex).Adj (Fin.castAdd T₂.numVertices a)
      (Fin.castAdd T₂.numVertices b) :=
  ⟨fun e => h.1 (Fin.castAdd_injective _ _ e), Or.inl ⟨{a, b}, h.2,
    (Finset.map_insert _ a {b}).trans (congrArg _ (Finset.map_singleton _ b))⟩⟩

/-- In the disjoint union of two triangulations the vertices other than a vertex `v` of the
first are not joined to one another, as soon as the first has another vertex `w` and the second
a vertex `u`: no path of edges leads from `w` to `u`. -/
theorem not_preconnected_induce_sum_beyond_zero {v w : Fin T₁.numVertices} (hwv : w ≠ v)
    (u : Fin T₂.numVertices) :
    ¬ ((skeleton (T₁.sum T₂).complex).induce {x | ((0 : ℕ) : ℕ∞) <
      (skeleton (T₁.sum T₂).complex).edist (Fin.castAdd T₂.numVertices v) x}).Preconnected := by
  intro h
  have h1 : Fin.castAdd T₂.numVertices w ∈ {x | ((0 : ℕ) : ℕ∞) <
      (skeleton (T₁.sum T₂).complex).edist (Fin.castAdd T₂.numVertices v) x} :=
    SimpleGraph.edist_pos_of_ne fun e => hwv (Fin.castAdd_injective _ _ e).symm
  have h2 : Fin.natAdd T₁.numVertices u ∈ {x | ((0 : ℕ) : ℕ∞) <
      (skeleton (T₁.sum T₂).complex).edist (Fin.castAdd T₂.numVertices v) x} :=
    SimpleGraph.edist_pos_of_ne (castAdd_ne_natAdd v u)
  have hr : (skeleton (T₁.sum T₂).complex).Reachable (Fin.castAdd T₂.numVertices w)
      (Fin.natAdd T₁.numVertices u) :=
    (h ⟨_, h1⟩ ⟨_, h2⟩).map (SimpleGraph.Embedding.induce _).toHom
  obtain ⟨u', hu'⟩ := mem_range_castAdd_of_reachable_sum T₁ T₂ hr
  exact castAdd_ne_natAdd u' u hu'

/-- The simplex of the disjoint union of two triangulations spanned by vertices of the first is
the simplex of the first triangulation that they span, in the first of the two spaces. -/
theorem simplex_sum_map_castAdd (s : Finset (Fin T₁.numVertices)) :
    (T₁.sum T₂).simplex (s.map (Fin.castAddEmb T₂.numVertices)) = Sum.inl '' T₁.simplex s := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, rfl⟩ := (T₁.bijective_sumRealizationMap T₂).2 z
    rcases w with x | y
    · refine ⟨_, ⟨x, ⟨?_, fun i hi => ?_⟩, rfl⟩, (T₁.sum_toHomeomorph_inl T₂ x).symm⟩
      · obtain ⟨t, -, hx⟩ := Set.mem_iUnion₂.1 x.2
        exact hx.1
      · have h0 := hz.2 (Fin.castAdd T₂.numVertices i) fun h => hi (by
          obtain ⟨i', hi', h'⟩ := Finset.mem_map.1 h
          rwa [← (Fin.castAddEmb T₂.numVertices).injective h'])
        have h1 : (T₁.sumRealizationMap T₂ (Sum.inl x)).1 (Fin.castAdd T₂.numVertices i) =
            x.1 i := Fin.append_left _ _ i
        rw [← h1]
        exact h0
    · exfalso
      obtain ⟨t, -, hy⟩ := Set.mem_iUnion₂.1 y.2
      have hsum := hy.1.2
      rw [Finset.sum_eq_zero fun j _ => ?_] at hsum
      · exact zero_ne_one hsum
      · have h0 := hz.2 (Fin.natAdd T₁.numVertices j) fun h => by
          obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
          exact castAdd_ne_natAdd i j hi
        have h1 : (T₁.sumRealizationMap T₂ (Sum.inr y)).1 (Fin.natAdd T₁.numVertices j) =
            y.1 j := Fin.append_right _ _ j
        rw [← h1]
        exact h0
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨T₁.sumRealizationMap T₂ (Sum.inl x), append_zero_mem_closedFace hx,
      T₁.sum_toHomeomorph_inl T₂ x⟩

/-- A subset of the first of two spaces that lies in an open subset homeomorphic to a space `E`
lies, in the disjoint union of the two spaces, in an open subset homeomorphic to `E`. -/
theorem exists_isOpen_image_inl_subset {E : Type*} [TopologicalSpace E] {U : Set X}
    (h : ∃ D : Set X, IsOpen D ∧ U ⊆ D ∧ Nonempty (D ≃ₜ E)) :
    ∃ D : Set (X ⊕ Y), IsOpen D ∧ Sum.inl '' U ⊆ D ∧ Nonempty (D ≃ₜ E) := by
  obtain ⟨D, hD, hUD, ⟨e⟩⟩ := h
  refine ⟨Sum.inl '' D, isOpenMap_inl _ hD, Set.image_mono hUD, ⟨?_⟩⟩
  have f : D ≃ₜ Set.range ((Sum.inl : X → X ⊕ Y) ∘ (Subtype.val : D → X)) :=
    (Topology.IsEmbedding.inl.comp Topology.IsEmbedding.subtypeVal).toHomeomorph
  exact ((Homeomorph.setCongr (by rw [Set.range_comp, Subtype.range_coe])).trans f.symm).trans e

end Sum

end Quantum
