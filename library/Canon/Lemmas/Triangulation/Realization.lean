import Canon.Triangulation.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Path
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The geometric realisation of a finite abstract simplicial complex: elementary geometry

Closed faces are convex and compact; the realisation is compact and locally path-connected; the
open stars of the vertices form an open cover; two paths with the same end points inside one
closed face are homotopic.
-/

open Set Topology unitInterval

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι]

/-- A closed face lies in the standard simplex. -/
theorem closedFace_subset_stdSimplex (s : Finset ι) : closedFace s ⊆ stdSimplex ℝ ι :=
  fun _ hx => hx.1

/-- Closed faces are convex. -/
theorem convex_closedFace (s : Finset ι) : Convex ℝ (closedFace s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ ι hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
  simp [hx.2 i hi, hy.2 i hi]

/-- Closed faces grow with the set of vertices. -/
theorem closedFace_mono {s t : Finset ι} (h : s ⊆ t) : closedFace s ⊆ closedFace t :=
  fun _ hx => ⟨hx.1, fun i hi => hx.2 i fun his => hi (h his)⟩

/-- The closed face of a face of the complex lies in the realisation. -/
theorem closedFace_subset_realization (K : AbstractSimplicialComplex ι) {s : Finset ι}
    (hs : s ∈ K.faces) : closedFace s ⊆ K.stdRealization :=
  fun _ hx => mem_iUnion₂.mpr ⟨s, hs, hx⟩

/-- The realisation lies in the standard simplex. -/
theorem realization_subset_stdSimplex (K : AbstractSimplicialComplex ι) :
    K.stdRealization ⊆ stdSimplex ℝ ι := by
  intro x hx
  obtain ⟨s, -, hxs⟩ := mem_iUnion₂.mp hx
  exact hxs.1

/-- A vertex of the standard simplex lies in every closed face that has it as a vertex. -/
theorem single_mem_closedFace [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) :
    Pi.single i (1 : ℝ) ∈ closedFace s := by
  refine ⟨single_mem_stdSimplex ℝ i, fun j hj => ?_⟩
  rw [Pi.single_apply, if_neg]
  rintro rfl
  exact hj hi

/-- A point of a closed face with a non-zero coordinate at `i` has `i` among the vertices of the
face. -/
theorem mem_of_mem_closedFace_of_ne_zero {s : Finset ι} {x : ι → ℝ} (hx : x ∈ closedFace s)
    {i : ι} (hi : x i ≠ 0) : i ∈ s :=
  by_contra fun h => hi (hx.2 i h)

variable (K : AbstractSimplicialComplex ι)

/-- If a point of a closed face of the complex has a positive coordinate at `i`, then the
segment from it to the vertex `i` stays in that closed face. -/
theorem lineMap_single_mem_closedFace [DecidableEq ι] {s : Finset ι} {x : ι → ℝ}
    (hx : x ∈ closedFace s) {i : ι} (hi : x i ≠ 0) (t : I) :
    (1 - (t : ℝ)) • x + (t : ℝ) • Pi.single i (1 : ℝ) ∈ closedFace s :=
  convex_closedFace s hx (single_mem_closedFace (mem_of_mem_closedFace_of_ne_zero hx hi))
    (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

/-- The vertex `i` of the realisation: the `i`-th basis vector. -/
noncomputable def vertex (i : ι) : K.stdRealization :=
  haveI := Classical.decEq ι
  ⟨Pi.single i 1, closedFace_subset_realization K (K.singleton_mem i)
    (single_mem_closedFace (Finset.mem_singleton_self i))⟩

/-- The coordinates of a vertex. -/
theorem vertex_apply [DecidableEq ι] (i j : ι) :
    (K.vertex i : ι → ℝ) j = if j = i then 1 else 0 := by
  unfold vertex
  simp only [Pi.single_apply]
  congr

/-- The vertex as a basis vector. -/
theorem coe_vertex [DecidableEq ι] (i : ι) : (K.vertex i : ι → ℝ) = Pi.single i 1 := by
  funext j
  rw [vertex_apply, Pi.single_apply]

/-- The open star of the vertex `i`: the points of the realisation whose `i`-th coordinate is
positive. -/
def openStarB (i : ι) : Set K.stdRealization := {x | 0 < (x : ι → ℝ) i}

/-- Open stars are open. -/
theorem isOpen_openStar (i : ι) : IsOpen (K.openStarB i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

/-- Every point of the realisation lies in the open star of some vertex. -/
theorem exists_mem_openStar (x : K.stdRealization) : ∃ i, x ∈ K.openStarB i := by
  have hx := K.realization_subset_stdSimplex x.2
  by_contra h
  have h0 : ∀ i, (x : ι → ℝ) i = 0 := fun i =>
    le_antisymm (not_lt.mp fun hi => h ⟨i, hi⟩) (hx.1 i)
  have := hx.2
  simp [h0] at this

/-- The only open star containing the vertex `j` is that of `j`. -/
theorem vertex_mem_openStar_iff {i j : ι} : K.vertex j ∈ K.openStarB i ↔ i = j := by
  classical
  change 0 < (K.vertex j : ι → ℝ) i ↔ i = j
  rw [vertex_apply]
  split_ifs with h <;> simp [h]

/-- The straight path between two points of the realisation, when the whole segment between
them stays in the realisation. -/
def linePath (x y : K.stdRealization)
    (h : ∀ t : I, (1 - (t : ℝ)) • (x : ι → ℝ) + (t : ℝ) • (y : ι → ℝ) ∈ K.stdRealization) :
    Path x y where
  toFun t := ⟨(1 - (t : ℝ)) • (x : ι → ℝ) + (t : ℝ) • (y : ι → ℝ), h t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := by ext; simp
  target' := by ext; simp

/-- The points of the straight path. -/
theorem linePath_apply (x y : K.stdRealization) (h) (t : I) :
    (K.linePath x y h t : ι → ℝ) = (1 - (t : ℝ)) • (x : ι → ℝ) + (t : ℝ) • (y : ι → ℝ) :=
  rfl

/-- Two paths with the same end points that stay in one closed face of the complex are
homotopic in the realisation, by the straight-line homotopy. -/
theorem homotopic_of_mem_closedFace {s : Finset ι} (hs : s ∈ K.faces) {x y : K.stdRealization}
    (γ γ' : Path x y) (hγ : ∀ t, (γ t : ι → ℝ) ∈ closedFace s)
    (hγ' : ∀ t, (γ' t : ι → ℝ) ∈ closedFace s) : γ.Homotopic γ' := by
  have hmem : ∀ q : I × I, (1 - (q.1 : ℝ)) • (γ q.2 : ι → ℝ) + (q.1 : ℝ) • (γ' q.2 : ι → ℝ) ∈
      closedFace s := fun q =>
    convex_closedFace s (hγ q.2) (hγ' q.2) (sub_nonneg.mpr q.1.2.2) q.1.2.1 (sub_add_cancel _ _)
  refine ⟨{
    toFun := fun q => ⟨(1 - (q.1 : ℝ)) • (γ q.2 : ι → ℝ) + (q.1 : ℝ) • (γ' q.2 : ι → ℝ),
      closedFace_subset_realization K hs (hmem q)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    map_zero_left := fun t => by ext; simp
    map_one_left := fun t => by ext; simp
    prop' := fun u t ht => by
      rcases ht with rfl | rfl
      · ext i
        simp [← add_mul]
      · ext i
        simp [← add_mul] }⟩


/-- The segment from a point of the open star of `i` to the vertex `i` stays in the
realisation. -/
theorem lineMap_vertex_mem_realization {i : ι} {x : K.stdRealization} (hx : x ∈ K.openStarB i)
    (t : I) :
    (1 - (t : ℝ)) • (x : ι → ℝ) + (t : ℝ) • (K.vertex i : ι → ℝ) ∈ K.stdRealization := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp x.2
  rw [coe_vertex]
  exact closedFace_subset_realization K hs
    (lineMap_single_mem_closedFace hxs (ne_of_gt hx) t)

/-- The segment from the vertex `i` to a point of the open star of `i` stays in the
realisation. -/
theorem lineMap_vertex_mem_realization' {i : ι} {x : K.stdRealization} (hx : x ∈ K.openStarB i)
    (t : I) :
    (1 - (t : ℝ)) • (K.vertex i : ι → ℝ) + (t : ℝ) • (x : ι → ℝ) ∈ K.stdRealization := by
  have := K.lineMap_vertex_mem_realization hx (σ t)
  rw [add_comm]
  simpa using this

/-- Closed faces of the standard simplex are closed. -/
theorem isClosed_closedFace (s : Finset ι) : IsClosed (closedFace s) := by
  have h : closedFace s = stdSimplex ℝ ι ∩ ⋂ i ∈ {i | i ∉ s}, {x : ι → ℝ | x i = 0} := by
    ext x
    simp [closedFace]
  rw [h]
  exact (isClosed_stdSimplex ℝ ι).inter
    (isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const)

/-- Closed faces of the standard simplex are compact. -/
theorem isCompact_closedFace (s : Finset ι) : IsCompact (closedFace s) :=
  (isCompact_stdSimplex ℝ ι).of_isClosed_subset (isClosed_closedFace s)
    (closedFace_subset_stdSimplex s)

/-- The realisation of a finite simplicial complex is compact. -/
theorem isCompact_realization : IsCompact K.stdRealization :=
  (Set.toFinite K.faces).isCompact_biUnion fun s _ => isCompact_closedFace s

/-- The realisation of a finite simplicial complex is a compact space. -/
instance compactSpace_realization : CompactSpace K.stdRealization :=
  isCompact_iff_compactSpace.mp K.isCompact_realization

/-- The realisation of a finite simplicial complex is locally path-connected: it is a quotient
of the disjoint union of its closed faces, which are convex. -/
instance locallyPathConnectedSpace_realization : LocallyPathConnectedSpace K.stdRealization := by
  have hlpc : ∀ s : K.faces, LocallyPathConnectedSpace (closedFace (s : Finset ι)) := fun s =>
    (convex_closedFace (s : Finset ι)).locallyPathConnectedSpace
  have hcpt : ∀ s : K.faces, CompactSpace (closedFace (s : Finset ι)) := fun s =>
    isCompact_iff_compactSpace.mp (isCompact_closedFace (s : Finset ι))
  have : Finite K.faces := (Set.toFinite K.faces).to_subtype
  let f : (Σ s : K.faces, closedFace (s : Finset ι)) → K.stdRealization := fun a =>
    ⟨a.2, closedFace_subset_realization K a.1.2 a.2.2⟩
  have hf : Continuous f :=
    continuous_sigma fun s => Continuous.subtype_mk continuous_subtype_val _
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨⟨s, hs⟩, ⟨x, hxs⟩⟩, rfl⟩
  exact (hf.isClosedMap.isQuotientMap hf hsurj).locallyPathConnectedSpace

end AbstractSimplicialComplex
