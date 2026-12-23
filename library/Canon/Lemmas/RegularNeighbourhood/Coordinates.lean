/-
Barycentric coordinates as functions on the ambient space of a simplicial complex.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Published2.GeometricComplex.Barycentric
import Canon.Published2.OpenStar
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Barycentric coordinates as functions on the ambient space

A point of the polyhedron of a simplicial complex has barycentric coordinates, a finitely supported
family of weights on the vertices.  Here they are a function on the whole ambient space, with value
zero off the polyhedron.  A map of the vertices extends affinely over the simplices; on the
polyhedron of a finite complex the extension is continuous.

## Main definition and results

* `ComparisonTheorems.RegularNeighbourhood.coord K x`: the barycentric coordinates of the point `x`.
* `ComparisonTheorems.RegularNeighbourhood.coord_weightedSum`: they are unique.
* `ComparisonTheorems.RegularNeighbourhood.continuousOn_coord`: extensions of vertex maps are continuous.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Published2.GeometricComplex Set

namespace ComparisonTheorems.RegularNeighbourhood

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {s : Finset E}
  {x : E} {t : E →₀ ℝ}

open Classical in
/-- The barycentric coordinates of a point of the polyhedron of a simplicial complex, as weights on
the points of the ambient space; for any other point they are zero. -/
def coord (K : SimplicialComplex ℝ E) (x : E) : E →₀ ℝ :=
  if h : ∃ t, IsBarycentric K x t then h.choose else 0

/-- Barycentric coordinates in terms of sums over all points of the space. -/
theorem isBarycentric_iff : IsBarycentric K x t ↔
    t.support ∈ K.faces ∧ (∀ v, 0 ≤ t v) ∧ coordSum E t = 1 ∧ weightedSum E t = x := by
  have hsum : coordSum E t = ∑ v ∈ t.support, t v :=
    coordSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv
  have hsmul : weightedSum E t = ∑ v ∈ t.support, t v • v :=
    weightedSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv
  rw [hsum, hsmul]
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Weights of sum one on a simplex are the barycentric coordinates of the weighted sum of the
vertices. -/
theorem coord_weightedSum (ht : t.support ∈ K.faces) (h0 : ∀ v, 0 ≤ t v) (h1 : coordSum E t = 1) :
    coord K (weightedSum E t) = t := by
  classical
  have h : ∃ u, IsBarycentric K (weightedSum E t) u := ⟨t, isBarycentric_iff.2 ⟨ht, h0, h1, rfl⟩⟩
  obtain ⟨hu, hu0, hu1, hux⟩ := isBarycentric_iff.1 h.choose_spec
  rw [coord, dif_pos h]
  exact injOn_weightedSum K ((mem_space_onFinsupp_iff_support _ _).2 ⟨hu0, hu1, hu⟩)
    ((mem_space_onFinsupp_iff_support _ _).2 ⟨h0, h1, ht⟩) hux

/-- A point of the polyhedron lies in the simplex on the vertices with a nonzero coordinate and is
their weighted sum. -/
theorem coord_spec (hx : x ∈ K.space) : (coord K x).support ∈ K.faces ∧
    coordSum E (coord K x) = 1 ∧ weightedSum E (coord K x) = x := by
  classical
  rw [← image_weightedSum_space K] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨h0, h1, ht⟩ := (mem_space_onFinsupp_iff_support _ t).1 ht
  rw [coord_weightedSum ht h0 h1]
  exact ⟨ht, h1, rfl⟩

/-- Barycentric coordinates are nonnegative. -/
theorem coord_nonneg (K : SimplicialComplex ℝ E) (x v : E) : 0 ≤ coord K x v := by
  rw [coord]
  split_ifs with h
  exacts [h.choose_spec.nonneg v, le_rfl]

/-- Off the polyhedron the coordinates are zero. -/
theorem coord_of_notMem (hx : x ∉ K.space) : coord K x = 0 := by
  refine dif_neg fun ⟨t, ht⟩ => hx ?_
  rw [← ht.sum_smul_eq]
  exact convexHull_subset_space ht.support_mem
    (Finset.mem_convexHull'.2 ⟨t, fun v _ => ht.nonneg v, ht.sum_eq_one, rfl⟩)

/-- On a simplex the barycentric coordinates are the restriction of an affine map, and vanish
outside its vertices. -/
theorem exists_affineMap_coord (hs : s ∈ K.faces) : ∃ c : E →ᵃ[ℝ] (E →₀ ℝ),
    ∀ x ∈ convexHull ℝ (s : Set E), coord K x = c x ∧ (coord K x).support ⊆ s := by
  classical
  obtain ⟨c, hc⟩ := exists_affineMap_weights K hs
  refine ⟨c, fun x hx => ?_⟩
  rw [← image_weightedSum_convexHull s] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨h0, h1, ht'⟩ := (mem_space_onFinsupp_iff_support _ t).1
    (convexHull_subset_space ((image_single_mem_faces_onFinsupp _ s).2 hs) ht)
  rw [coord_weightedSum ht' h0 h1, hc t ht]
  refine ⟨rfl, fun v hv => ?_⟩
  by_contra hvs
  exact Finsupp.mem_support_iff.1 hv (((mem_convexHull_image_single s t).1 ht).2.2 v hvs)

/-- The coordinates are affine on each simplex. -/
theorem coord_weightedSum_of_forall_mem (hs : s ∈ K.faces) (h0 : ∀ v, 0 ≤ t v)
    (h1 : coordSum E t = 1) (ht : ∀ p ∈ t.support, p ∈ convexHull ℝ (s : Set E)) :
    weightedSum E t ∈ convexHull ℝ (s : Set E) ∧
      coord K (weightedSum E t) = Finsupp.linearCombination ℝ (coord K) t := by
  obtain ⟨c, hc⟩ := exists_affineMap_coord hs
  have hsum : coordSum E t = ∑ v ∈ t.support, t v :=
    coordSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv
  have hmem : weightedSum E t ∈ convexHull ℝ (s : Set E) := by
    rw [weightedSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => h0 v) (hsum ▸ h1) ht
  refine ⟨hmem, ?_⟩
  have hlin : ∀ x, c x = c.linear x + c 0 := fun x => congrFun c.decomp x
  calc coord K (weightedSum E t) = c.linear (weightedSum E t) + coordSum E t • c 0 := by
        rw [(hc _ hmem).1, hlin, h1, one_smul]
    _ = ∑ p ∈ t.support, t p • (c.linear p + c 0) := by
        rw [hsum, weightedSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv, map_sum]
        simp only [map_smul, smul_add, Finset.sum_add_distrib, Finset.sum_smul]
    _ = Finsupp.linearCombination ℝ (coord K) t := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        exact Finset.sum_congr rfl fun p hp => by rw [(hc p (ht p hp)).1, hlin p]

/-- The coordinates of a point on the segment between two points of a simplex. -/
theorem coord_combo (hs : s ∈ K.faces) {y : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (hy : y ∈ convexHull ℝ (s : Set E)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    coord K (a • x + b • y) = a • coord K x + b • coord K y := by
  obtain ⟨c, hc⟩ := exists_affineMap_coord hs
  rw [(hc x hx).1, (hc y hy).1, (hc _ (convex_convexHull ℝ _ hx hy ha hb hab)).1,
    Convex.combo_affine_apply hab]

/-- The only coordinate of a vertex is its own. -/
theorem coord_vertex {v : E} (hv : v ∈ K.vertices) : coord K v = Finsupp.single v 1 := by
  have h : (Finsupp.single v (1 : ℝ)).support = {v} := Finsupp.support_single v one_ne_zero
  have := coord_weightedSum (K := K) (t := Finsupp.single v 1) (h ▸ hv) (fun w => by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> simp) (coordSum_single v 1)
  rwa [weightedSum_single, one_smul] at this

/-- A point of the polyhedron lies in the simplex on the vertices with a nonzero coordinate. -/
theorem mem_convexHull_support_coord (hx : x ∈ K.space) :
    x ∈ convexHull ℝ ((coord K x).support : Set E) := by
  obtain ⟨-, h1, h2⟩ := coord_spec hx
  have hz : ∀ v, v ∉ (coord K x).support → coord K x v = 0 := fun v hv =>
    Finsupp.notMem_support_iff.1 hv
  exact Finset.mem_convexHull'.2 ⟨coord K x, fun v _ => coord_nonneg K x v,
    (coordSum_eq_sum hz).symm.trans h1, (weightedSum_eq_sum hz).symm.trans h2⟩

/-- A point of a simplex has coordinates zero outside its vertices. -/
theorem support_coord_subset (hs : s ∈ K.faces) (hx : x ∈ convexHull ℝ (s : Set E)) :
    (coord K x).support ⊆ s :=
  ((exists_affineMap_coord hs).choose_spec x hx).2

/-- The interior of a simplex consists of the points with nonzero coordinates at just its
vertices. -/
theorem mem_simplexInterior_iff (hs : s ∈ K.faces) :
    x ∈ Published2.OpenStar.simplexInterior s ↔ x ∈ K.space ∧ (coord K x).support = s := by
  constructor
  · rintro ⟨hx, hx'⟩
    have hxK := convexHull_subset_space hs hx
    refine ⟨hxK, ?_⟩
    by_contra h
    exact hx' (mem_biUnion (x := (coord K x).support)
      ((support_coord_subset hs hx).ssubset_of_ne h) (mem_convexHull_support_coord hxK))
  · rintro ⟨hx, rfl⟩
    refine ⟨mem_convexHull_support_coord hx, fun h => ?_⟩
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 h
    have hu' : u ∈ K.faces := K.down_closed hs hu.1
      (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxu⟩))
    exact hu.2 (support_coord_subset hu' hxu)

end Algebra

/-- On the polyhedron of a finite complex the affine extension of a map of the vertices is
continuous. -/
theorem continuousOn_coord {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (f : E → F) :
    ContinuousOn (fun x => Finsupp.linearCombination ℝ f (coord K x)) K.space := by
  have := hK.to_subtype
  have h : LocallyFinite fun s : K.faces => convexHull ℝ ((s : Finset E) : Set E) :=
    locallyFinite_of_finite _
  rw [show K.space = ⋃ s : K.faces, convexHull ℝ ((s : Finset E) : Set E) from
    biUnion_eq_iUnion _ _]
  refine h.continuousOn_iUnion (fun s => s.1.finite_toSet.isClosed_convexHull ℝ) fun s => ?_
  obtain ⟨c, hc⟩ := exists_affineMap_coord s.2
  exact ((Finsupp.linearCombination ℝ f).toAffineMap.comp c).continuous_of_finiteDimensional
    |>.continuousOn.congr fun x hx => congrArg _ (hc x hx).1

end ComparisonTheorems.RegularNeighbourhood
