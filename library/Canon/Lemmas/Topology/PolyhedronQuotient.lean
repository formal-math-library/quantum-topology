/-
The polyhedron of a simplicial complex is glued from standard simplices.
-/
import Canon.Topology.PiecewiseLinear.LocallyFinite
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Polyhedra are glued from standard simplices

A triangulated space is often given as a collection of standard simplices whose faces are
identified.  The polyhedron of a simplicial complex, with its weak topology, is such a space: one
standard simplex for each simplex of the complex, glued along the common faces.

## Main results

* `Geometry.exists_isQuotientMap_polyhedron`.
-/

open Set Topology

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s t : Finset E}

/-- The points of a simplex are the convex combinations of its vertices. -/
theorem mem_convexHull_iff_exists_stdSimplex {z : E} :
    z ∈ convexHull ℝ (s : Set E) ↔ ∃ x : stdSimplex ℝ s, ∑ v, x v • (v : E) = z := by
  classical
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw, hw1, rfl⟩
    exact ⟨⟨fun v => w v, fun v => hw v v.2, (Finset.sum_coe_sort s w).trans hw1⟩,
      Finset.sum_coe_sort s fun v => w v • v⟩
  · rintro ⟨x, rfl⟩
    refine ⟨fun v => if h : v ∈ s then x ⟨v, h⟩ else 0, fun v hv => ?_, ?_, ?_⟩
    · beta_reduce
      rw [dif_pos hv]
      exact x.2.1 _
    · rw [← Finset.sum_coe_sort]
      exact (Finset.sum_congr rfl fun v _ => dif_pos v.2).trans x.2.2
    · rw [← Finset.sum_coe_sort s fun v => (if h : v ∈ s then x ⟨v, h⟩ else 0) • v]
      exact Finset.sum_congr rfl fun v _ => congrArg (· • (v : E)) (dif_pos v.2)

/-- A point of a simplex has only one family of barycentric coordinates. -/
theorem eq_of_sum_smul_eq (hs : AffineIndependent ℝ ((↑) : s → E)) {x y : stdSimplex ℝ s}
    (h : ∑ v, x v • (v : E) = ∑ v, y v • (v : E)) : x = y := by
  refine Subtype.ext (funext fun v => sub_eq_zero.1 ?_)
  refine affineIndependent_iff.1 hs Finset.univ (fun v => x v - y v) ?_ ?_ v (Finset.mem_univ v)
  · rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (x.2.2.trans y.2.2.symm)
  · simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]

/-- A point of a face keeps its place in a larger simplex. -/
theorem sum_map_smul (h : s ⊆ t) (x : stdSimplex ℝ s) :
    ∑ v, stdSimplex.map (fun v : s => (⟨v, h v.2⟩ : t)) x v • (v : E) = ∑ v, x v • (v : E) := by
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ (fun v : s => (⟨v, h v.2⟩ : t)) fun v => x v • (v : E)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w hw => ?_
  rw [← (Finset.mem_filter.1 hw).2]

/-- **Polyhedra are glued from standard simplices.**  The polyhedron of a simplicial complex `K` is
the quotient of the disjoint union of standard simplices, one for each simplex of `K`, in which a
point of one simplex is identified with a point of another exactly when both come from one point of
a common face. -/
theorem exists_isQuotientMap_polyhedron (K : SimplicialComplex ℝ E) :
    ∃ q : (Σ s : K.faces, stdSimplex ℝ (s : Finset E)) → K.Polyhedron, IsQuotientMap q ∧
      (∀ s x, (q ⟨s, x⟩).1 = ∑ v, x v • (v : E)) ∧
      ∀ (s t : K.faces) x y, q ⟨s, x⟩ = q ⟨t, y⟩ ↔
        ∃ (r : K.faces) (hs : (r : Finset E) ⊆ s) (ht : (r : Finset E) ⊆ t)
          (z : stdSimplex ℝ (r : Finset E)),
          stdSimplex.map (fun v => ⟨v, hs v.2⟩) z = x ∧
            stdSimplex.map (fun v => ⟨v, ht v.2⟩) z = y := by
  classical
  have hmem (s : K.faces) (x : stdSimplex ℝ (s : Finset E)) : ∑ v, x v • (v : E) ∈ K.space :=
    SimplicialComplex.convexHull_subset_space s.2 (mem_convexHull_iff_exists_stdSimplex.2 ⟨x, rfl⟩)
  refine ⟨fun x => ⟨∑ v, x.2 v • (v : E), hmem x.1 x.2⟩,
    ⟨isCoinducing_iff.2 fun U => ?_, fun z => ?_⟩, fun s x => rfl, fun s t x y => ⟨fun h => ?_, ?_⟩⟩
  · have key (t : K.faces) : IsOpen ((fun x : convexHull ℝ ((t : Finset E) : Set E) =>
        (⟨x.1, SimplicialComplex.convexHull_subset_space t.2 x.2⟩ : K.space)) ⁻¹' U) ↔
          IsOpen ((fun x : stdSimplex ℝ (t : Finset E) =>
            (⟨∑ v, x v • (v : E), hmem t x⟩ : K.space)) ⁻¹' U) := by
      let e : stdSimplex ℝ (t : Finset E) → convexHull ℝ ((t : Finset E) : Set E) := fun x =>
        ⟨∑ v, x v • (v : E), mem_convexHull_iff_exists_stdSimplex.2 ⟨x, rfl⟩⟩
      have hc : Continuous e := Continuous.subtype_mk (continuous_finsetSum _ fun v _ =>
        ((continuous_apply v).comp continuous_subtype_val).smul continuous_const) _
      have hs : Function.Surjective e := fun z =>
        (mem_convexHull_iff_exists_stdSimplex.1 z.2).imp fun _ hx => Subtype.ext hx
      have : CompactSpace (stdSimplex ℝ (t : Finset E)) :=
        isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
      exact (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.symm
    rw [isOpen_sigma_iff]
    exact ⟨fun hU => isOpen_iSup_iff.2 fun t => isOpen_coinduced.2 ((key t).2 (hU t)),
      fun hU t => (key t).1 (isOpen_coinduced.1 (isOpen_iSup_iff.1 hU t))⟩
  · obtain ⟨t, ht, hz⟩ := SimplicialComplex.mem_space_iff.1 z.2
    obtain ⟨x, hx⟩ := mem_convexHull_iff_exists_stdSimplex.1 hz
    exact ⟨⟨⟨t, ht⟩, x⟩, Subtype.ext hx⟩
  · have e : ∑ v, x v • (v : E) = ∑ v, y v • (v : E) := congrArg Subtype.val h
    have hz := K.inter_subset_convexHull s.2 t.2 ⟨mem_convexHull_iff_exists_stdSimplex.2 ⟨x, rfl⟩,
      mem_convexHull_iff_exists_stdSimplex.2 ⟨y, e.symm⟩⟩
    rw [← Finset.coe_inter] at hz
    have hne : ((s : Finset E) ∩ t).Nonempty :=
      Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hz⟩)
    obtain ⟨z, hz⟩ := mem_convexHull_iff_exists_stdSimplex.1 hz
    exact ⟨⟨_, K.down_closed s.2 Finset.inter_subset_left hne⟩, Finset.inter_subset_left,
      Finset.inter_subset_right, z,
      eq_of_sum_smul_eq (K.indep s.2) ((sum_map_smul _ z).trans hz),
      eq_of_sum_smul_eq (K.indep t.2) ((sum_map_smul _ z).trans (hz.trans e))⟩
  · rintro ⟨r, hs, ht, z, rfl, rfl⟩
    exact Subtype.ext ((sum_map_smul hs z).trans (sum_map_smul ht z).symm)

end Geometry
