import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.StdBasis

/-!
# The realisation of a triangulation as a complex in a vector space

The faces of a triangulation, carried to the coordinate unit vectors, form a finite geometric
simplicial complex whose space is the realisation; so polyhedral results apply to it. Its tetrahedra
form a complex of tetrahedra on the numbered vertices.

## Main definitions

* `Canon.Triangulation.geometricComplex`: the complex on the unit vectors.
* `Canon.Triangulation.spaceHomeo`: its space is the triangulated space.
* `Canon.Triangulation.tetraComplex`: the tetrahedra.
-/

open Set

namespace Canon

variable {n : ℕ}

/-- The unit vector of a vertex. -/
def unitVertex : Fin n ↪ (Fin n → ℝ) where
  toFun v := Pi.single v 1
  inj' u v h := by
    by_contra hne
    have := congrFun h u
    simp [hne] at this

/-- The coordinates of a unit vector. -/
theorem unitVertex_apply (v u : Fin n) : unitVertex v u = if u = v then (1 : ℝ) else 0 :=
  Pi.single_apply v 1 u

/-- The closed simplex is the hull of its unit vectors. -/
theorem convexHull_map_unitVertex (s : Finset (Fin n)) :
    convexHull ℝ (↑(s.map unitVertex) : Set (Fin n → ℝ)) = closedSimplex s := by
  refine Subset.antisymm (convexHull_min ?_ ?_) fun x hx => ?_
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
    exact ⟨single_mem_stdSimplex ℝ v, fun u hu => by
      simp [unitVertex_apply, show u ≠ v from fun h => hu (h ▸ hv)]⟩
  · intro x hx y hy a b ha hb hab
    exact ⟨convex_stdSimplex ℝ (Fin n) hx.1 hy.1 ha hb hab, fun v hv => by
      simp [hx.2 v hv, hy.2 v hv]⟩
  · obtain ⟨⟨h0, h1⟩, hzero⟩ := hx
    have hsum : ∑ v ∈ s, x v = 1 :=
      (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hzero v hv).trans h1
    have hx : x = ∑ v ∈ s, x v • unitVertex v := funext fun u => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitVertex_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
      split_ifs with hu
      · rfl
      · exact hzero u hu
    rw [hx]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => h0 v) hsum fun v hv =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hv))

/-- Unit vectors of different vertices are affinely independent. -/
theorem affineIndependent_map_unitVertex (s : Finset (Fin n)) :
    AffineIndependent ℝ ((↑) : ↥(s.map unitVertex) → (Fin n → ℝ)) := by
  have h : LinearIndependent ℝ fun v : Fin n => (Pi.single v 1 : Fin n → ℝ) :=
    Pi.linearIndependent_single_one (Fin n) ℝ
  have hr := h.affineIndependent.range
  exact hr.mono fun p hp => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
    exact ⟨v, rfl⟩

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- The faces of a triangulation on the coordinate unit vectors. -/
def geometricComplex : Geometry.SimplicialComplex ℝ (Fin T.numVertices → ℝ) where
  faces := (fun s => s.map unitVertex) '' T.complex.faces
  isRelLowerSet_faces := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(T.complex.isRelLowerSet_faces hs).1.map, fun t hts ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 hts
    have hne : u.Nonempty := Finset.map_nonempty.1 ht
    exact ⟨u, (T.complex.isRelLowerSet_faces hs).2 hu hne, rfl⟩
  indep := by
    rintro _ ⟨s, -, rfl⟩
    exact affineIndependent_map_unitVertex s
  inter_subset_convexHull := by
    rintro _ _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩
    rw [← Finset.coe_inter, ← Finset.map_inter, convexHull_map_unitVertex,
      convexHull_map_unitVertex, convexHull_map_unitVertex]
    exact fun x hx => ⟨hx.1.1, fun v hv => by
      by_cases hvs : v ∈ s
      · exact hx.2.2 v fun h => hv (Finset.mem_inter.2 ⟨hvs, h⟩)
      · exact hx.1.2 v hvs⟩

/-- A face of the complex is the image of a face. -/
theorem mem_faces_geometricComplex {p : Finset (Fin T.numVertices → ℝ)} :
    p ∈ T.geometricComplex.faces ↔ ∃ s ∈ T.complex.faces, s.map unitVertex = p :=
  Iff.rfl

/-- The complex is finite. -/
theorem finite_faces_geometricComplex : T.geometricComplex.faces.Finite :=
  (Set.toFinite T.complex.faces).image _

/-- Its space is the realisation. -/
theorem space_geometricComplex :
    T.geometricComplex.space = geometricRealization T.complex := by
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, geometricRealization, mem_iUnion,
    mem_faces_geometricComplex, exists_prop]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
    exact ⟨s, hs, convexHull_map_unitVertex s ▸ hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨_, ⟨s, hs, rfl⟩, (convexHull_map_unitVertex s).symm ▸ hx⟩

/-- The space of the complex is homeomorphic to the triangulated space. -/
def spaceHomeo : T.geometricComplex.space ≃ₜ M :=
  (Homeomorph.setCongr T.space_geometricComplex).trans T.homeo

/-- The tetrahedra of a triangulation. -/
noncomputable def tetraComplex : TetraComplex (Fin T.numVertices) where
  tets := T.simplicesOfDim 3
  card_of_mem := fun s hs => by
    classical
    exact (Finset.mem_filter.1 hs).2.2

end Triangulation

end Canon
