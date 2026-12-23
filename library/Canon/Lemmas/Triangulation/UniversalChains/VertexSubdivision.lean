/-
The iterated barycentric subdivision of the vertices of a standard simplex.
-/
import Canon.Lemmas.Triangulation.UniversalChains.ConvexTuples

/-!
# Subdivided standard simplices

The tuple of vertices of a standard simplex, subdivided a number of times, is a chain of tuples of
points of the simplex whose boundary consists of the subdivided faces.

* `TriangulationB.vertexSubdiv`: the chain.
* `TriangulationB.bdry_vertexSubdiv`: its boundary.
-/

open Finsupp TupleComplex SingularSubdivision

namespace TriangulationB

/-- The subdivision of the tuple of vertices of the standard simplex. -/
noncomputable def vertexSubdiv (j n : ℕ) : Chain (Splx n) (n + 1) :=
  (sd bary (n + 1))^[j] (single (fun i => (stdSimplex.vertex i : Splx n)) 1)

/-- The boundary of a subdivided simplex consists of the subdivided faces. -/
theorem bdry_vertexSubdiv (j n : ℕ) :
    bdry (Splx (n + 1)) (n + 1) (vertexSubdiv j (n + 1)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        TupleComplex.map (face n i) (n + 1) (vertexSubdiv j n) := by
  rw [vertexSubdiv, bdry_sd_iterate, bdry_single, ← Module.End.pow_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Module.End.pow_apply, vertexSubdiv]
  congr 1
  have h : ∀ k (v : Fin (k + 1) → Splx n), face n i (bary k v) = bary k (face n i ∘ v) := by
    intro k v
    rw [face_eq_affine, affine_bary]
    rfl
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, map_single]
    exact congrArg (single · 1) (funext fun l => (stdSimplex.map_vertex _ l).symm)
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      map_sd bary bary _ h]

/-- In dimension zero subdivision changes nothing. -/
theorem vertexSubdiv_zero_right (j : ℕ) :
    vertexSubdiv j 0 = single (fun i => (stdSimplex.vertex i : Splx 0)) 1 := by
  refine Function.iterate_fixed ?_ j
  rw [sd_single, bdry_single, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero,
    pow_zero, one_smul, sd_zero, LinearMap.id_apply, cone_single]
  refine congrArg (single · 1) (funext fun i => stdSimplex.ext (funext fun l => ?_))
  rw [show l = 0 from Fin.fin_one_eq_zero l]
  exact (stdSimplex.eq_one_of_unique (X := Fin 1) _ 0).trans
    (stdSimplex.eq_one_of_unique (X := Fin 1) _ 0).symm

end TriangulationB
