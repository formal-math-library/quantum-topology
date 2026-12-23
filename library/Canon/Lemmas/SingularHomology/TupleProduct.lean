/-
The staircase product of an edge or a triangle with an edge or a triangle, on tuples.
-/
import Canon.Lemmas.SingularHomology.Subdivision

/-!
# Products of tuples in low degrees

The product of the ordered simplices `v` and `w` is cut into the staircase simplices: the
monotone paths from `(v 0, w 0)` to the last pair, each signed by its shuffle.  For an edge and a
triangle these are three tetrahedra, for two triangles six simplices of dimension four.  The
boundary of a product is `∂ v × w + (-1)^p v × ∂ w`, an identity of chains of tuples, which holds
before any simplex is realised.

## Main definitions

* `TupleComplex.prodEdgeEdge`, `TupleComplex.prodEdgeTriangle`, `TupleComplex.prodTriangleEdge`,
  `TupleComplex.prodTriangleTriangle`: the products.

## Main results

* `TupleComplex.bdry_prodEdgeEdge`, `TupleComplex.bdry_prodEdgeTriangle`,
  `TupleComplex.bdry_prodTriangleEdge`, `TupleComplex.bdry_prodTriangleTriangle`: their
  boundaries.
-/

namespace TupleComplex

open Finsupp

variable {V W : Type*}

/-- Leaving out the first entry of a tuple. -/
theorem vecCons_comp_succAbove_zero {k : ℕ} (a : V) (f : Fin k → V) :
    Matrix.vecCons a f ∘ (0 : Fin (k + 1)).succAbove = f := by
  funext j
  simp

/-- Leaving out a later entry of a tuple. -/
theorem vecCons_comp_succAbove_succ {k : ℕ} (a : V) (f : Fin (k + 1) → V) (i : Fin (k + 1)) :
    Matrix.vecCons a f ∘ i.succ.succAbove = Matrix.vecCons a (f ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- The product of two edges: two triangles. -/
noncomputable def prodEdgeEdge (v : Fin 2 → V) (w : Fin 2 → W) : Chain (V × W) 3 :=
  single ![(v 0, w 0), (v 1, w 0), (v 1, w 1)] 1 - single ![(v 0, w 0), (v 0, w 1), (v 1, w 1)] 1

/-- The product of an edge and a triangle: three tetrahedra. -/
noncomputable def prodEdgeTriangle (v : Fin 2 → V) (w : Fin 3 → W) : Chain (V × W) 4 :=
  single ![(v 0, w 0), (v 1, w 0), (v 1, w 1), (v 1, w 2)] 1 -
    single ![(v 0, w 0), (v 0, w 1), (v 1, w 1), (v 1, w 2)] 1 +
    single ![(v 0, w 0), (v 0, w 1), (v 0, w 2), (v 1, w 2)] 1

/-- The product of a triangle and an edge: three tetrahedra. -/
noncomputable def prodTriangleEdge (v : Fin 3 → V) (w : Fin 2 → W) : Chain (V × W) 4 :=
  single ![(v 0, w 0), (v 1, w 0), (v 2, w 0), (v 2, w 1)] 1 -
    single ![(v 0, w 0), (v 1, w 0), (v 1, w 1), (v 2, w 1)] 1 +
    single ![(v 0, w 0), (v 0, w 1), (v 1, w 1), (v 2, w 1)] 1

/-- The product of two triangles: six simplices. -/
noncomputable def prodTriangleTriangle (v : Fin 3 → V) (w : Fin 3 → W) : Chain (V × W) 5 :=
  single ![(v 0, w 0), (v 1, w 0), (v 2, w 0), (v 2, w 1), (v 2, w 2)] 1 -
    single ![(v 0, w 0), (v 1, w 0), (v 1, w 1), (v 2, w 1), (v 2, w 2)] 1 +
    single ![(v 0, w 0), (v 1, w 0), (v 1, w 1), (v 1, w 2), (v 2, w 2)] 1 +
    single ![(v 0, w 0), (v 0, w 1), (v 1, w 1), (v 2, w 1), (v 2, w 2)] 1 -
    single ![(v 0, w 0), (v 0, w 1), (v 1, w 1), (v 1, w 2), (v 2, w 2)] 1 +
    single ![(v 0, w 0), (v 0, w 1), (v 0, w 2), (v 1, w 2), (v 2, w 2)] 1

/-- The boundary of the product of two edges: `∂ v × w - v × ∂ w`. -/
theorem bdry_prodEdgeEdge (v : Fin 2 → V) (w : Fin 2 → W) :
    bdry (V × W) 2 (prodEdgeEdge v w) =
      (single ![(v 1, w 0), (v 1, w 1)] 1 - single ![(v 0, w 0), (v 0, w 1)] 1) -
        (single ![(v 0, w 1), (v 1, w 1)] 1 - single ![(v 0, w 0), (v 1, w 0)] 1) := by
  simp only [prodEdgeEdge, map_sub, bdry_single,
    Fin.sum_univ_succ, Fin.sum_univ_zero, vecCons_comp_succAbove_zero, vecCons_comp_succAbove_succ]
  simp
  abel

/-- The boundary of the product of an edge and a triangle: `∂ v × w - v × ∂ w`. -/
theorem bdry_prodEdgeTriangle (v : Fin 2 → V) (w : Fin 3 → W) :
    bdry (V × W) 3 (prodEdgeTriangle v w) =
      (single ![(v 1, w 0), (v 1, w 1), (v 1, w 2)] 1 -
          single ![(v 0, w 0), (v 0, w 1), (v 0, w 2)] 1) -
        (prodEdgeEdge v ![w 1, w 2] - prodEdgeEdge v ![w 0, w 2] +
          prodEdgeEdge v ![w 0, w 1]) := by
  simp only [prodEdgeTriangle, prodEdgeEdge, map_sub, map_add, bdry_single,
    Fin.sum_univ_succ, Fin.sum_univ_zero, vecCons_comp_succAbove_zero, vecCons_comp_succAbove_succ]
  simp
  abel

/-- The boundary of the product of a triangle and an edge: `∂ v × w + v × ∂ w`. -/
theorem bdry_prodTriangleEdge (v : Fin 3 → V) (w : Fin 2 → W) :
    bdry (V × W) 3 (prodTriangleEdge v w) =
      (prodEdgeEdge ![v 1, v 2] w - prodEdgeEdge ![v 0, v 2] w + prodEdgeEdge ![v 0, v 1] w) +
        (single ![(v 0, w 1), (v 1, w 1), (v 2, w 1)] 1 -
          single ![(v 0, w 0), (v 1, w 0), (v 2, w 0)] 1) := by
  simp only [prodTriangleEdge, prodEdgeEdge, map_sub, map_add, bdry_single,
    Fin.sum_univ_succ, Fin.sum_univ_zero, vecCons_comp_succAbove_zero, vecCons_comp_succAbove_succ]
  simp
  abel

/-- The boundary of the product of two triangles: `∂ v × w + v × ∂ w`. -/
theorem bdry_prodTriangleTriangle (v : Fin 3 → V) (w : Fin 3 → W) :
    bdry (V × W) 4 (prodTriangleTriangle v w) =
      (prodEdgeTriangle ![v 1, v 2] w - prodEdgeTriangle ![v 0, v 2] w +
          prodEdgeTriangle ![v 0, v 1] w) +
        (prodTriangleEdge v ![w 1, w 2] - prodTriangleEdge v ![w 0, w 2] +
          prodTriangleEdge v ![w 0, w 1]) := by
  simp only [prodTriangleTriangle, prodEdgeTriangle, prodTriangleEdge, map_sub, map_add,
    bdry_single,
    Fin.sum_univ_succ, Fin.sum_univ_zero, vecCons_comp_succAbove_zero, vecCons_comp_succAbove_succ]
  simp
  abel

end TupleComplex
