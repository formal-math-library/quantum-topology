/-
Vectors of normal disc numbers and the normal surface solution space.
-/
import Canon.Lemmas.ThreeDIndex.NormalVector
import Canon.Published3.NormalSurface.SolutionSpace

/-!
# Vectors of normal disc numbers and the solution space

Some proofs keep the numbers of triangles and the numbers of quadrilaterals of a normal surface in
two functions.  Together they are a weight on the types of normal discs
(`Published3.Links.discWeights`), and the numbers of points and of arcs, the matching equations and
the vector of edge weights are the official ones.

## Main results

* `Published3.Links.discsAtEdge_eq_points`: the numbers of points on the edges.
* `Published3.Links.arcsAtCorner_eq_arcs`: the numbers of arcs round the corners.
* `Published3.Links.isMatched_iff_mem_solutionSpace`: the matching equations.
* `Published3.Links.discWeights_weight`: the vector of edge weights is a solution class plus copies
  of the vertex links.
-/

open Finset TuraevViro TuraevViro.GluedTetrahedra

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The numbers of triangles and of quadrilaterals as one weight on the types of normal discs. -/
def discWeights (tri : T.Tet → Fin 4 → ℤ) (quad : T.Tet → Fin 3 → ℤ) : DiscWeights T ℤ := fun t =>
  Sum.elim (tri t) (quad t)

/-- **Points on an edge.** -/
theorem discsAtEdge_eq_points (tri : T.Tet → Fin 4 → ℤ) (quad : T.Tet → Fin 3 → ℤ) (t : T.Tet)
    (s : TetEdge) : discsAtEdge tri quad t s = (discWeights tri quad).points t s := by
  simp only [discsAtEdge, DiscWeights.points, discWeights, Sum.elim_inl, Sum.elim_inr,
    Finset.filter_ne', Finset.sum_erase_eq_sub (mem_univ _)]

/-- **Arcs round a corner.**  The corner and the vertex opposite to the face are different. -/
theorem arcsAtCorner_eq_arcs (tri : T.Tet → Fin 4 → ℤ) (quad : T.Tet → Fin 3 → ℤ) (t : T.Tet)
    {b u : Fin 4} (h : u ≠ b) :
    arcsAtCorner tri quad t b u = (discWeights tri quad).arcs t b u := by
  have : pairIndex u b = pairType b u := by
    revert h
    revert b u
    decide
  rw [arcsAtCorner, DiscWeights.arcs, this]
  rfl

/-- **The matching equations.** -/
theorem isMatched_iff_mem_solutionSpace {tri : T.Tet → Fin 4 → ℤ} {quad : T.Tet → Fin 3 → ℤ} :
    IsMatched tri quad ↔ discWeights tri quad ∈ solutionSpace T ℤ := by
  refine forall_congr' fun f => forall_congr' fun u => forall_congr' fun hu => ?_
  have hp : T.perm f u ≠ (T.side (f, true)).2 := by
    rw [← T.perm_apex f]
    exact (T.perm f).injective.ne hu
  rw [arcsAtCorner_eq_arcs tri quad _ hu, arcsAtCorner_eq_arcs tri quad _ hp, eq_comm]

open Classical in
/-- A sum over the edges of the triangulation, counted in one tetrahedron. -/
private theorem sum_mul_card (z : T.Edge → ℤ) (P : TetEdge → Prop) [DecidablePred P] (t : T.Tet) :
    ∑ e, z e * (#{s : TetEdge | T.edge t s = e ∧ P s} : ℤ) = ∑ s with P s, z (T.edge t s) := by
  rw [← sum_fiberwise (univ.filter P) (T.edge t)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2], sum_const, nsmul_eq_mul, mul_comm,
    filter_filter]
  simp only [and_comm]

private theorem solutionClass_inl (w : T.Tet → ℤ) (z : T.Edge → ℤ) (t : T.Tet) (a : Fin 4) :
    solutionClass w z t (.inl a) = w t + ∑ s : TetEdge with a ∈ s.1, z (T.edge t s) := by
  classical
  rw [← sum_mul_card z (fun s => a ∈ s.1) t]
  simp only [solutionClass, tetrahedralSolution, edgeSolution, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
  rw [sum_eq_single t] <;> simp +contextual [eq_comm]

private theorem solutionClass_inr (w : T.Tet → ℤ) (z : T.Edge → ℤ) (t : T.Tet) (j : Fin 3) :
    solutionClass w z t (.inr j) =
      -(w t + ∑ s : TetEdge with s.parameterIndex = j, z (T.edge t s)) := by
  classical
  rw [← sum_mul_card z (fun s => s.parameterIndex = j) t]
  simp only [solutionClass, tetrahedralSolution, edgeSolution, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Sum.elim_inr, mul_neg, sum_neg_distrib, neg_add, edgeCount]
  rw [sum_eq_single t] <;> simp +contextual [eq_comm]

/-- **The vector of edge weights.**  The vector of the edge weights `k`, the common values `ω` and
`n` vertex links at each cusp is the solution class with the coefficients `ω` at the tetrahedra and
`-k` at the edges, plus these vertex links. -/
theorem discWeights_weight (k : T.Edge → ℤ) (ω : T.Tet → ℤ) (n : ℤ) :
    discWeights (weightTri k ω n) (weightQuad k ω) =
      solutionClass ω (-k) + vertexLinks fun _ => n := by
  funext t i
  rcases i with a | j
  · rw [Pi.add_apply, Pi.add_apply, solutionClass_inl]
    simp [discWeights, weightTri, vertexLinks, sub_eq_add_neg]
  · rw [Pi.add_apply, Pi.add_apply, solutionClass_inr]
    simp [discWeights, weightQuad, vertexLinks, ThreeDIndex.edgeSum,
      sum_mul_edgeCount_eq_sum_tetEdge, sub_eq_add_neg, add_comm]

end Published3.Links
