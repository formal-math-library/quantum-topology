/-
The skew-adjacency matrix and the orientation of the surface.
-/
import Canon.Lemmas.Surface.IdealRealization.MirroredSmooth
import Canon.Surface.IdealTriangulation.SkewAdjacency

/-!
# The skew-adjacency matrix of the mirror image

The mirror image of an ideal triangulation has the same edges, and its faces list their sides in the
opposite order.  It is smooth for the reversed orientation of the surface, and its skew-adjacency
matrix is the negative one.

## Main results

* `Surface.IdealTriangulation.mirrored_skewAdjacency`
* `Surface.IdealTriangulation.IsSmooth.mirrored_skewAdjacency`
-/

namespace Surface.IdealTriangulation

/-- Listing the sides of every face in the opposite order changes the sign of the skew-adjacency
matrix. -/
theorem mirrored_skewAdjacency {S F E : Type*} [TopologicalSpace S] [Fintype F] [DecidableEq E]
    (T : IdealTriangulation S F E) : T.mirrored.skewAdjacency = -T.skewAdjacency := by
  have h : ∀ k : Fin 3, -k = 2 - k + 1 ∧ -(k + 1) = 2 - k := by decide
  ext i j
  simp only [skewAdjacency, Surface.skewAdjacency, Matrix.of_apply, Matrix.neg_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => Fintype.sum_equiv (Equiv.subLeft 2) _ _ fun k => ?_
  simp only [mirrored_side, (h k).1, (h k).2, Equiv.subLeft_apply, neg_sub]
  simp only [and_comm]

open scoped Manifold ContDiff in
/-- The skew-adjacency matrix belongs to the orientation of the surface: when a triangulation is
smooth for an orientation, its mirror image has the same edges, is smooth for the reversed
orientation, and has the negative matrix. -/
theorem IsSmooth.mirrored_skewAdjacency {S F E V H : Type*} [TopologicalSpace S] [Fintype F]
    [DecidableEq E] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
    {I : ModelWithCorners ℝ V H} [ChartedSpace H S] [IsManifold I ∞ S]
    {o : Manifold.Orientation I S} {T : IdealTriangulation S F E} (h : T.IsSmooth I o) :
    T.mirrored.skewAdjacency = -T.skewAdjacency ∧ T.mirrored.edgeSet = T.edgeSet ∧
      T.mirrored.IsSmooth I (-o) :=
  ⟨T.mirrored_skewAdjacency, funext T.mirrored_edgeSet, h.mirrored⟩

end Surface.IdealTriangulation
