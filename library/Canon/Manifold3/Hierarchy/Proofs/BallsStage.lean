/-
Lists of balls are orientable irreducible stages.
-/
import Canon.Lemmas.Manifold3.IrreducibleHandlebody
import Canon.Manifold3.Hierarchy.Proofs.Plan
import Canon.Manifold3.Hierarchy.Proofs.SummandWitness
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples

/-!
# Balls as stages

Finitely many closed balls form an orientable irreducible 3-manifold; so does the space of a list
of balls, the last stage of a plan.

## Main results

* `NormalSurfaces.Haken.Hierarchy.stage_ballsList`.
-/

open Set Function Metric Topology Manifold3

namespace NormalSurfaces.Haken.Hierarchy

/-- The closed ball is orientable. -/
theorem isOrientableManifold_ball : Canon.IsOrientableManifold 3
    (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let U : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}
  have hU : IsOpen U := isOpen_lt continuous_subtype_val.norm continuous_const
  let v : U → EuclideanSpace ℝ (Fin 3) := fun x => x.1.1
  have hv : IsOpenEmbedding v := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have : range v = ball 0 1 := by
      ext y
      rw [mem_ball_zero_iff]
      exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2,
        fun h => ⟨⟨⟨y, mem_closedBall_zero_iff.2 h.le⟩, h⟩, rfl⟩⟩
    exact this ▸ isOpen_ball
  have : Nonempty U := ⟨⟨⟨0, by simp⟩, by show ‖(0 : EuclideanSpace ℝ (Fin 3))‖ < 1; simp⟩⟩
  refine Canon.isOrientableManifold_of_interior_chart
    Canon.isTopologicalManifoldWithBoundary_closedBall
    ((hv.toOpenPartialHomeomorph v).lift_openEmbedding hU.isOpenEmbedding_subtypeVal)
    fun x hx => ?_
  have hlt : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1 := by
    refine (mem_closedBall_zero_iff.1 x.2).lt_of_ne fun h => ?_
    exact (Canon.mem_manifoldBoundary_closedBall_iff.2 h) hx
  exact ⟨⟨x, hlt⟩, mem_univ _, rfl⟩

/-- **The space of a list of balls is an orientable irreducible manifold.** -/
theorem stage_ballsList : ∀ n, Canon.IsOrientableManifold 3 (tetrahedraSpace (ballsList n)) ∧
    Manifold3.IsIrreducible (tetrahedraSpace (ballsList n))
  | 0 => by
    have hemp : IsEmpty (tetrahedraSpace (ballsList 0)) := ⟨fun x => by
      obtain ⟨l, hl, -⟩ := mem_iUnion₂.1 x.2
      exact List.not_mem_nil hl⟩
    refine ⟨⟨⟨inferInstance, inferInstance, fun x => isEmptyElim x⟩, ∅,
      fun x => isEmptyElim x, fun _ he => he.elim⟩, fun c _ => ?_⟩
    exact isEmptyElim (c (⟨EuclideanSpace.single 0 1, by simp⟩, 0))
  | n + 1 => by
    obtain ⟨ho, hi⟩ := stage_ballsList n
    obtain ⟨j, -, -⟩ := exists_homeomorph_joinList (d := (4, [[1, 2, 3, 4]]))
      isTetrahedronList_one (isTetrahedronList_ballsList n)
    obtain ⟨b⟩ := nonempty_homeomorph_one
    have hb : Manifold3.IsIrreducible (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      fun _ hc => exists_ball_of_bicollar_closedBall finrank_euclideanSpace_fin hc
    have hb' := hb.of_isOpenEmbedding_of_isClosed_range b.symm.isOpenEmbedding
      b.symm.isClosedEmbedding.isClosed_range
    exact ⟨(isOrientableManifold_sum
        (isOrientableManifold_ball.of_homeomorph b) ho).of_homeomorph j,
      (hb'.sum hi).of_isOpenEmbedding_of_isClosed_range j.symm.isOpenEmbedding
        j.symm.isClosedEmbedding.isClosed_range⟩

end NormalSurfaces.Haken.Hierarchy
