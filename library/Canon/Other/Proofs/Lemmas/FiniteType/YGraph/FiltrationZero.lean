import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.StandardTubes

/-!
# The step zero of the Y-graph filtration

The empty family of Y-graphs in a homology sphere gives the class of the sphere.

## Main results

* `Canon.single_mem_yGraphFiltration_zero`
* `Canon.yGraphFiltration_zero_eq_top`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable (R : Type) [CommRing R]

/-- The class of a homology sphere is the bracket of its empty family of Y-graphs. -/
theorem single_mem_yGraphFiltration_zero (M : OrientedHomologySphere) :
    Finsupp.single M.toClass (1 : R) ∈ yGraphFiltration R 0 := by
  refine Submodule.subset_span ⟨M, fun i => i.elim0, fun c => c.1.elim0, fun _ => M,
    ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, _, YGraphModel.isStandardYGraphTubes_standardTubes,
      fun i => i.elim0⟩, fun S => ?_, ?_⟩
  · have : IsEmpty {c : Fin 0 × Bool × Fin 3 // c.1 ∈ S} := ⟨fun c => c.1.1.elim0⟩
    exact ⟨fun c => c.1.1.elim0, id, ⟨⟨isEmptyElim, fun i => isEmptyElim i, inferInstance⟩,
      isEmptyElim, isEmptyElim, fun i => isEmptyElim i, contMDiffOn_id, Set.injOn_id _, by simp,
      fun p _ => isOrientationPreserving_id M.orientation p, isEmptyElim,
      fun p _ h => absurd h (not_isBoundaryPoint p)⟩⟩
  · simp [surgeryAlternatingSum, Subsingleton.elim (default : Finset (Fin 0)) ∅]

/-- The Y-graph filtration begins with all formal sums of homology spheres. -/
theorem yGraphFiltration_zero_eq_top : yGraphFiltration R 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | single c r =>
    obtain ⟨M, rfl⟩ : ∃ M : OrientedHomologySphere, M.toClass = c := Quot.exists_rep c
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.smul_mem _ r (single_mem_yGraphFiltration_zero R M)

end Canon
