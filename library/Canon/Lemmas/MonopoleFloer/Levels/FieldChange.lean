/-
Multiplication with continuous fields of linear maps, for a family of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CarriedFamilies
import Canon.Lemmas.MonopoleFloer.Levels.CutTerms

/-!
# Continuous fields of linear maps and the metric

A continuous field of linear maps acts on the square integrable sections over a slice.  The norm of
this operator is at most the largest norm of the linear maps.  If the metric moves, it stays the
same operator.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.norm_fieldTerm_le`: its norm.
* `FurtherProofs.MonopoleKnot.DataPath.norm_functionTerm_le`: the case of a function.
* `FurtherProofs.MonopoleKnot.DataPath.fieldTerm_sliceChange`: **it does not see the metric.**
-/

open FarTopology.InstantonClosed Manifold MeasureTheory UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The norm of the multiplication with a continuous field. -/
theorem SliceDatum.norm_fieldTerm_le {D : SliceDatum}
    {K : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {C : ℝ} (hC : ∀ y, ‖K y‖ ≤ C)
    (x : Completion (SmoothSection D.pairs)) : ‖D.fieldTerm K x‖ ≤ C * ‖x‖ := by
  obtain ⟨f, rfl⟩ := D.sliceLp.surjective x
  have := SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  have := SeibergWitten.secondCountableTopology_of_compact D.isLocalFrameOn
  have h1 := coeFn_fieldOp (frameVolume D.frame) K f
  rw [fieldTerm_sliceLp h1, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h1] with y hy
  rw [hy]
  exact (K y).le_of_opNorm_le (hC y) _

/-- Operators which correspond on a dense set. -/
private theorem apply_eq_of_dense {E H H' : Type*} [TopologicalSpace E] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup H'] [NormedSpace ℝ H'] {A : H ≃L[ℝ] H'}
    {L : E → H →L[ℝ] H} {L' : E → H' →L[ℝ] H'} (hL : Continuous L) (hL' : Continuous L') {D : Set E}
    (hD : Dense D) (h : ∀ K ∈ D, A.arrowCongr A (L K) = L' K) (K : E) (x : H) :
    L' K (A x) = A (L K x) := by
  have h1 := congrFun (((A.arrowCongr A).continuous.comp hL).ext_on hD hL' h) K
  exact (congrArg (fun X => X (A x)) h1).symm.trans (congrArg (fun x => A (L K x))
    (A.symm_apply_apply x))

/-- Smooth fields are dense in the continuous ones. -/
private theorem dense_contMDiff {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Dense {K : C(Y, F) | ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ K} := fun K => by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨g, hg, -⟩ := K.continuous.exists_contMDiff_approx (𝓡 3) ⊤
    (continuous_const (y := ε / 2)) fun _ => half_pos hε
  refine ⟨⟨g, g.contMDiff.continuous⟩, g.contMDiff, ?_⟩
  refine ((ContinuousMap.dist_le (half_pos hε).le).2 fun y => ?_).trans_lt (half_lt_self hε)
  exact (dist_comm _ _).trans_le (hg y).le

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- The norm of the multiplication with a function. -/
theorem norm_functionTerm_le {ϕ : C(Y, ℝ)} {C : ℝ} (hC : ∀ y, |ϕ y| ≤ C) (s : V)
    (x : Completion (SmoothSection (P.datum s).pairs)) : ‖P.functionTerm ϕ s x‖ ≤ C * ‖x‖ := by
  have h1 (y : Y) : ‖(ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) y‖ ≤ C :=
    (norm_smul_le (ϕ y) (1 : SpinorPair →L[ℝ] SpinorPair)).trans ((mul_le_mul (hC y)
      ContinuousLinearMap.norm_id_le (norm_nonneg _) ((abs_nonneg _).trans (hC y))).trans_eq
        (mul_one C))
  exact SliceDatum.norm_fieldTerm_le (D := P.datum s) h1 x

/-- **Multiplication with a continuous field** of linear maps does not depend on the metric. -/
theorem fieldTerm_sliceChange (s t : V) (K : C(Y, SpinorPair →L[ℝ] SpinorPair))
    (x : Completion (SmoothSection (P.datum s).pairs)) :
    (P.datum t).fieldTerm K (P.sliceChange s t x) = P.sliceChange s t ((P.datum s).fieldTerm K x) :=
  apply_eq_of_dense (P.datum s).fieldTerm.continuous (P.datum t).fieldTerm.continuous
    dense_contMDiff (fun _ hK => P.arrowCongr_fieldTerm hK s t) K x

end DataPath

end FurtherProofs.MonopoleKnot
