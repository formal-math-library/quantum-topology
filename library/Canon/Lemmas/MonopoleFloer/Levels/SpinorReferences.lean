/-
Large constant spinors as limits of operators which move with the data of a family.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceSigns
import Canon.Lemmas.MonopoleFloer.Levels.SpinorLimits

/-!
# Limits which move with the data

The part of order zero of the extended Hessian at a constant spinor does not depend on the data of a
family. At a large one the operators over the cylinder are invertible for all data of a compact set.
So there are limits of operators which move continuously with the data.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isMovingLimit`
-/

open MonopoleFloer Set UniformSpace
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The part of order zero of the extended Hessian is symmetric. -/
theorem SliceDatum.isSymmetric_limitTerm {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) : (D.limitTerm hx).toLinearMap.IsSymmetric := fun v w => by
  have h := (isSymmetric_hessian hx).sub
    (D.isParallelSymbol_slicePairSymbol.isSymmetric_operator inner_slicePairSymbol)
  have hc : Continuous (D.limitTerm hx) := (D.limitTerm hx).continuous
  refine Completion.induction_on₂ v w (isClosed_eq ((hc.comp continuous_fst).inner continuous_snd)
    (continuous_fst.inner (hc.comp continuous_snd))) fun v w => ?_
  show ⟪D.limitTerm hx v, (w : Completion _)⟫ = ⟪(v : Completion _), D.limitTerm hx w⟫
  rw [D.limitTerm_coe, D.limitTerm_coe, Completion.inner_coe, Completion.inner_coe]
  exact h v w

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Limits which move with the data** of a compact set: large spinors. -/
theorem DataPath.exists_isMovingLimit (P : DataPath Y V) {S : Set V} (hS : IsCompact S) :
    ∃ r : ∀ w : S, (P.datum w).Limit, P.IsMovingLimit (fun w : S => (w : V)) r ∧
      ∀ w, (r w).term.toLinearMap.IsSymmetric := by
  obtain ⟨c, hc⟩ := P.exists_forall_isInvertible_line hS
  have h1 : (fun _ : Y => (1 : ℍ[ℝ])) ≠ 0 := fun h =>
    one_ne_zero (congrFun h (Classical.arbitrary Y))
  refine ⟨fun w => .inl ⟨(⟨0, 0, fun _ => 1⟩, P.spinorTerm c w), h1, hc c le_rfl w w.2⟩, ?_,
    fun w => SliceDatum.isSymmetric_limitTerm _⟩
  exact continuous_const.congr fun w => (P.arrowCongr_spinorTerm c w 0).symm

end FurtherProofs.MonopoleKnot
