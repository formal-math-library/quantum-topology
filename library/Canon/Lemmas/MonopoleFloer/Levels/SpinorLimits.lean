/-
Large constant spinors give invertible operators over the cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Levels.GreenData
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Labels
import Canon.Lemmas.SeibergWitten.LargeField.FrameFamily
import Canon.Lemmas.SeibergWitten.VortexLine.ConstantSpinors

/-!
# Large constant spinors

For a family of data on a closed three-manifold the extended Hessian at a constant spinor has a part
of order zero which is the same for all data of the family.  If the spinor is large, then the
operators over the cylinder are invertible.  So these operators are ends which exist for all data of
a compact family, and which move continuously.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.spinorTerm`: the part of order zero.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_line_limitTerm`: extended Hessians which are
  bounded below.
* `FurtherProofs.MonopoleKnot.DataPath.arrowCongr_limitTerm`: the part of order zero at a pair.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isInvertible_line`: large constant spinors.
* `FurtherProofs.MonopoleKnot.DataPath.continuous_green_spinorTerm`: the Green operators.
-/

open Manifold MonopoleFloer SeibergWitten.LargeField Set UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}

/-- If the extended Hessian is bounded below, then its operator over the cylinder is invertible. -/
theorem isInvertible_line_limitTerm (hx : IsSmoothField x) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : SmoothSection D.pairs, c * ‖v‖ ≤ ‖D.hessian hx v‖) :
    (D.line (.const ℝ (D.limitTerm hx))).IsInvertible := by
  refine (isInvertible_line_iff _).2 (D.isParallelSymbol_slicePairSymbol.isInvertible_evolution
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol hc (isHyperbolic_of_isSymmetric
      (Q := D.hessian hx - D.isParallelSymbol_slicePairSymbol.operator) (D.limitTerm_coe hx)
        ((isSymmetric_hessian hx).sub
          (D.isParallelSymbol_slicePairSymbol.isSymmetric_operator inner_slicePairSymbol)) ?_))
  rw [add_sub_cancel]
  exact (isNormalPair_of_isSymmetric (isSymmetric_hessian hx) h).isPathBounded hc.le

/-- The part of order zero of the extended Hessian multiplies with the pair. -/
theorem hessian_sub_operator_apply {a : MonopoleFloer.Field D.Slice}
    (ha : D.perturbation = fun _ => a) (hx : IsSmoothField x) (v : SmoothSection D.pairs)
    (y : D.Slice) :
    (D.hessian hx v - D.isParallelSymbol_slicePairSymbol.operator v) y =
      slicePair (pairProduct (slicePair.symm (D.toSection (0, x) y)) (slicePair.symm (v y))) := by
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
  have h1 := hessian_eq hx (isSmoothExtended_symm v.contMDiff) y
  have h2 : fieldDerivative D.perturbation ![(extendedSection.symm ⇑v).2] x = 0 := by
    rw [ha, fieldDerivative_const_succ]
  have h3 : D.toSection (0, 0) y = 0 := congrFun (map_zero (⟨⟨D.toSection, D.toSection_add⟩,
    D.toSection_smul⟩ : Extended D.Slice →ₗ[ℝ] D.Slice → SlicePair)) y
  rw [h2, h3, add_zero] at h1
  rw [SmoothSection.coe_sub, Pi.sub_apply, D.isParallelSymbol_slicePairSymbol.operator_apply]
  exact sub_eq_iff_eq_add'.2 h1

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- Triples on the slice are the same sections for all data of the family. -/
theorem toSection_datum (s t : V) : (P.datum s).toSection = (P.datum t).toSection :=
  funext fun w => funext fun y => congrArg
    (fun E => slicePair (E (fun _ => w.1, fun _ => w.2) (0, y))) (P.pathEquiv_datum rfl s t)

/-- **The part of order zero of the extended Hessian** at a pair is the same for all data of the
family. -/
theorem arrowCongr_limitTerm (s t : V) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    (P.sliceChange s t).arrowCongr (P.sliceChange s t) ((P.datum s).limitTerm hx) =
      (P.datum t).limitTerm hx := by
  have key (w : SmoothSection (P.datum t).pairs) :
      P.sliceChange s t ((P.datum s).limitTerm hx ((P.sliceChange s t).symm (w : Completion _))) =
        (P.datum t).limitTerm hx (w : Completion _) := by
    obtain ⟨w', rfl⟩ := (P.datum t).sectionEquiv.surjective w
    have hw := isSmoothExtended_symm w'.contMDiff
    let v : SmoothSection (P.datum s).pairs :=
      .mk _ ((P.datum s).toSection (extendedSection.symm ⇑w')) ((P.datum s).isSmooth_toSection hw)
    have hv (y : Y) : (P.datum t).sectionEquiv w' y = v y :=
      congrFun (congrFun (P.toSection_datum s t) (extendedSection.symm ⇑w')).symm y
    have h1 : (P.sliceChange s t).symm ((P.datum t).sectionEquiv w' : Completion _) =
        (v : Completion _) := (P.sliceChange s t).symm_apply_eq.2 (P.sliceChange_coe hv).symm
    refine (congrArg (fun z => P.sliceChange s t ((P.datum s).limitTerm hx z)) h1).trans
      ((congrArg (P.sliceChange s t) ((P.datum s).limitTerm_coe hx v)).trans (Eq.trans ?_
        ((P.datum t).limitTerm_coe hx ((P.datum t).sectionEquiv w')).symm))
    refine P.sliceChange_coe fun y => ?_
    have h2 := SliceDatum.hessian_sub_operator_apply (D := P.datum t) rfl hx
      ((P.datum t).sectionEquiv w') y
    have h3 := SliceDatum.hessian_sub_operator_apply (D := P.datum s) rfl hx v y
    have h4 : (P.datum t).toSection (0, x) y = (P.datum s).toSection (0, x) y :=
      congrFun (congrFun (P.toSection_datum s t) (0, x)).symm y
    exact h2.trans ((congrArg₂ (fun a b => slicePair (pairProduct (slicePair.symm a)
      (slicePair.symm b))) h4 (hv y)).trans h3.symm)
  refine ContinuousLinearMap.ext fun w => Completion.induction_on w
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) key

/-- The part of order zero of the extended Hessian at the constant spinor `c`. -/
def spinorTerm (c : ℝ) (t : V) : (P.datum t).ZeroTerm :=
  have h : IsSmoothField ((0, fun _ => (c : ℍ[ℝ])) : MonopoleFloer.Field Y) :=
    ⟨contMDiff_const, contMDiff_const⟩
  (P.datum t).limitTerm h

/-- The part of order zero at a constant spinor is the same for all data of the family. -/
theorem arrowCongr_spinorTerm (c : ℝ) (s t : V) : (P.sliceChange s t).arrowCongr (P.sliceChange s t)
    (P.spinorTerm c s) = P.spinorTerm c t :=
  P.arrowCongr_limitTerm s t _

/-- **The Green operators at a constant spinor** depend continuously on the datum. -/
theorem continuous_green_spinorTerm (c : ℝ) (t : V) {Z : Type*} [TopologicalSpace Z] {s : Z → V}
    (hs : Continuous s)
    (hi : ∀ z, ((P.datum (s z)).line (.const ℝ (P.spinorTerm c (s z)))).IsInvertible) :
    Continuous fun z => operatorEquiv (P.sliceChange (s z) t)
      ((P.datum (s z)).green (P.spinorTerm c (s z))) :=
  P.continuous_green t hs (continuous_const.congr fun z => (P.arrowCongr_spinorTerm c (s z) t).symm)
    hi

/-- **At large constant spinors** the operators over the cylinder are invertible, with one constant
for a compact set of data. -/
theorem exists_forall_isInvertible_line {S : Set V} (hS : IsCompact S) : ∃ c₀ : ℝ, ∀ c ≥ c₀,
    ∀ t ∈ S, ((P.datum t).line (.const ℝ (P.spinorTerm c t))).IsInvertible := by
  borelize Y
  have hE : IsFrameFamily P.frame := ⟨P.frame 0, P.isLocalFrameOn 0, P.contMDiff_frame⟩
  have hd (t : V) := SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero
  have hn : IsSmoothFunctionFamily fun t y =>
      SeibergWitten.imQ (SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field y) :=
    SeibergWitten.imQCLM.contMDiff.comp ((isSmoothFunctionFamily_const (hd 0)).congr fun p =>
      (P.direction_datum p.1 p.2).trans (P.direction_datum 0 p.2).symm)
  obtain ⟨A, hA0, hA⟩ := exists_norm_le_of_isCompact hS fun p : Fin 3 × Fin 3 × Fin 3 =>
    hE.structureFunction P.isLocalFrameOn p.1 p.2.1 p.2.2
  obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_isCompact hS fun k => hE.frameDeriv hn k
  obtain ⟨c₀, h⟩ := SeibergWitten.VortexLine.exists_forall_norm_le_sliceOperator (Y := Y) (A + B)
  refine ⟨c₀, fun c hc t ht => SliceDatum.isInvertible_line_limitTerm _ one_pos fun v => ?_⟩
  obtain ⟨v, rfl⟩ := (P.datum t).sectionEquiv.surjective v
  have hx : IsSmoothField ((0, fun _ => (c : ℍ[ℝ])) : MonopoleFloer.Field Y) :=
    ⟨contMDiff_const, contMDiff_const⟩
  have h1 : (P.datum t).hessian hx ((P.datum t).sectionEquiv v) =
      (P.datum t).sectionEquiv (sliceOperator (hd t) (P.datum t).isTame.smooth hx v) :=
    congrArg (fun v => (P.datum t).sectionEquiv (sliceOperator _ _ hx v))
      ((P.datum t).sectionEquiv.symm_apply_apply v)
  have h2 := h (P.isLocalFrameOn t) (hd t) (P.datum t).field_ne_zero
    (fun i j k y => (hA (i, j, k) t ht y).trans (by linarith))
    (fun k y => (hB k t ht y).trans (by linarith)) (P.datum t).isTame.smooth rfl c hc hx v
  refine (one_mul _).trans_le ?_
  refine ((P.datum t).sectionEquiv.norm_map v).trans_le (h2.trans ?_)
  exact (((P.datum t).sectionEquiv.norm_map _).symm.trans (congrArg norm h1).symm).le

end DataPath

end FurtherProofs.MonopoleKnot
