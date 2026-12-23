/-
Operators of points over a cylinder which is read backwards.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.ReversedOperators

/-!
# Points of the blow-up over a cylinder which is read backwards

If the slice gets the opposite orientation, the part of order zero of the operator of a point
becomes the negative one.  Decaying paths run backwards.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.isPointTerm`: **the operators of points**.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.value_eq`: decaying paths.
-/

open MeasureTheory UniformSpace WithLp MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- Terms of order zero on the other side of an isometry. -/
private theorem neg_termCongr_apply {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] (U : S ≃ₗᵢ[ℝ] S')
    {β : Completion S →L[ℝ] Completion S} {x y : S} (h : β x = y) :
    (-termCongr U β) (U x) = ((-U y : S') : Completion S') := by
  rw [neg_apply, ← completionCongr_coe, termCongr_apply, h, completionCongr_coe,
    ← Completion.coe_neg]

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- The derivatives of triples which are read in the opposite frame. -/
private theorem deriv_slicePairReverse {s : D.Slice → SlicePair} (hs : D.pairs.IsSmooth s)
    (i : Fin 3) (y : D.Slice) : D.opposite.pairs.deriv i (fun y => slicePairReverse (s y)) y =
      -slicePairReverse (D.pairs.deriv i s y) := by
  let u (p : ℝ × D.Slice) : PairSpace := slicePair.symm (s p.2)
  have hu : D.spinc.pairs.IsSmooth u := D.isParallel_slicePair.symm.isSmooth hs.comp_snd
  have h0 : (fun p => slicePair (pairReverse (u (-p.1, p.2)))) =
      fun p : ℝ × D.Slice => slicePairReverse (s p.2) := funext fun p => by
    rw [slicePair_pairReverse, slicePair.apply_symm_apply]
  have h1 : (fun p => slicePair (u p)) = fun p : ℝ × D.Slice => s p.2 :=
    funext fun p => slicePair.apply_symm_apply _
  have h2 := D.isParallel_slicePair.deriv (hu.isDiffAt (-0, y)) i.succ
  have h3 := D.opposite.isParallel_slicePair.deriv ((isSmooth_reverse hu).isDiffAt (0, y)) i.succ
  have h4 := MetricBundle.cylinder_deriv_succ (hs.comp_snd.isDiffAt (-0, y)) i
  have h5 := D.opposite.isParallel_slicePair.isSmooth (isSmooth_reverse hu)
  have h6 := MetricBundle.cylinder_deriv_succ (h5.isDiffAt (0, y)) i
  refine (congrArg (D.opposite.pairs.deriv i · y) (funext fun y => congrFun h0 (0, y))).symm.trans
    (h6.symm.trans (h3.trans ((congrArg slicePair (deriv_reverse hu i.succ (0, y))).trans ?_)))
  rw [map_neg, slicePair_pairReverse]
  exact congrArg (fun q => -slicePairReverse q) (h2.symm.trans
    ((congrArg (D.pairs.cylinder.deriv i.succ · (-0, y)) h1).trans h4))

variable {U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.opposite.pairs}
  {a : D.spinc.pairs.jets ≃L[ℝ] D.opposite.spinc.pairs.jets}
  {b : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ]
    Lp PairSpace 2 D.opposite.metric.cylinder.volume} (h : D.IsReversal U a b)

include h

/-- The operator of Dirac type. -/
theorem IsReversal.operator_apply (s : SmoothSection D.pairs) :
    D.opposite.isParallelSymbol_slicePairSymbol.operator (U s) =
      -U (D.isParallelSymbol_slicePairSymbol.operator s) := by
  refine DFunLike.ext _ _ fun y => ?_
  have h1 : ⇑(U s) = fun y => slicePairReverse (s y) := funext (h.section_apply s)
  have h2 (i : Fin 3) (q : SlicePair) :
      slicePairSymbol i (slicePairReverse q) = slicePairReverse (slicePairSymbol i q) := by
    rw [slicePairSymbol_apply, slicePairSymbol_apply]
    exact ofLp_injective 2 (Prod.ext (map_neg (hessianMap i) q.fst) rfl)
  refine (IsParallelSymbol.operator_apply _ _ y).trans (Eq.trans ?_ (congrArg Neg.neg
    ((h.section_apply _ y).trans (congrArg slicePairReverse
      (D.isParallelSymbol_slicePairSymbol.operator_apply s y)))).symm)
  rw [h1, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deriv_slicePairReverse s.isSmooth, map_neg, h2]

/-- Triples which are read in the opposite frame. -/
private theorem IsReversal.sectionEquiv_eq {v : FrameFields D.isLocalFrameOn SpinorPair}
    {w : FrameFields D.opposite.isLocalFrameOn SpinorPair}
    (hw : extendedSection.symm ⇑w = oppositeExtended (extendedSection.symm ⇑v)) :
    D.opposite.sectionEquiv w = U (D.sectionEquiv v) := by
  refine DFunLike.ext _ _ fun y => Eq.trans ?_ (h.section_apply _ y).symm
  show D.opposite.toSection (extendedSection.symm ⇑w) y =
    slicePairReverse (D.toSection (extendedSection.symm ⇑v) y)
  rw [hw, toSection_opposite]

/-- **The operators of points** over the cylinder which is read backwards. -/
theorem IsReversal.isPointTerm {c : BlownUp D.Slice} {β : D.ZeroTerm} (hβ : D.IsPointTerm c β) :
    D.opposite.IsPointTerm (oppositePoint c) (-termCongr U β) := fun v' => by
  let v : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk _ (extendedSection (oppositeExtended (extendedSection.symm ⇑v')))
      (contMDiff_extendedSection (isSmoothExtended_opposite (isSmoothExtended_symm v'.contMDiff)))
  have hv : extendedSection.symm ⇑v' = oppositeExtended (extendedSection.symm ⇑v) :=
    ((congrArg oppositeExtended (extendedSection.symm_apply_apply _)).trans
      (oppositeExtended_oppositeExtended _)).symm
  obtain ⟨w, hw, h1⟩ := hβ v
  let w' : FrameFields D.opposite.isLocalFrameOn SpinorPair :=
    .mk _ (extendedSection (oppositeExtended (extendedSection.symm ⇑w)))
      (contMDiff_extendedSection (isSmoothExtended_opposite (isSmoothExtended_symm w.contMDiff)))
  have hw' : extendedSection.symm ⇑w' = oppositeExtended (extendedSection.symm ⇑w) :=
    extendedSection.symm_apply_apply _
  refine ⟨-w', ?_, ?_⟩
  · rw [hv, D.areOpposite.extendedHessian D.isLocalFrameOn D.opposite.isLocalFrameOn, map_neg]
    refine congrArg Neg.neg (congrArg (fun x => extendedSection (oppositeExtended x)) ?_)
    exact (LinearEquiv.symm_apply_eq _).2 hw
  · have h2 : D.opposite.sectionEquiv (-w') = -U (D.sectionEquiv w) :=
      (map_neg D.opposite.sectionEquiv w').trans (congrArg Neg.neg (h.sectionEquiv_eq hw'))
    have h3 : D.opposite.sectionEquiv v' = U (D.sectionEquiv v) := h.sectionEquiv_eq hv
    have h4 := (congrArg D.opposite.isParallelSymbol_slicePairSymbol.operator h3).trans
      (h.operator_apply (D.sectionEquiv v))
    refine (congrArg (fun s : SmoothSection D.opposite.pairs => (-termCongr U β) s) h3).trans
      ((neg_termCongr_apply U h1).trans (congrArg _ ?_))
    exact ((congrArg Neg.neg (map_sub U _ _)).trans (neg_sub' _ _)).trans
      (congrArg₂ (· - ·) h2 h4).symm

/-- **Decaying paths** as square integrable sections over the cylinder which is read backwards. -/
theorem IsReversal.value_eq {v : decayingPaths D.Slice} {w : decayingPaths D.opposite.Slice}
    (hw : (w : ExtendedPath D.Slice) = reverseExtended v) : D.opposite.decayingSpaces.value w =
      D.opposite.pairLp (b (D.pairLp.symm (D.decayingSpaces.value v))) := by
  refine D.opposite.pairs.sliceEquiv.injective (Lp.ext ?_)
  have h0 (t : ℝ) : pathsCongr D.opposite.sectionEquiv (slowSections D.opposite.isLocalFrameOn 0 ∘ₗ
      Submodule.inclusion (inf_le_left : decayingPaths D.Slice ≤ slowPaths D.Slice 0)) w t =
        U (pathsCongr D.sectionEquiv (slowSections D.isLocalFrameOn 0 ∘ₗ
          Submodule.inclusion (inf_le_left : decayingPaths D.Slice ≤ slowPaths D.Slice 0)) v
            (-t)) :=
    h.sectionEquiv_eq ((extendedSection.symm_apply_apply _).trans ((congrFun hw t).trans
      (congrArg oppositeExtended (extendedSection.symm_apply_apply _).symm)))
  filter_upwards [(isSquareSpace_decayingPaths (D := D.opposite)).coeFn_sliceEquiv_value
    contDiff_const w, h.coeFn_sliceEquiv (D.decayingSpaces.value v),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      ((isSquareSpace_decayingPaths (D := D)).coeFn_sliceEquiv_value contDiff_const v)]
    with t h1 h2 h3
  refine h1.trans (Eq.trans ?_ ((congrArg (completionCongr U) h3).symm.trans h2.symm))
  rw [Real.exp_zero, one_smul, one_smul, completionCongr_coe, h0]

end FurtherProofs.MonopoleKnot.SliceDatum
