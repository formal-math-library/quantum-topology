/-
The terms of order zero at nearby pairs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Affine

/-!
# Terms of order zero at nearby pairs

The part of order zero of the extended Hessian depends continuously on the pair, and it changes
little if a perturbation with a small derivative is added.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_limitTerm_sub_le`
-/

open Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FurtherProofs.InstantonKnot (SmoothSection)
open UniformSpace (Completion)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The terms of order zero at nearby pairs** are near each other, also for perturbations with a
small derivative. -/
theorem exists_norm_limitTerm_sub_le (D : SliceDatum) {w : MonopoleFloer.Field D.Slice}
    (hw : D.perturbation = fun _ => w) : ∃ C, ∀ {c : D.Change} {x x' : MonopoleFloer.Field D.Slice}
      (hx : IsSmoothField x) (hx' : IsSmoothField x') {δ η : ℝ},
      (∀ q, ‖x'.1 q - x.1 q‖ ≤ δ ∧ ‖x'.2 q - x.2 q‖ ≤ δ) →
      (∀ k, IsSmoothField k → fieldNorm D.frame 0 (fieldDerivative c.perturbation ![k] x') ≤
        η * fieldNorm D.frame 0 k) →
      ‖(show D.ZeroTerm from c.datum.limitTerm hx') - D.limitTerm hx‖ ≤ C * (δ + η) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  obtain ⟨C, hC, h1⟩ := exists_norm_sliceOperator_zero_sub_le D.contMDiff_field D.field_ne_zero hn
  refine ⟨C + 2, fun {c x x'} hx hx' δ η hδ hη => ?_⟩
  have h2 : 0 ≤ δ := (norm_nonneg _).trans (hδ (Classical.arbitrary _)).1
  have h3 : 0 ≤ η := nonneg_of_fieldNorm_le D.isLocalFrameOn hη
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine Completion.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
  obtain ⟨f, rfl⟩ := D.sectionEquiv.surjective v
  have h4 : sliceOperator hn D.isTame.smooth hx f = sliceOperator hn isSmoothMap_zero hx f :=
    FrameFields.ext' ((coe_sliceOperator_of_eq_const hw hn D.isTame.smooth hx f).trans
      (coe_sliceOperator_zero hn hx f).symm)
  have h5 : ((show D.ZeroTerm from c.datum.limitTerm hx') - D.limitTerm hx) (D.sectionEquiv f) =
      ((D.sectionEquiv (sliceOperator hn isSmoothMap_zero hx' f -
        sliceOperator hn isSmoothMap_zero hx f + perturbationOperator c.isTame.smooth hx' f) :
          SmoothSection D.pairs) : Completion (SmoothSection D.pairs)) := by
    have h6 : c.datum.hessian hx' (D.sectionEquiv f) =
        D.sectionEquiv (sliceOperator hn c.isTame.smooth hx' f) :=
      congrArg (fun g => D.sectionEquiv (sliceOperator hn c.isTame.smooth hx' g))
        (D.sectionEquiv.symm_apply_apply f)
    have h7 : D.hessian hx (D.sectionEquiv f) =
        D.sectionEquiv (sliceOperator hn isSmoothMap_zero hx f) :=
      (congrArg (fun g => D.sectionEquiv (sliceOperator hn D.isTame.smooth hx g))
        (D.sectionEquiv.symm_apply_apply f)).trans (congrArg D.sectionEquiv h4)
    have h8 : (show D.ZeroTerm from c.datum.limitTerm hx') (D.sectionEquiv f) =
        ((D.sectionEquiv (sliceOperator hn c.isTame.smooth hx' f) -
          D.isParallelSymbol_slicePairSymbol.operator (D.sectionEquiv f) :
            SmoothSection D.pairs) : Completion (SmoothSection D.pairs)) :=
      h6 ▸ c.datum.limitTerm_coe hx' (D.sectionEquiv f)
    rw [sub_apply, h8, D.limitTerm_coe hx, h7, ← Completion.coe_sub, sub_sub_sub_cancel_right,
      ← map_sub, sliceOperator_eq_add hn c.isTame.smooth, LinearMap.add_apply, add_sub_right_comm]
  rw [h5, Completion.norm_coe, Completion.norm_coe, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  refine (norm_add_le _ _).trans ((add_le_add (h1 hx hx' h2 hδ f)
    (norm_perturbationOperator_le c.isTame.smooth hx' h3 hη f)).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  nlinarith

end FurtherProofs.MonopoleKnot.SliceDatum
