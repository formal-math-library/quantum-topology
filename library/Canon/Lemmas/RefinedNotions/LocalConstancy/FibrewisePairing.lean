/-
Invariance of constant pairings under operators in every level of the next coordinate.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.Fibrewise
import Canon.Lemmas.RefinedNotions.LocalConstancy.SuperPairing

/-!
# Pairings under fibrewise operators

A constant pairing of fields on `ℝⁿ⁺¹` is the integral over the last coordinate of the pairings in
the levels.  So it is invariant under an operator in every level if the pairing of fields on `ℝⁿ` is
invariant under the operator.

## Main results

* `BVTheory.integral_joinPoint`: the integral over `ℝⁿ⁺¹` as an iterated integral.
* `BVTheory.isSymmetric_pairingFunctional_fibreOp`: the pairing is invariant.
-/

open MeasureTheory
open FurtherTheory.BVExamples (euclideanBundle)

noncomputable section

namespace BVTheory

variable {n k : ℕ}

/-- **Fubini**: integrals over `ℝⁿ⁺¹`, level by level. -/
theorem integral_joinPoint {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : Integrable f) :
    ∫ y, f y = ∫ t, ∫ x : EuclideanSpace ℝ (Fin n), f (joinPoint x t) := by
  let e : ℝ × EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm.trans
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)))
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
      (((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm _).comp
        ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin n))))
  have hej : ∀ q : ℝ × EuclideanSpace ℝ (Fin n), e q = joinPoint q.2 q.1 := fun q => by
    ext i
    induction i using Fin.lastCases <;>
      · simp [e, joinPoint, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
        rfl
  refine (he.integral_comp e.measurableEmbedding f).symm.trans
    ((integral_prod _ ((he.integrable_comp_emb e.measurableEmbedding).2 hf)).trans ?_)
  simp only [Function.comp_apply, hej]

variable {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- A level of a test array is a test array. -/
theorem IsTestKernel.levelKernel {s : Kernel (euclideanBundle (n + 1) E.degree) k}
    (hs : IsTestKernel s) (t : Fin k → ℝ) : IsTestKernel (levelKernel t s : Kernel E k) :=
  ⟨hs.1.levelKernel t, HasCompactSupport.intro (hs.2.image (continuous_pi fun i =>
    contDiff_initPoint.continuous.comp (continuous_apply i))) fun x hx =>
      image_eq_zero_of_notMem_tsupport (f := s) fun h => hx ⟨_, h, funext fun i => by simp⟩⟩

/-- **A constant pairing is invariant** under an operator in every level if it is under the
operator. -/
theorem isSymmetric_pairingFunctional_fibreOp {B : MultiOp E k} (hB : IsPolyDifferentialOperator B)
    {om : Matrix (Fin E.size) (Fin E.size) ℝ}
    (h : IsSymmetric (pairingFunctional volume (fun _ => om) B)) :
    IsSymmetric (pairingFunctional (E := euclideanBundle (n + 1) E.degree) volume (fun _ => om)
      (fibreOp B)) := by
  have hlev : ∀ s : Kernel (euclideanBundle (n + 1) E.degree) (k + 1), IsTestKernel s →
      pairingFunctional (E := euclideanBundle (n + 1) E.degree) volume (fun _ => om) (fibreOp B) s =
        ∫ t, pairingFunctional volume (fun _ => om) B (levelKernel (fun _ => t) s) := fun s hs => by
    refine (integral_joinPoint (hB.fibreOp.integrable_pairing om hs)).trans
      (integral_congr_ae (.of_forall fun t => integral_congr_ae (.of_forall fun x => ?_)))
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      congrArg (om a b * ·) ?_
    exact congrFun (congrFun (levelKernel_applyFirst B t s) fun _ => x) (Fin.append ![a] ![b])
  intro π s hs
  rw [hlev _ (FurtherNotions.ClassicalObservables.isTestKernel_reindex π hs), hlev _ hs]
  exact integral_congr_ae (.of_forall fun t => h π _ (hs.levelKernel _))

end BVTheory
