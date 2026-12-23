/-
The linearised monopole equations along a path of pairs which is read backwards.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.FreeLines
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine

/-!
# Opposite equations on paths

Let the linearised monopole equations be known along a path of pairs which is read backwards, in the
opposite frame and in another gauge.  Then the opposite operator on square integrable paths is the
linearised equation along the first path.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.oppositePath g V`: a variation along the first path, as a
  path in the opposite frame and in the gauge `g`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.inner_oppositePath`: **products** of variations.
* `FurtherProofs.MonopoleKnot.SliceDatum.isPairOperator_opposite`: **the opposite equations**.
-/

open Manifold MeasureTheory MonopoleFloer Set UniformSpace
open SeibergWitten SeibergWitten.VortexSurface
open FurtherProofs.InstantonKnot
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R T : PathOperator H}

/-- Values of operators which are read backwards. -/
private theorem backwardOperator_eq (hR : Function.Injective R) {f f₀ v w : SquarePaths H}
    (h1 : R f₀ = v) (h2 : T f₀ = -w) (hf : oppositeOperator R f = backwardPath v) :
    backwardOperator T f = backwardPath w := by
  have h3 : f₀ = -backwardPath f := by
    refine hR (h1.trans ?_)
    have h3 : -backwardPath (R (backwardPath f)) = backwardPath v := hf
    rw [map_neg, ← backwardPath_backwardPath v, ← h3, map_neg, backwardPath_backwardPath]
  have h4 : backwardOperator T f = backwardPath (T (backwardPath f)) := rfl
  rw [h4, ← neg_neg (backwardPath f), ← h3, map_neg, h2, neg_neg]

/-- Operators whose values are dense have injective adjoints. -/
private theorem injective_adjoint [CompleteSpace H] (h : DenseRange R) :
    Function.Injective (adjoint R) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
  refine h.induction_on (p := fun x => ⟪x, f⟫ = 0) f (isClosed_eq (by fun_prop) (by fun_prop))
    fun g => ?_
  rw [← ContinuousLinearMap.adjoint_inner_right, hf, inner_zero_right]

end Abstract

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Test fields read backwards, as paths. -/
private theorem backwardPath_squarePath {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    backwardPath (D.squarePath V) = D.squarePath fun t => V (-t) := by
  have hV' : IsTestField univ fun t => V (-t) :=
    ⟨hV.1.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
      hV.2.1.comp_homeomorph ((Homeomorph.neg ℝ).prodCongr (.refl D.Slice)), subset_univ _⟩
  obtain ⟨v, hv⟩ := exists_frameFields hV
  refine Lp.ext ?_
  filter_upwards [coeFn_backwardPath (D.squarePath V),
    coeFn_squarePath hV' (v := fun t => v (-t)) fun t => hv (-t),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (coeFn_squarePath hV hv)]
    with t h1 h2 h3
  rw [h1, h2, h3]

variable (D) in
/-- The variation `V` as a path in the opposite frame and in the gauge `g`. -/
def oppositePath (g : D.Slice → ℂ) (V : ℝ → D.Slice → SpinorPair) :
    SquarePaths (Completion (SmoothSection D.pairs)) :=
  D.squarePath fun t y => gaugePair (direction D.isLocalFrameOn D.field y) (g y) (flipPair (V t y))

variable {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
  {V W : ℝ → D.Slice → SpinorPair}
include hg

/-- Variations in another gauge are test fields. -/
private theorem isTestField_gaugePair (hV : IsTestField univ V) :
    IsTestField univ fun t y => gaugePair (direction D.isLocalFrameOn D.field y) (g y) (V t y) :=
  hV.gaugePair (he := D.isLocalFrameOn) (c := fun p => g p.2) D.contMDiff_field D.field_ne_zero
    (hg.1.comp contMDiff_snd) fun p => hg.2 p.2

/-- Variations read backwards, in the opposite frame and in another gauge. -/
theorem backwardPath_gaugePair (hV : IsTestField univ V) :
    backwardPath (D.squarePath fun t y =>
      gaugePair (direction D.isLocalFrameOn D.field y) (g y) (reversePair V t y)) =
        D.oppositePath g V := by
  rw [backwardPath_squarePath (isTestField_gaugePair hg hV.reversePair)]
  simp only [reversePair, neg_neg, oppositePath]

/-- Each test field is read backwards from another one. -/
private theorem exists_eq_gaugePair (hW : IsTestField univ W) : ∃ V, IsTestField univ V ∧
    W = fun t y => gaugePair (direction D.isLocalFrameOn D.field y) (g y) (reversePair V t y) := by
  refine ⟨_, (isTestField_gaugePair (inv_mem_gaugeGroup hg) hW).reversePair,
    funext₂ fun t y => ?_⟩
  rw [reversePair_reversePair]
  have h0 : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
  refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
  refine Eq.trans ?_ (spinorSMul_spinorSMul (direction_sq_add_sq_add_sq D.isLocalFrameOn D.field
    (D.field_ne_zero y)) _ _ _).symm
  rw [inv_mul_cancel₀ h0]
  simp [spinorSMul]

/-- Test fields are values of opposite operators on a dense set. -/
private theorem dense_oppositeOperator {R : PathOperator (Completion (SmoothSection D.pairs))}
    (h : Dense {f | ∃ W, IsTestField univ W ∧ R f = D.squarePath W}) :
    Dense {f | ∃ V, IsTestField univ V ∧ oppositeOperator R f = D.oppositePath g V} := by
  have h1 : Function.Surjective fun f : SquarePaths (Completion (SmoothSection D.pairs)) =>
      -backwardPath f := fun f => ⟨-backwardPath f, by simp⟩
  refine (h1.denseRange.dense_image (by fun_prop) h).mono ?_
  rintro _ ⟨f, ⟨W, hW, hf⟩, rfl⟩
  obtain ⟨V, hV, rfl⟩ := exists_eq_gaugePair hg hW
  exact ⟨V, hV, (oppositeOperator_neg_backwardPath R f).trans
    ((congrArg backwardPath hf).trans (backwardPath_gaugePair hg hV))⟩

variable (h : AreOpposite e D.frame u D.field 0 0)

include he h in
/-- **Products** of variations in the opposite frame. -/
theorem inner_oppositePath (hV : IsTestField univ V) (hW : IsTestField univ W) :
    ⟪D.oppositePath g V, D.oppositePath g W⟫ =
      ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
  have h1 {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
      IsTestField univ fun t y => flipPair (V t y) :=
    ⟨flipPair.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hV.1,
      hV.2.1.comp_left (map_zero flipPair), subset_univ _⟩
  refine (inner_squarePath (isTestField_gaugePair hg (h1 hV))
    (isTestField_gaugePair hg (h1 hW))).trans ?_
  rw [h.frameVolume he]
  refine integral_congr_ae (.of_forall fun p => ?_)
  let T : SpinorPair →ₗᵢ[ℝ] SpinorPair :=
    ⟨gaugePair (direction D.isLocalFrameOn D.field p.2) (g p.2),
      norm_gaugePair (he := D.isLocalFrameOn) D.field_ne_zero p.2 (hg.2 p.2)⟩
  exact (T.inner_map_map _ _).trans (flipPair.inner_map_map _ _)

section Operators

variable {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
include h

/-- The linearised equations at a test field which is read backwards. -/
private theorem pathHessian_opposite (hV : IsTestField univ V) (s : ℝ) :
    pathHessian D.isLocalFrameOn D.field s
        (fun t y => imQ ((gaugeField D.isLocalFrameOn D.field g (reverseField z t)).1 y))
        (fun t => (gaugeField D.isLocalFrameOn D.field g (reverseField z t)).2)
        (fun t y => gaugePair (direction D.isLocalFrameOn D.field y) (g y) (reversePair V t y)) =
      fun t y => -gaugePair (direction D.isLocalFrameOn D.field y) (g y) (reversePair
        (pathHessian he u s (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V) t y) := by
  funext t y
  have h1 := pathHessian_gaugePair (he := D.isLocalFrameOn) (θ := fun _ _ => 0)
    (A := fun t y => imQ ((reverseField z t).1 y)) (φ := fun t => (reverseField z t).2)
    (z := fun t => gaugeField D.isLocalFrameOn D.field g (reverseField z t)) D.contMDiff_field
    D.field_ne_zero contMDiff_const (fun t y => by simp [imQ]) hg
    (fun t => congrArg _ (gaugeField_imPart_imQ (reverseField z t)).symm)
    hV.reversePair.1 s t y
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h1
  have h2 : (fun t y => imQ ((reverseField z t).1 y)) = fun t y => -imQ ((z (-t)).1 y) :=
    funext fun t => funext fun y => imQ_neg ((z (-t)).1 y)
  have h3 := pathHessian_reversePair h (he := he) (he' := D.isLocalFrameOn) (s := s)
    (A := fun t y => imQ ((z t).1 y)) (φ := fun t => (z t).2) hV.1 t y
  rw [h1, h2, ← map_neg]
  exact congrArg _ h3

include hz

/-- Operators which are the linearised equations on test fields, read backwards. -/
private theorem backwardOperator_apply {R T : PathOperator (Completion (SmoothSection D.pairs))}
    (hR : Function.Injective R) {s : ℝ} (hT : ∀ W, IsTestField univ W → ∃ f, R f = D.squarePath W ∧
      ‖T f - D.squarePath (pathHessian D.isLocalFrameOn D.field s
        (fun t y => imQ ((gaugeField D.isLocalFrameOn D.field g (reverseField z t)).1 y))
        (fun t => (gaugeField D.isLocalFrameOn D.field g (reverseField z t)).2) W)‖ ≤
          2 * 0 * ‖R f‖) (hV : IsTestField univ V)
    {f : SquarePaths (Completion (SmoothSection D.pairs))}
    (hf : oppositeOperator R f = D.oppositePath g V) : backwardOperator T f = D.oppositePath g
      (pathHessian he u s (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V) := by
  have hu : u = fun y => -D.field y := h.symm.field
  have hW : IsTestField univ
      (pathHessian he u s (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V) :=
    IsTestField.pathHessian (he := he) (hu ▸ D.contMDiff_field.neg_section)
      (fun y => hu ▸ neg_ne_zero.2 (D.field_ne_zero y)) (A := fun t y => imQ ((z t).1 y))
      (φ := fun t => (z t).2) (imQCLM.contMDiff.comp hz.1) hz.2 hV s
  obtain ⟨f₀, h1, h2⟩ := hT _ (isTestField_gaugePair hg hV.reversePair)
  rw [pathHessian_opposite hg h (he := he) hV, mul_zero, zero_mul, norm_le_zero_iff,
    sub_eq_zero] at h2
  have h3 := quaternionLp_smul
    (IsTestField.isCompactPath (isTestField_gaugePair hg hW.reversePair)) (-1)
  simp only [neg_one_smul] at h3
  rw [← backwardPath_gaugePair hg hW]
  exact backwardOperator_eq (H := Completion (SmoothSection D.pairs)) hR h1
    (h2.trans ((congrArg D.paths h3).trans (map_neg D.paths _)))
      (hf.trans (backwardPath_gaugePair hg hV).symm)

/-- **The linearised equations along a path which is read backwards** have an opposite operator.  It
is the linearised equation along the first path. -/
theorem isPairOperator_opposite
    (hp : IsSmoothFamily fun t => gaugeField D.isLocalFrameOn D.field g (reverseField z t))
    {a : MonopoleFloer.Field D.Slice} (ha : D.perturbation = fun _ => a) {β : D.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) {b : ℝ →ᵇ D.ZeroTerm}
    (hb : ∀ t, b t = β - D.limitTerm (isSmoothField_slice hp (-t))) :
    IsPairOperator he u (D.oppositePath g) (oppositeOperator (D.green β)) b
      (fun t y => imQ ((z t).1 y)) fun t => (z t).2 := by
  obtain ⟨B, hB, hb'⟩ : ∃ B : ℝ →ᵇ D.ZeroTerm,
      (∀ t, B t = D.limitTerm (isSmoothField_slice hp t)) ∧
        ∀ t, b t = -(B - .const ℝ β) (-t) := by
    refine ⟨.const ℝ β - b.compContinuous ⟨Neg.neg, continuous_neg⟩, fun t => ?_, fun t => ?_⟩
    · have h1 : β - b (-t) = D.limitTerm (isSmoothField_slice hp t) := by
        simp only [hb, neg_neg, sub_sub_cancel]
      exact h1
    · have h1 : b t = -(β - b (- -t) - β) := by
        rw [neg_neg]
        abel
      exact h1
  have hq (t : ℝ) (k : MonopoleFloer.Field D.Slice) (_ : IsSmoothField k) :
      fieldNorm D.frame 0 (fieldDerivative (D.perturbation - fun _ => a) ![k]
        (gaugeField D.isLocalFrameOn D.field g (reverseField z t))) ≤
          0 * fieldNorm D.frame 0 k := by
    have h1 : D.perturbation - (fun _ => a) = fun _ => 0 := by
      rw [ha, sub_self]
      rfl
    rw [h1, fieldDerivative_const_succ, fieldNorm_zero_right, zero_mul]
  refine ⟨dense_oppositeOperator hg (dense_green hβ), fun hV hf => ?_, ?_, fun hV hf => ?_⟩
  · rw [greenOperator_oppositeOperator hb']
    exact backwardOperator_apply hg h hz (injective_green hβ)
      (fun W hW => exists_norm_greenOperator_sub_le hp hB hq hβ hW) hV hf
  · rw [adjoint_oppositeOperator]
    exact dense_oppositeOperator hg (dense_adjoint_green hβ)
  · rw [greenOperator_adjoint_oppositeOperator hb']
    rw [adjoint_oppositeOperator] at hf
    exact backwardOperator_apply hg h hz (injective_adjoint (denseRange_green hβ))
      (fun W hW => exists_norm_greenOperator_adjoint_sub_le hp hB hq hβ hW) hV hf

end Operators

end FurtherProofs.MonopoleKnot.SliceDatum
