/-
The Dirac operator with the perturbation on the blow-up as an operator on sections.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.MeanTerm
import Canon.Lemmas.MonopoleFloer.BlownUp.PointHessian
import Canon.Lemmas.MonopoleFloer.PairValue

/-!
# The Dirac operator on the blow-up

The spinor part of the gradient at a point `(a, r, φ)` of the blow-up is the value at `φ` of an
operator on sections: the sum of the Dirac operator and of the mean of the derivatives of the
perturbation.  Its derivative along a variation of the point is the value of such an operator, too.

## Main definitions

* `MonopoleFloer.spinorOperator hn M hc`: the operator of the point `c`.
* `MonopoleFloer.diracTerm hn M N hc`: the operator that gives the derivatives at `c`.

## Main results

* `MonopoleFloer.extendedSection_spinorGradient`: the spinor part of the gradient.
* `MonopoleFloer.hasDerivAt_diracTerm`: its derivative.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot Module UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {c : BlownUp Y}

/-- Taking the spinor part keeps the spinor. -/
theorem snd_spinorPart (v : FrameFields e.isFrame SpinorPair) (y : Y) :
    (spinorPart e v y).snd = (v y).snd := by
  rw [spinorPart, fieldMul_apply]
  rfl

/-- The derivative of the free gradient in the direction of the spinor. -/
theorem snd_fieldDerivative_spinor
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    (hc : IsSmoothField (c.form, c.spinor)) (r : ℝ) (y : Y) :
    (fieldDerivative (gradient e.isFrame u 0) ![((0, c.spinor) : Field Y)]
      (c.form, r • c.spinor)).2 y = diracOperator e.isFrame u c.form c.spinor y := by
  have h0 : IsSmoothField ((c.form, r • c.spinor) : Field Y) :=
    ⟨hc.1, (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  have h1 := ((isSmoothMap_gradient hn isSmoothMap_zero).hasDerivAt_line h0
    (h := (0, c.spinor)) ⟨contMDiff_const, hc.2⟩ y).2
  have h2 : HasDerivAt (fun s : ℝ => (r + s) • diracOperator e.isFrame u c.form c.spinor y)
      (diracOperator e.isFrame u c.form c.spinor y) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add r).smul_const _).congr_deriv (one_smul ℝ _)
  refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))
  have h3 : ((c.form, r • c.spinor) : Field Y) + s • (0, c.spinor) =
      (c.form, (r + s) • c.spinor) := Prod.ext (by simp) (by simp [add_smul])
  beta_reduce
  rw [h3, ← diracOperator_smul _ _ hc.2]
  exact add_zero _

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The Dirac operator and the perturbation on the blow-up at the point `c`. -/
def spinorOperator (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    (M : FrameFields e.isFrame SpinorPair → End ℝ (FrameFields e.isFrame SpinorPair))
    (hc : IsSmoothField (c.form, c.spinor)) : End ℝ (FrameFields e.isFrame SpinorPair) :=
  spinorPart e * (sliceOperator hn isSmoothMap_zero (isSmoothField_blowDown hc) +
    M (pairSection e.isFrame (isSmoothField_blowDown hc)))

/-- The derivative of the Dirac operator and the perturbation on the blow-up at the point `c`. -/
def diracTerm (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    (M : FrameFields e.isFrame SpinorPair → End ℝ (FrameFields e.isFrame SpinorPair))
    (N : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair →
      End ℝ (FrameFields e.isFrame SpinorPair)) (hc : IsSmoothField (c.form, c.spinor)) :
    End ℝ (FrameFields e.isFrame SpinorPair) :=
  let x := pairSection e.isFrame (isSmoothField_blowDown hc)
  let f := spinorField e hc.2
  spinorPart e * (sliceOperator hn isSmoothMap_zero hc +
    N x f * (fieldMul e (contMDiff_const (c := pairValue)) * stretch e f c.radius) +
      M x * spinorPart e)

/-- The rate at a point of the blow-up as an inner product of sections. -/
theorem rate_eq_inner (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor)
    {g : FrameFields e.isFrame SpinorPair}
    (hg : ⇑g = extendedSection (0, 0, spinorGradient e.isFrame u q c)) :
    rate e.isFrame u q c = ⟪spinorField e hφ, g⟫ := by
  refine Eq.trans ?_ (inner_tripleField (e := e) ⟨contMDiff_const, contMDiff_const, hφ⟩ g).symm
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact congrArg (⟪c.spinor z, ·⟫) (congrArg WithLp.snd (congrFun hg z)).symm

variable [T2Space Y] {T : End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T}
  (h : IsJetScale hT)
  {M : FrameFields e.isFrame SpinorPair → End ℝ (FrameFields e.isFrame SpinorPair)}
  {N N' : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair →
    End ℝ (FrameFields e.isFrame SpinorPair)} (hq : IsTame e.isFrame u q)
  (hM : IsMeanTerm hT (spinorPart e) (sectionMap hq.isSmoothMap) M N N') (hu0 : ∀ x, u x ≠ 0)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))

include h hM hu0 hn

/-- **The spinor part of the gradient on the blow-up** as a section. -/
theorem extendedSection_spinorGradient (hc : IsSmoothField (c.form, c.spinor)) :
    ⇑(spinorOperator hn M hc (spinorField e hc.2)) =
      extendedSection (0, 0, spinorGradient e.isFrame u q c) := by
  set f := spinorField e hc.2 with hf
  have h1 : spinorOperator hn M hc f =
      spinorPart e (sliceOperator hn isSmoothMap_zero (isSmoothField_blowDown hc) f) +
        spinorPart e (M (pairSection e.isFrame (isSmoothField_blowDown hc)) f) := by
    rw [spinorOperator, Module.End.mul_apply, LinearMap.add_apply, map_add]
  have h2 : ⇑(sliceOperator hn isSmoothMap_zero (isSmoothField_blowDown hc) f) =
      extendedSection (pairHessian e.isFrame u 0 c.blowDown (0, 0, c.spinor)) := by
    rw [coe_sliceOperator]
    exact congrArg (fun w => extendedSection (pairHessian e.isFrame u 0 c.blowDown w))
      (LinearEquiv.symm_apply_apply _ _)
  rw [h1, FrameFields.coe_add, spinorPart_eq h2,
    ← extendedSection_blownPerturbation hq hM hu0 hn hc h, ← map_add]
  refine congrArg extendedSection
    (Prod.ext (add_zero _) (Prod.ext (add_zero _) (funext fun y => ?_)))
  have h3 : (pairHessian e.isFrame u 0 c.blowDown (0, 0, c.spinor)).2.2 y =
      (fieldDerivative (gradient e.isFrame u 0) ![((0, c.spinor) : Field Y)] c.blowDown).2 y +
        (0 : ℝ) • spinorSMul (direction e.isFrame u y) Complex.I (c.blowDown.2 y) := rfl
  rw [zero_smul, add_zero] at h3
  exact congrArg (· + _) (h3.trans (snd_fieldDerivative_spinor hn hc c.radius y))

variable [ConnectedSpace Y]

/-- The derivative of the spinor part of the gradient on the blow-up. -/
theorem hasDerivAt_spinorGradient_move (hc : IsSmoothField (c.form, c.spinor)) {v : Tangent Y}
    (hv : IsSmoothField (v.1, v.2.2)) (y : Y) :
    HasDerivAt (fun s : ℝ => spinorGradient e.isFrame u q (c.move s v) y)
      ((fieldDerivative (gradient e.isFrame u 0) ![((v.1, v.2.2) : Field Y)]
          (c.form, c.spinor)).2 y +
        ((N (pairSection e.isFrame (isSmoothField_blowDown hc)) (spinorField e hc.2)
          (pairSection e.isFrame (isSmoothField_pushTangent hc hv)) +
            M (pairSection e.isFrame (isSmoothField_blowDown hc)) (spinorField e hv.2)) y).snd)
      0 := by
  have h1 := ((isSmoothMap_gradient hn isSmoothMap_zero).hasDerivAt_line hc hv y).2
  have h2 := (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_blownPerturbation hq hM hu0 hn hc h hv y)
  refine ((h1.add h2).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · exact congrArg (_ + ·) (snd_spinorPart _ y)
  · have h3 : (gradient e.isFrame u 0 ((c.form, c.spinor) + s • ((v.1, v.2.2) : Field Y))).2 y =
        diracOperator e.isFrame u (c.move s v).form (c.move s v).spinor y := add_zero _
    exact (congrArg (· + blownPerturbation q (c.move s v) y) h3).symm

/-- **The derivative of the spinor part of the gradient on the blow-up** along the variation of a
triple. -/
theorem hasDerivAt_diracTerm (hc : IsConfiguration e.toFun c) {w : Extended Y}
    {v : FrameFields e.isFrame SpinorPair} (hv : ⇑v = extendedSection w) (y : Y) :
    HasDerivAt (fun s : ℝ => spinorGradient e.isFrame u q (c.move s (toTangent e.toFun c w.2)) y)
      ((diracTerm hn M N hc.1 v y).snd -
        (toTangent e.toFun c w.2).2.1 • spinorGradient e.isFrame u q c y -
          w.1 y • spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y)) 0 := by
  have hw : IsSmoothExtended w := by
    rw [← extendedSection.symm_apply_apply w, ← hv]
    exact isSmoothExtended_symm v.contMDiff
  set τ := toTangent e.toFun c w.2
  have hτ : IsSmoothField (τ.1, τ.2.2) := (isTangent_toTangent e.isFrame hc hw.2).1
  refine (hasDerivAt_spinorGradient_move h hq hM hu0 hn hc.1 hτ y).congr_deriv ?_
  set X := pairSection e.isFrame (isSmoothField_blowDown hc.1)
  set f := spinorField e hc.1.2
  set K := pairSection e.isFrame (isSmoothField_pushTangent hc.1 hτ)
  set E := spinorField e hτ.2
  -- the pair below the variation
  have h1 : fieldMul e (contMDiff_const (c := pairValue)) (stretch e f c.radius v) = K := by
    refine FrameFields.ext' (fieldMul_pairValue (w := spread e.toFun c w) ?_)
    rw [extendedSection_spread ⟨contMDiff_const, contMDiff_const, hc.1.2⟩ hw,
      show tripleField e hw = v from FrameFields.ext' hv.symm]
    rfl
  -- the spinor
  have h2 : spinorPart e v = E + τ.2.1 • f := FrameFields.ext' (by
    rw [spinorPart_eq hv, FrameFields.coe_add, FrameFields.coe_smul]
    simp only [E, f, spinorField, tripleField, FrameFields.coe_mk, ← map_smul, ← map_add]
    refine congrArg extendedSection (Prod.ext (by simp) (Prod.ext (by simp) ?_))
    exact (sub_add_cancel _ _).symm)
  -- the free operator
  have hG := isSmoothMap_gradient (he := e.isFrame) hn isSmoothMap_zero
  have h3 : (sliceOperator hn isSmoothMap_zero hc.1 v y).snd =
      (fieldDerivative (gradient e.isFrame u 0) ![((τ.1, τ.2.2) : Field Y)]
        (c.form, c.spinor)).2 y + τ.2.1 • diracOperator e.isFrame u c.form c.spinor y +
          w.1 y • spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y) := by
    rw [coe_sliceOperator, hv, LinearEquiv.symm_apply_apply]
    have h4 : w.2 = (τ.1, τ.2.2) + τ.2.1 • ((0, c.spinor) : Field Y) :=
      Prod.ext (by simp [τ, toTangent]) (sub_add_cancel _ _).symm
    have h5 : fieldDerivative (gradient e.isFrame u 0) ![w.2] (c.form, c.spinor) =
        fieldDerivative (gradient e.isFrame u 0) ![((τ.1, τ.2.2) : Field Y)] (c.form, c.spinor) +
          τ.2.1 • fieldDerivative (gradient e.isFrame u 0) ![((0, c.spinor) : Field Y)]
            (c.form, c.spinor) := by
      have h6 : IsSmoothField ((0, c.spinor) : Field Y) := ⟨contMDiff_const, hc.1.2⟩
      have h7 := isSmoothField_add_smul (x := 0) ⟨contMDiff_const, contMDiff_const⟩ h6 τ.2.1
      rw [zero_add] at h7
      rw [h4]
      exact (hG.fieldDerivative_add hc.1 hτ h7).trans
        (congrArg _ (hG.fieldDerivative_smul hc.1 h6 _))
    change (fieldDerivative (gradient e.isFrame u 0) ![w.2] (c.form, c.spinor)).2 y +
      w.1 y • spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y) = _
    have h8 := snd_fieldDerivative_spinor hn hc.1 1 y
    rw [one_smul] at h8
    rw [h5, ← h8]
    rfl
  -- the perturbation
  have h4 : blownPerturbation q c y = (M X f y).snd := by
    have h5 := congrFun (extendedSection_blownPerturbation hq hM hu0 hn hc.1 h) y
    exact (congrArg WithLp.snd h5).trans (snd_spinorPart _ y)
  have h5 : diracTerm hn M N hc.1 v = spinorPart e (sliceOperator hn isSmoothMap_zero hc.1 v +
    N X f (fieldMul e (contMDiff_const (c := pairValue)) (stretch e f c.radius v)) +
      M X (spinorPart e v)) := rfl
  have h6 : spinorGradient e.isFrame u q c y = diracOperator e.isFrame u c.form c.spinor y +
      (M X f y).snd := congrArg (_ + ·) h4
  rw [h5, snd_spinorPart, h1, h2, h6, map_add, map_smul, FrameFields.coe_add, FrameFields.coe_add,
    FrameFields.coe_add, FrameFields.coe_add, FrameFields.coe_smul]
  simp only [Pi.add_apply, Pi.smul_apply, WithLp.add_snd, WithLp.smul_snd, h3]
  module

end MonopoleFloer
