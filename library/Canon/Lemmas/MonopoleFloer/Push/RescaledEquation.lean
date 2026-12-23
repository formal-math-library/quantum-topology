/-
The equation of monopoles in a global gauge, rescaled at a pair.
-/
import Canon.Lemmas.MonopoleFloer.Push.Rescaling
import Canon.Lemmas.MonopoleFloer.Reducible.FixedEquation

/-!
# The rescaled equation of monopoles

The equation of monopoles with a global gauge fixing is semilinear, and so is its rescaling at a
pair.  A radial term is added on this scale.

## Main definitions

* `MonopoleFloer.fixedMap`: the equation without its free part.
* `MonopoleFloer.rescaledMap`: the rescaled equation with a radial term, without its free part.
* `MonopoleFloer.radialDerivative e k φ ψ`: the derivative of the radial term.

## Main results

* `MonopoleFloer.coe_add_rescaledMap`, `MonopoleFloer.coe_add_rescaledTerm`: the rescaled equation
  and its linearisation.
* `MonopoleFloer.isSmoothFamilyTerm_rescaledMap`: it depends smoothly on the scale.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Equation

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : Field Y → Field Y} {χ : Y → ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hq : IsSmoothMap q)
  (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ)

/-- The terms that the equation of monopoles with the gauge fixing adds to the free operator. -/
def fixedMap (w : FrameFields e.isFrame SpinorPair) : FrameFields e.isFrame SpinorPair :=
  -(gradientSection hn hq w +
    (pairProjection e * freeOperator hn * pairProjection e + fixingTerm hn hχ) w)

/-- The derivatives of these terms. -/
def fixedTerm (w : FrameFields e.isFrame SpinorPair) : End ℝ (FrameFields e.isFrame SpinorPair) :=
  -(pairProjection e * pairTerm hn hq w * pairProjection e + fixingTerm hn hχ)

/-- The term of a section in terms of the extended Hessian. -/
private theorem fixedTerm_eq (w : FrameFields e.isFrame SpinorPair) :
    fixedTerm hn hq hχ w = -(pairProjection e *
      sliceOperator hn hq (isSmoothExtended_symm w.contMDiff).2 * pairProjection e +
        (pairProjection e * freeOperator hn * pairProjection e + fixingTerm hn hχ)) := by
  rw [fixedTerm, pairTerm, mul_add, add_mul, add_assoc]

/-- **The linearised equation** with the gauge fixing. -/
theorem coe_add_fixedTerm (w v : FrameFields e.isFrame SpinorPair) :
    ⇑(freeOperator hn v + fixedTerm hn hq hχ w v) = -extendedSection
      (fixedHessian e.isFrame u χ q (extendedSection.symm ⇑w).2 (extendedSection.symm ⇑v)) := by
  rw [fixedTerm_eq, LinearMap.neg_apply, ← sub_eq_add_neg, LinearMap.add_apply,
    sub_add_eq_sub_sub_swap, FrameFields.coe_sub, coe_freeOperator_sub hn hχ v, ← neg_add',
    coe_pairProjection_mul_sliceOperator, ← map_add]
  exact congrArg (fun z => -extendedSection z) (Prod.ext (add_zero _) (add_comm _ _))

variable {T : End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T}

/-- The derivatives of the terms in every order. -/
theorem hasDerivAt_fixedMap (h : IsJetScale hT) (n : ℕ)
    (w v : FrameFields e.isFrame SpinorPair) :
    HasDerivAt (fun t : ℝ => hT.embed n (fixedMap hn hq hχ (w + t • v)))
      (hT.embed n (fixedTerm hn hq hχ w v)) 0 := by
  set L := pairProjection e * freeOperator hn * pairProjection e + fixingTerm hn hχ with hL
  have h1 := hasDerivAt_gradientSection hn hq h n w v
  have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed n (L v))).const_add (hT.embed n (L w))
  rw [one_smul] at h2
  refine ((h1.add h2).neg.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
  · rw [fixedTerm_eq, ← map_add, ← map_neg]
    rfl
  · simp only [fixedMap, ← hL, Pi.neg_apply, Pi.add_apply, map_neg, map_add, map_smul, id]

/-- The derivatives depend smoothly on the section. -/
theorem isSmoothTerm_fixedTerm [T2Space Y] [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hq : IsTame e.isFrame u q) (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) :
    IsSmoothTerm hT (fixedTerm hn hq.isSmoothMap hχ) :=
  isSmoothTerm_neg_conj_add (isSmoothTerm_pairTerm hu hu0 hn hq hT)
    (fieldMul_mem_adjointableTerms (isJetScale_freeOperator hu hu0 hn hT) contMDiff_const)
    isSymmetric_pairProjection
    (add_mem (smulRight_mem_adjointableTerms _ _) (smulRight_mem_adjointableTerms _ _))
    (isSymmetric_fixingTerm hn hχ)

end Equation

/-- The part of a pair of quaternions that comes from a spinor. -/
def spinorValue : SpinorPair →L[ℝ] SpinorPair :=
  extendedValue.toContinuousLinearMap ∘L (ContinuousLinearMap.prod 0 (.prod 0
    (.snd ℝ _ ℍ[ℝ] ∘L .snd ℝ ℝ _))) ∘L extendedValue.symm.toContinuousLinearMap

/-- The derivative at `φ` in the direction `ψ` of the spinor `k (‖φ‖²) φ`. -/
def radialDerivative {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (k : ℝ → ℝ) (φ ψ : Y → ℍ[ℝ]) : Y → ℍ[ℝ] :=
  k (∫ y, ‖φ y‖ ^ 2 ∂frameVolume e) • ψ + (deriv k (∫ y, ‖φ y‖ ^ 2 ∂frameVolume e) *
    (2 * ∫ y, ⟪φ y, ψ y⟫ ∂frameVolume e)) • φ

section Rescaled

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

variable (e) in
/-- The projection to the sections that come from spinors. -/
def spinorProjection : End ℝ (FrameFields e.isFrame SpinorPair) :=
  fieldMul e (Z := fun _ => spinorValue) contMDiff_const

variable (e) in
/-- A smooth pair as a section. -/
def pairSection {y : Field Y} (hy : IsSmoothField y) : FrameFields e.isFrame SpinorPair :=
  .mk e.isFrame (extendedSection (0, y)) (contMDiff_extendedSection ⟨contMDiff_const, hy⟩)

/-- The triple of a pair as a section. -/
theorem symm_pairSection {y : Field Y} (hy : IsSmoothField y) :
    extendedSection.symm ⇑(pairSection e hy) = (0, y) :=
  extendedSection.symm_apply_apply _

/-- The values of the projection. -/
theorem coe_spinorProjection (v : FrameFields e.isFrame SpinorPair) :
    ⇑(spinorProjection e v) = extendedSection (0, 0, (extendedSection.symm ⇑v).2.2) :=
  rfl

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- Products of spinors as sections. -/
theorem inner_spinorProjection (v w : FrameFields e.isFrame SpinorPair) :
    ⟪spinorProjection e v, spinorProjection e w⟫ =
      ∫ y, ⟪(extendedSection.symm ⇑v).2.2 y, (extendedSection.symm ⇑w).2.2 y⟫
        ∂frameVolume e.toFun := by
  rw [FrameFields.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  refine (inner_extendedSection (0, 0, (extendedSection.symm ⇑v).2.2)
    (0, 0, (extendedSection.symm ⇑w).2.2) y).trans ?_
  simp

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : Field Y → Field Y} {χ : Y → ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hq : IsSmoothMap q)
  (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ) (k : ℝ → ℝ)

/-- The terms of the equation of monopoles with a radial term, rescaled at a section `w₀`. -/
def rescaledMap (w₀ : FrameFields e.isFrame SpinorPair) (t : ℝ)
    (w : FrameFields e.isFrame SpinorPair) : FrameFields e.isFrame SpinorPair :=
  (if t = 0 then fixedTerm hn hq hχ w₀ w else
    t⁻¹ • (fixedMap hn hq hχ (w₀ + t • w) - fixedMap hn hq hχ w₀)) +
      -k (‖spinorProjection e w‖ ^ 2) • spinorProjection e w

/-- The derivatives of the rescaled terms. -/
def rescaledTerm (w₀ : FrameFields e.isFrame SpinorPair) (t : ℝ)
    (z v : FrameFields e.isFrame SpinorPair) : FrameFields e.isFrame SpinorPair :=
  fixedTerm hn hq hχ (w₀ + t • z) v - (k (‖spinorProjection e z‖ ^ 2) • spinorProjection e v +
    (deriv k (‖spinorProjection e z‖ ^ 2) * (2 * ⟪spinorProjection e z, spinorProjection e v⟫)) •
      spinorProjection e z)

/-- **The rescaled equation.** -/
theorem coe_add_rescaledMap {t : ℝ} (ht : t ≠ 0) (w₀ w : FrameFields e.isFrame SpinorPair) :
    ⇑(freeOperator hn w + rescaledMap hn hq hχ k w₀ t w) = -extendedSection
      (fixingAdjoint e.isFrame u χ (extendedSection.symm ⇑w).2,
        t⁻¹ • (gradient e.isFrame u q
          ((extendedSection.symm ⇑w₀).2 + t • (extendedSection.symm ⇑w).2) -
            gradient e.isFrame u q (extendedSection.symm ⇑w₀).2) +
          fixingDirection e.isFrame u χ (extendedSection.symm ⇑w).1 +
            (0, k (∫ y, ‖(extendedSection.symm ⇑w).2.2 y‖ ^ 2 ∂frameVolume e.toFun) •
              (extendedSection.symm ⇑w).2.2)) := by
  set L := pairProjection e * freeOperator hn * pairProjection e + fixingTerm hn hχ
  have h1 : freeOperator hn w + rescaledMap hn hq hχ k w₀ t w = (freeOperator hn w - L w) -
      (t⁻¹ • (gradientSection hn hq (w₀ + t • w) - gradientSection hn hq w₀) +
        k (‖spinorProjection e w‖ ^ 2) • spinorProjection e w) := by
    have h2 : t⁻¹ • L (t • w) = L w := by rw [map_smul, inv_smul_smul₀ ht]
    simp only [rescaledMap, if_neg ht, fixedMap]
    rw [show pairProjection e * freeOperator hn * pairProjection e + fixingTerm hn hχ = L from rfl,
      ← h2, map_add]
    module
  have h3 : ‖spinorProjection e w‖ ^ 2 =
      ∫ y, ‖(extendedSection.symm ⇑w).2.2 y‖ ^ 2 ∂frameVolume e.toFun := by
    rw [← real_inner_self_eq_norm_sq, inner_spinorProjection]
    simp only [real_inner_self_eq_norm_sq]
  rw [h1, FrameFields.coe_sub, coe_freeOperator_sub hn hχ w, FrameFields.coe_add,
    FrameFields.coe_smul, FrameFields.coe_smul, FrameFields.coe_sub, h3, coe_spinorProjection,
    gradientSection, gradientSection, FrameFields.coe_mk, FrameFields.coe_mk, ← map_sub,
    ← map_smul, ← map_smul, ← map_add, ← neg_add', ← map_add]
  refine congrArg (fun z => -extendedSection z) (Prod.ext ?_ ?_)
  · simp
  · simp only [FrameFields.coe_add, FrameFields.coe_smul, map_add, map_smul, Prod.snd_add,
      Prod.smul_snd, Prod.snd_sub, Prod.smul_mk, smul_zero]
    abel

/-- **The linearised rescaled equation.** -/
theorem coe_add_rescaledTerm (w₀ : FrameFields e.isFrame SpinorPair) (t : ℝ)
    (z v : FrameFields e.isFrame SpinorPair) :
    ⇑(freeOperator hn v + rescaledTerm hn hq hχ k w₀ t z v) = -extendedSection
      (fixingAdjoint e.isFrame u χ (extendedSection.symm ⇑v).2,
        fieldDerivative (gradient e.isFrame u q) ![(extendedSection.symm ⇑v).2]
          ((extendedSection.symm ⇑w₀).2 + t • (extendedSection.symm ⇑z).2) +
            fixingDirection e.isFrame u χ (extendedSection.symm ⇑v).1 +
          (0, radialDerivative e.toFun k (extendedSection.symm ⇑z).2.2
            (extendedSection.symm ⇑v).2.2)) := by
  have h3 : ‖spinorProjection e z‖ ^ 2 =
      ∫ y, ‖(extendedSection.symm ⇑z).2.2 y‖ ^ 2 ∂frameVolume e.toFun := by
    rw [← real_inner_self_eq_norm_sq, inner_spinorProjection]
    simp only [real_inner_self_eq_norm_sq]
  have h4 : extendedSection.symm ⇑(w₀ + t • z) =
      extendedSection.symm ⇑w₀ + t • extendedSection.symm ⇑z := by
    rw [FrameFields.coe_add, FrameFields.coe_smul, map_add, map_smul]
  rw [rescaledTerm, ← add_sub_assoc, FrameFields.coe_sub, coe_add_fixedTerm, h3,
    inner_spinorProjection, FrameFields.coe_add (k _ • _), FrameFields.coe_smul,
    FrameFields.coe_smul, coe_spinorProjection, coe_spinorProjection, ← map_smul, ← map_smul,
    ← map_add, ← neg_add', ← map_add, h4]
  refine congrArg (fun z => -extendedSection z) (Prod.ext ?_ ?_)
  · simp [fixedHessian]
  · simp only [fixedHessian, Prod.snd_add, Prod.smul_snd, Prod.smul_mk, smul_zero, Prod.mk_add_mk,
      add_zero]
    rfl

/-- The derivatives of the rescaled map. -/
theorem hasDerivAt_rescaledMap {T : End ℝ (FrameFields e.isFrame SpinorPair)}
    {hT : SolvableOperator T} (h : IsJetScale hT) (hk : ContDiff ℝ ∞ k) (n : ℕ)
    (w₀ : FrameFields e.isFrame SpinorPair) (t : ℝ) (z v : FrameFields e.isFrame SpinorPair) :
    HasDerivAt (fun s : ℝ => hT.embed n (rescaledMap hn hq hχ k w₀ t (z + s • v)))
      (hT.embed n (rescaledTerm hn hq hχ k w₀ t z v)) 0 := by
  have h1 := (hasDerivAt_rescaled (hasDerivAt_fixedMap hn hq hχ h n) w₀ t z v).sub
    (hasDerivAt_radial (hT := hT) (J := spinorProjection e) (n := n) hk z v)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · rw [← map_sub]
    rfl
  · beta_reduce
    rw [rescaledMap, neg_smul, ← sub_eq_add_neg, map_sub]
    rfl

/-- The rescaled terms depend smoothly on the section and on the scale. -/
theorem isSmoothFamilyTerm_rescaledMap [T2Space Y] [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hq : IsTame e.isFrame u q) (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
    (hk : ContDiff ℝ ∞ k) (w₀ : FrameFields e.isFrame SpinorPair) :
    IsSmoothFamilyTerm hT (rescaledMap hn hq.isSmoothMap hχ k w₀) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨_, hJ, -⟩ := fieldMul_mem_adjointableTerms (e := e) (hT := hT) h
    (Z := fun _ => spinorValue) contMDiff_const
  exact (isSmoothFamilyTerm_rescaled (isSmoothTerm_fixedTerm hn hχ hu hu0 hq hT)
    (fun n _ => hasDerivAt_fixedMap hn hq.isSmoothMap hχ h n) w₀).add
      (isSmoothFamilyTerm_radial (J := spinorProjection e) (fun n => (hJ n).1) hk.neg)

end Rescaled

end MonopoleFloer
