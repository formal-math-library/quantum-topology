import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HalfMeasure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Left-invariant operators on the upper half-space

The similarities `v ↦ t • v + (x, y, 0)` act simply transitively on the upper half-space, and the
vector fields `t ∂ⱼ` are invariant under them. An operator of first order with constant
coefficients in this frame has a formal adjoint of the same kind for the measure `dx dy dt / t³`,
and hence weak images.

## Main results

* `Canon.FrameOperator.formalAdjoint`
* `Canon.FrameOperator.integral_inner_apply`
* `Canon.FrameOperator.IsWeakImage`
-/

noncomputable section

open Set Topology MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Canon

open EquivariantForm

/-- The derivative along the frame field `t ∂ⱼ`. -/
def frameDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : Fin 3) (f : Space → E)
    (v : Space) : E :=
  v 2 • fderiv ℝ f v (EuclideanSpace.single j 1)

/-- A smooth function with compact support in the upper half-space. -/
structure IsTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : Space → E) : Prop where
  contDiff : ContDiff ℝ ∞ ξ
  hasCompactSupport : HasCompactSupport ξ
  tsupport_subset : tsupport ξ ⊆ upperHalf

/-- An operator `f ↦ Σⱼ Aⱼ (t ∂ⱼ f) + B f` with constant coefficients `Aⱼ` and `B`. -/
structure FrameOperator (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The coefficients of the frame derivatives. -/
  lead : Fin 3 → E →L[ℝ] F
  /-- The coefficient of order zero. -/
  zeroth : E →L[ℝ] F

namespace FrameOperator

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The value of the operator. -/
def apply (T : FrameOperator E F) (f : Space → E) (v : Space) : F :=
  ∑ j, T.lead j (frameDeriv j f v) + T.zeroth (f v)

/-- The formal adjoint for the measure `dx dy dt / t³`. -/
def formalAdjoint (T : FrameOperator E F) : FrameOperator F E where
  lead j := -(ContinuousLinearMap.adjoint (T.lead j))
  zeroth := ContinuousLinearMap.adjoint T.zeroth + (2 : ℝ) • ContinuousLinearMap.adjoint (T.lead 2)

/-- In the weak sense `g` is the image of `f` under the operator. -/
def IsWeakImage (T : FrameOperator E F) (f : Space → E) (g : Space → F) : Prop :=
  ∀ ξ : Space → F, IsTest ξ →
    ∫ v, ⟪g v, ξ v⟫ ∂halfMeasure = ∫ v, ⟪f v, T.formalAdjoint.apply ξ v⟫ ∂halfMeasure

end FrameOperator

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Integration by parts in one direction of the frame. -/
theorem integral_frameDeriv_bilinear {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (B : E →L[ℝ] F →L[ℝ] G) {f : Space → E} {ξ : Space → F}
    (hf : ContDiffOn ℝ 1 f upperHalf) (hξ : IsTest ξ) (j : Fin 3) :
    ∫ v, B (frameDeriv j f v) (ξ v) ∂halfMeasure =
      ∫ v, B (f v) (-frameDeriv j ξ v + (if j = 2 then (2 : ℝ) else 0) • ξ v) ∂halfMeasure := by
  set p : Space →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3) with hp
  set e : Space := EuclideanSpace.single j 1
  set w : Space → F := fun v => (v 2 ^ 2)⁻¹ • ξ v with hw
  have hws : tsupport w ⊆ tsupport ξ := closure_mono (Function.support_smul_subset_right _ _)
  have hwc : HasCompactSupport w := hξ.hasCompactSupport.smul_left
  have hwd : ContDiff ℝ ∞ w := contDiff_of_tsupport_subset_upperHalf
    (((p.contDiff.contDiffOn.pow 2).inv fun v hv => pow_ne_zero _ (ne_of_gt hv)).smul
      hξ.contDiff.contDiffOn) (hws.trans hξ.tsupport_subset)
  have hU : ∀ v ∈ tsupport w, v ∈ upperHalf := fun v hv => hξ.tsupport_subset (hws hv)
  have hint : ∀ {a : Space → E} {b : Space → F}, ContinuousOn a upperHalf → Continuous b →
      tsupport b ⊆ tsupport w → Integrable fun v => B (a v) (b v) := by
    intro a b ha hb hbw
    have hs : Function.support (fun v => B (a v) (b v)) ⊆ Function.support b := fun v hv h0 =>
      hv (by simp [h0])
    have hsub : tsupport (fun v => B (a v) (b v)) ⊆ tsupport w := (closure_mono hs).trans hbw
    exact (continuous_of_tsupport_subset_upperHalf
      ((B.continuous.comp_continuousOn ha).clm_apply hb.continuousOn)
      fun v hv => hU v (hsub hv)).integrable_of_hasCompactSupport
        (hwc.of_isClosed_subset (isClosed_tsupport _) hsub)
  have hder : tsupport (fun v => fderiv ℝ w v e) ⊆ tsupport w :=
    (closure_mono fun v (hv : fderiv ℝ w v e ≠ 0) (h0 : fderiv ℝ w v = 0) =>
      hv (by simp [h0])).trans (tsupport_fderiv_subset ℝ)
  have hparts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume) (v := e)
    (B := B)
    (hint ((hf.continuousOn_fderiv_of_isOpen isOpen_upperHalf le_rfl).clm_apply continuousOn_const)
      hwd.continuous le_rfl)
    (hint hf.continuousOn ((hwd.continuous_fderiv (by simp)).clm_apply continuous_const) hder)
    (hint hf.continuousOn hwd.continuous le_rfl)
    (fun v hv => (hf.differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds (hU v hv)))
    (fun v _ => (hwd.differentiable (by simp)).differentiableAt)
  have hξ0 : ∀ v ∉ upperHalf, ξ v = 0 := fun v hv =>
    image_eq_zero_of_notMem_tsupport fun h => hv (hξ.tsupport_subset h)
  have hξ1 : ∀ v ∉ upperHalf, fderiv ℝ ξ v = 0 := fun v hv =>
    image_eq_zero_of_notMem_tsupport fun h =>
      hv (hξ.tsupport_subset (tsupport_fderiv_subset ℝ h))
  rw [integral_halfMeasure fun v hv => by simp [hξ0 v hv],
    integral_halfMeasure fun v hv => by simp [hξ0 v hv, frameDeriv, hξ1 v hv]]
  have hL : ∀ v, (v 2 ^ 3)⁻¹ • B (frameDeriv j f v) (ξ v) = B (fderiv ℝ f v e) (w v) := fun v => by
    rcases eq_or_ne (v 2) 0 with h | h
    · simp [frameDeriv, hw, h]
    · simp only [frameDeriv, hw, map_smul, smul_apply, smul_smul]
      congr 1
      field_simp
  rw [integral_congr_ae (ae_of_all _ hL), ← neg_eq_iff_eq_neg.2 hparts, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ upperHalf
  · have hv0 : v 2 ≠ 0 := ne_of_gt hv
    have h1 : HasFDerivAt (fun u : Space => (u 2 ^ 2)⁻¹)
        ((-((2 : ℕ) * v 2 ^ 1) / (v 2 ^ 2) ^ 2) • p) v := by
      have h0 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-((2 : ℕ) * v 2 ^ 1) / (v 2 ^ 2) ^ 2) (v 2) :=
        (hasDerivAt_pow 2 (v 2)).inv (pow_ne_zero _ hv0)
      have h1 := HasDerivAt.comp_hasFDerivAt (h₂ := fun x : ℝ => (x ^ 2)⁻¹) (f := fun u => p u) v h0
        p.hasFDerivAt
      exact h1
    have h2 := h1.smul ((hξ.contDiff.differentiable (by simp)) v).hasFDerivAt
    have he : p e = if j = 2 then 1 else 0 := by
      rcases eq_or_ne j 2 with rfl | hj
      · simp [hp, e]
      · simp [hp, e, hj, Ne.symm hj]
    show -(B (f v) (fderiv ℝ w v e)) = _
    rw [show fderiv ℝ w v = _ from h2.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, frameDeriv, map_add, map_smul, map_neg, smul_neg,
      neg_add_rev, smul_eq_mul, he, smul_smul, smul_add]
    have hc : (v 2 ^ 3)⁻¹ * v 2 = (v 2 ^ 2)⁻¹ := by field_simp
    rw [hc, add_comm]
    congr 1
    rw [← neg_smul]
    congr 1
    split_ifs <;> field_simp <;> simp
  · have : fderiv ℝ w v = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hv (hU v (tsupport_fderiv_subset ℝ h))
    simp [this, hξ0 v hv, hξ1 v hv, frameDeriv]

end

namespace FrameOperator

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The formal adjoint of the formal adjoint is the operator. -/
theorem formalAdjoint_formalAdjoint (T : FrameOperator E F) :
    T.formalAdjoint.formalAdjoint = T := by
  cases T
  simp [formalAdjoint]

/-- Integration by parts against a test function. -/
theorem integral_inner_apply (T : FrameOperator E F) {f : Space → E} {ξ : Space → F}
    (hf : ContDiffOn ℝ 1 f upperHalf) (hξ : IsTest ξ) :
    ∫ v, ⟪T.apply f v, ξ v⟫ ∂halfMeasure = ∫ v, ⟪f v, T.formalAdjoint.apply ξ v⟫ ∂halfMeasure := by
  set B : Fin 3 → E →L[ℝ] F →L[ℝ] ℝ := fun j => (innerSL ℝ).comp (T.lead j) with hB
  have hint : ∀ (a : Space → E) (b : Space → F) (C : E →L[ℝ] F →L[ℝ] ℝ),
      ContinuousOn a upperHalf → ContinuousOn b upperHalf → tsupport b ⊆ tsupport ξ →
      Integrable (fun v => C (a v) (b v)) halfMeasure := by
    intro a b C ha hb hs
    have hsub : tsupport (fun v => C (a v) (b v)) ⊆ tsupport ξ :=
      (closure_mono fun v (hv : C (a v) (b v) ≠ 0) (h0 : b v = 0) => hv (by simp [h0])).trans hs
    exact integrable_halfMeasure ((C.continuous.comp_continuousOn ha).clm_apply hb)
      (hsub.trans hξ.tsupport_subset)
      (hξ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsub)
  have h2 : ContinuousOn (fun v : Space => v 2) upperHalf :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn
  have hdf : ∀ j, ContinuousOn (frameDeriv j f) upperHalf := fun j => h2.smul
    ((hf.continuousOn_fderiv_of_isOpen isOpen_upperHalf le_rfl).clm_apply continuousOn_const)
  have hdξ : ∀ j, Continuous (frameDeriv j ξ) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.smul
      ((hξ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdξs : ∀ j (c : ℝ), tsupport (fun v => -frameDeriv j ξ v + c • ξ v) ⊆ tsupport ξ :=
    fun j c => closure_minimal (fun v hv => by
      by_contra h
      refine hv ?_
      have := image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_subset ℝ h')
      simp [frameDeriv, this, image_eq_zero_of_notMem_tsupport h]) (isClosed_tsupport _)
  have hl : ∀ v, ⟪T.apply f v, ξ v⟫ =
      ∑ j, B j (frameDeriv j f v) (ξ v) + (innerSL ℝ).comp T.zeroth (f v) (ξ v) := fun v => by
    simp [apply, hB, inner_add_left, sum_inner]
  have hr : ∀ v, ⟪f v, T.formalAdjoint.apply ξ v⟫ =
      ∑ j, B j (f v) (-frameDeriv j ξ v + (if j = 2 then (2 : ℝ) else 0) • ξ v) +
        (innerSL ℝ).comp T.zeroth (f v) (ξ v) := fun v => by
    simp [apply, formalAdjoint, hB, inner_add_right, inner_neg_right,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right, Finset.sum_add_distrib,
      apply_ite (inner ℝ (T.lead _ (f v))), Fin.sum_univ_three]
    ring
  have hone : ∀ j (c : ℝ), ContinuousOn (fun v => -frameDeriv j ξ v + c • ξ v) upperHalf :=
    fun j c => ((hdξ j).neg.add (hξ.contDiff.continuous.const_smul c)).continuousOn
  rw [funext hl, funext hr, integral_add, integral_add, integral_finsetSum, integral_finsetSum]
  · exact congrArg₂ _ (Finset.sum_congr rfl fun j _ =>
      integral_frameDeriv_bilinear (B j) hf hξ j) rfl
  · exact fun j _ => hint _ _ (B j) hf.continuousOn (hone j _) (hdξs j _)
  · exact fun j _ => hint _ _ (B j) (hdf j) hξ.contDiff.continuous.continuousOn le_rfl
  · exact integrable_finsetSum _ fun j _ =>
      hint _ _ (B j) hf.continuousOn (hone j _) (hdξs j _)
  · exact hint _ _ _ hf.continuousOn hξ.contDiff.continuous.continuousOn le_rfl
  · exact integrable_finsetSum _ fun j _ =>
      hint _ _ (B j) (hdf j) hξ.contDiff.continuous.continuousOn le_rfl
  · exact hint _ _ _ hf.continuousOn hξ.contDiff.continuous.continuousOn le_rfl

end FrameOperator

end Canon

end
