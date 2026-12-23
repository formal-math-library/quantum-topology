/-
The terms of decoupled operators over a circle of flat connections.
-/
import Canon.Lemmas.MonopoleFloer.Decoupling.Boundary
import Canon.Lemmas.MonopoleFloer.Decoupling.CircleHessian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedLimits

/-!
# Parts of decoupled operators

At the points of the boundary of the blow-up the decoupled operator does not mix forms and spinors.
If the perturbation is a cosine on a circle of flat connections, its term of order zero on functions
and one-forms is minus the projection to the functions plus a multiple of the projection to the
harmonic forms.  On spinors the operator is complex linear.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.formSection`: functions and one-forms as sections.
* `FurtherProofs.MonopoleKnot.SliceDatum.functionPart`: the projection to the functions, and
  `FurtherProofs.MonopoleKnot.SliceDatum.functionTerm` for minus this as a term.
* `FurtherProofs.MonopoleKnot.SliceDatum.lineTerm σ`: a multiple of the projection to `σ`.
* `FurtherProofs.MonopoleKnot.SliceDatum.spinorPart β`: the part on spinors.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsDecoupledTerm.hasParts`: the parts.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsDecoupledTerm.isLinearTerm`: complex linearity.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Real
open Manifold Manifold.FrameHodge MeasureTheory MonopoleFloer UniformSpace WithLp
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T V'}
  {β : Completion (SmoothSection (F.prod F')) →L[ℝ] Completion (SmoothSection (F.prod F'))}

/-- The first part of a term from its values on smooth sections. -/
private theorem fst_prodSlice_eq {a : Completion (SmoothSection F) →L[ℝ]
      Completion (SmoothSection F)}
    (h : ∀ v : SmoothSection (F.prod F'), ∃ w : SmoothSection (F.prod F'), β v = w ∧
      a ((isParallel_fstL (F := F) (F' := F')).mapSections v) =
        (isParallel_fstL (F := F) (F' := F')).mapSections w)
    (x : Completion (SmoothSection (F.prod F'))) :
    (prodSlice F F' (β x)).1 = a (prodSlice F F' x).1 := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    obtain ⟨w, h1, h2⟩ := h v
    rw [h1, prodSlice_coe, prodSlice_coe]
    exact h2.symm

/-- The second part of an operator with a term of order zero. -/
private theorem snd_prodSlice_symm_add {γ : Fin n → WithLp 2 (V × V') →L[ℝ] WithLp 2 (V × V')}
    {γ' : Fin n → V' →L[ℝ] V'} (hγ : ∀ i p, sndL 2 ℝ V V' (γ i p) = γ' i (sndL 2 ℝ V V' p))
    {h : IsParallelSymbol (F.prod F') (F.prod F') γ} {h' : IsParallelSymbol F' F' γ'}
    {v : SmoothSection F'} {w : SmoothSection (F.prod F')}
    (hβ : β ((isParallel_lpInr (F := F) (F' := F')).mapSections v) =
      ((w - h.operator ((isParallel_lpInr (F := F) (F' := F')).mapSections v) :
        SmoothSection (F.prod F')) : Completion (SmoothSection (F.prod F')))) :
    (prodSlice F F' (β ((prodSlice F F').symm (0, v)))).2 + h'.operator v =
      (isParallel_sndL (F := F) (F' := F')).mapSections w := by
  have h1 : (prodSlice F F').symm (0, v) =
      (isParallel_lpInr (F := F) (F' := F')).mapSections v := by
    rw [ContinuousLinearEquiv.symm_apply_eq, prodSlice_coe]
    exact Prod.ext Completion.coe_zero.symm rfl
  have h2 : (isParallel_sndL (F := F) (F' := F')).mapSections (w - h.operator
      ((isParallel_lpInr (F := F) (F' := F')).mapSections v)) =
        (isParallel_sndL (F := F) (F' := F')).mapSections w - h'.operator v := by
    rw [map_sub, IsParallel.mapSections_operator isParallel_sndL h h' hγ]
    rfl
  rw [h1, hβ, prodSlice_coe, h2, Completion.coe_sub, sub_add_cancel]

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

section Forms

variable {w : Extended D.Slice} (hw : IsSmoothExtended w) {σ : SmoothSection D.metric.sliceForms}

/-- The function and the one-form of a triple as a section. -/
def formSection : SmoothSection D.metric.sliceForms :=
  (isParallel_fstL (F := D.metric.sliceForms) (F' := D.spinors)).mapSections
    (.mk D.pairs (D.toSection w) (D.isSmooth_toSection hw))

theorem formSection_apply (y : D.Slice) :
    formSection hw y = toLp 2 (w.1 y, toLp 2 fun i => w.2.1 y i / 2) := rfl

variable (D) in
/-- The projection of functions and one-forms to the functions. -/
def functionPart : SmoothSection D.metric.sliceForms →L[ℝ] SmoothSection D.metric.sliceForms :=
  (isParallel_lpInl (F := trivial D.metric ℝ) (F' := (trivial D.metric ℝ).forms)).mapSections ∘L
    (isParallel_fstL (F := trivial D.metric ℝ) (F' := (trivial D.metric ℝ).forms)).mapSections

theorem functionPart_apply (v : SmoothSection D.metric.sliceForms) (y : D.Slice) :
    D.functionPart v y = toLp 2 ((v y).fst, 0) := rfl

variable (D) in
/-- Minus the projection to the functions as a term of order zero. -/
def functionTerm : D.FormPart := -D.functionPart.completion

/-- The projection to the line of `σ` times the square of the norm. -/
def lineTerm (σ : SmoothSection D.metric.sliceForms) : D.FormPart :=
  (innerSL ℝ (σ : Completion (SmoothSection D.metric.sliceForms))).smulRight
    (σ : Completion (SmoothSection D.metric.sliceForms))

/-- Both terms on smooth sections. -/
theorem functionTerm_add_lineTerm_coe (r : ℝ) (v : SmoothSection D.metric.sliceForms) :
    (D.functionTerm + r • lineTerm σ) v =
      (((-D.functionPart.toLinearMap) v + (r * ⟪σ, v⟫) • σ : SmoothSection D.metric.sliceForms) :
        Completion (SmoothSection D.metric.sliceForms)) := by
  have h : lineTerm σ v = ⟪σ, v⟫ • (σ : Completion (SmoothSection D.metric.sliceForms)) := by
    rw [← Completion.inner_coe]
    rfl
  rw [functionTerm, add_apply, neg_apply, smul_apply, ContinuousLinearMap.completion_apply_coe, h,
    smul_smul, Completion.coe_add, Completion.coe_smul]
  exact congrArg (· + _) (Completion.coe_neg _).symm

include hw in
/-- The free operator on one-forms. -/
theorem pairHessian_zero_form : (pairHessian D.isLocalFrameOn D.field 0 0 w).2.1 = fun y k =>
    frameCurl D.isLocalFrameOn (fun i z => w.2.1 z i) k y - 2 * frameDeriv D.frame k w.1 y := by
  have h0 : IsTame D.isLocalFrameOn D.field 0 := by simpa using D.isTame.smul 0
  have h1 := fieldDerivative_reducible D.contMDiff_field D.field_ne_zero h0 (a := 0) contMDiff_const
    hw.2.1 hw.2.2
  have h2 := fieldDerivative_reducible_form (he := D.isLocalFrameOn) (u := D.field)
    (q := 0) (a := 0) (c := 0) contMDiff_const hw.2.1 fun y => hasDerivAt_const _ _
  funext y k
  have h3 : (pairHessian D.isLocalFrameOn D.field 0 0 w).2.1 y k =
      (fieldDerivative (gradient D.isLocalFrameOn D.field 0) ![w.2] (0, 0)).1 y k +
        -2 * frameDeriv D.frame k w.1 y := rfl
  rw [h3, h1, h2]
  simp
  ring

variable {h : D.Slice → Fin 3 → ℝ} (hh : IsCosineAt D.isLocalFrameOn D.perturbation h)
  {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c) (h0 : c.radius = 0) {ε : ℝ}
  (hσ : ∀ y, σ y = toLp 2 (0, toLp 2 (h y)))

include hw hh hc h0

/-- What the decoupled operator adds to the free one on functions and one-forms. -/
private theorem decoupledHessian_sub_pairHessian {w' : Extended D.Slice}
    (hw' : w' = decoupledHessian D.isLocalFrameOn D.field D.perturbation ε c w -
      pairHessian D.isLocalFrameOn D.field 0 0 w) :
    w'.1 = -w.1 ∧
      w'.2.1 = (-4 * π ^ 2 * Real.cos (2 * π * torusCoordinates D.frame ![h] c.form 0) *
        ∫ z, ∑ i, w.2.1 z i * h z i ∂frameVolume D.frame) • h := by
  obtain ⟨a, r, φ⟩ := c
  obtain rfl : r = 0 := h0
  have h1 := decoupledHessian_boundary D.contMDiff_field D.field_ne_zero D.isTame ε hc w.1 hw.2.1
    hw.2.2
  rw [hw', show decoupledHessian D.isLocalFrameOn D.field D.perturbation ε ⟨a, 0, φ⟩ w = _ from h1]
  refine ⟨funext fun y => ?_, funext fun y => funext fun k => ?_⟩
  · simp [pairHessian, orbitAdjoint, SeibergWitten.spinorSMul]
  · have h2 := congrFun (congrFun (pairHessian_zero_form hw) y) k
    have h3 := congrFun (congrFun (hh.fieldDerivative_form (u := D.field) hc.1.1 hw.2.1) y) k
    simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, h2, Prod.fst_add, Pi.add_apply, h3,
      orbitDirection, Pi.smul_apply, smul_eq_mul]
    ring

omit hh hc h0 in
include hσ in
private theorem inner_formSection :
    ⟪σ, formSection hw⟫ = 1 / 2 * ∫ z, ∑ i, w.2.1 z i * h z i ∂frameVolume D.frame := by
  refine (SmoothSection.inner_def _ _).trans (Eq.trans ?_ (integral_const_mul _ _))
  refine integral_congr_ae (μ := frameVolume D.frame) (ae_of_all _ fun y => ?_)
  show ⟪σ y, formSection hw y⟫ = 1 / 2 * ∑ i, w.2.1 y i * h y i
  rw [hσ, formSection_apply, WithLp.prod_inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine (add_eq_right.2 (inner_zero_left _)).trans (Finset.sum_congr rfl fun i _ => ?_)
  show w.2.1 y i / 2 * h y i = _
  ring

include hσ in
/-- The same in terms of sections. -/
private theorem neg_functionPart_add {w' : Extended D.Slice}
    (hw' : w' = decoupledHessian D.isLocalFrameOn D.field D.perturbation ε c w -
      pairHessian D.isLocalFrameOn D.field 0 0 w) (hws : IsSmoothExtended w') :
    (-D.functionPart.toLinearMap) (formSection hw) +
      (-4 * π ^ 2 * Real.cos (2 * π * torusCoordinates D.frame ![h] c.form 0) *
        ⟪σ, formSection hw⟫) • σ = formSection hws := by
  obtain ⟨h1, h2⟩ := decoupledHessian_sub_pairHessian hw hh hc h0 hw'
  refine DFunLike.ext _ _ fun y => ?_
  have h3 (r : ℝ) : ((-D.functionPart.toLinearMap) (formSection hw) + r • σ) y =
      -D.functionPart (formSection hw) y + r • σ y := rfl
  rw [h3, hσ, functionPart_apply, formSection_apply, formSection_apply, h1, h2,
    inner_formSection hw hσ]
  refine ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · simp
  · simp
    ring

end Forms

/-- The part of a term which acts on spinors. -/
def spinorPart (β : D.ZeroTerm) : D.SpinorPart :=
  .snd ℝ _ _ ∘L (prodSlice D.metric.sliceForms D.spinors).toContinuousLinearMap ∘L β ∘L
    (prodSlice D.metric.sliceForms D.spinors).symm.toContinuousLinearMap ∘L .inr ℝ _ _

namespace IsDecoupledTerm

variable {c : BlownUp D.Slice} {ε : ℝ} {β : D.ZeroTerm} (hβ : D.IsDecoupledTerm ε c β)

include hβ

/-- **The parts of a decoupled operator** over a circle of flat connections. -/
theorem hasParts {h : D.Slice → Fin 3 → ℝ} (hh : IsCosineAt D.isLocalFrameOn D.perturbation h)
    (hc : IsConfiguration D.frame c) (h0 : c.radius = 0) {σ : SmoothSection D.metric.sliceForms}
    (hσ : ∀ y, σ y = toLp 2 (0, toLp 2 (h y))) :
    HasParts β (D.functionTerm +
      (-4 * π ^ 2 * Real.cos (2 * π * torusCoordinates D.frame ![h] c.form 0)) • lineTerm σ)
        (spinorPart β) where
  form_eq := by
    have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field
      D.field_ne_zero
    refine fst_prodSlice_eq (D.sectionEquiv.surjective.forall.2 fun v => ?_)
    obtain ⟨w, hw, h1⟩ := hβ v
    have h2 : D.sectionEquiv w - D.isParallelSymbol_slicePairSymbol.operator (D.sectionEquiv v) =
        D.sectionEquiv (w + freeOperator hn v) := by
      rw [map_add, sectionEquiv_freeOperator, ← sub_eq_add_neg]
    have h3 := isSmoothExtended_symm v.contMDiff
    have h4 := isSmoothExtended_symm (w + freeOperator hn v).contMDiff
    have h5 : extendedSection.symm ⇑(w + freeOperator hn v) = decoupledHessian D.isLocalFrameOn
        D.field D.perturbation ε c (extendedSection.symm ⇑v) -
          pairHessian D.isLocalFrameOn D.field 0 0 (extendedSection.symm ⇑v) := by
      rw [LinearEquiv.symm_apply_eq, map_sub, ← hw]
      exact (sub_eq_add_neg _ _).symm
    exact ⟨_, h1.trans (congrArg Completion.coe' h2),
      (functionTerm_add_lineTerm_coe _ (formSection h3)).trans
        (congrArg Completion.coe' (neg_functionPart_add h3 hh hc h0 hσ h5 h4))⟩
  spinor_eq _ := rfl

/-- The operator on smooth spinors. -/
private theorem exists_spinorPart_add {v : SmoothSection D.spinors} {Φ : D.Slice → ℍ[ℝ]}
    (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ)
    (hv : v = toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero Φ) :
    ∃ w : SmoothSection D.spinors, spinorPart β v + D.isParallelSymbol_spinors.operator v = w ∧
      w = toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero (decoupledHessian
        D.isLocalFrameOn D.field D.perturbation ε c (0, (0, Φ))).2.2 := by
  have h0 : IsSmoothExtended ((0, (0, Φ)) : Extended D.Slice) :=
    ⟨contMDiff_const, contMDiff_const, hΦ⟩
  obtain ⟨w, hw, h1⟩ := hβ (.mk _ _ (contMDiff_extendedSection h0))
  have h2 : extendedSection.symm ⇑(FrameFields.mk D.isLocalFrameOn _
      (contMDiff_extendedSection h0)) = (0, (0, Φ)) := extendedSection.symm_apply_apply _
  have h3 : D.sectionEquiv (.mk D.isLocalFrameOn _ (contMDiff_extendedSection h0)) =
      (isParallel_lpInr (F := D.metric.sliceForms) (F' := D.spinors)).mapSections v := by
    refine DFunLike.ext _ _ fun y => (congrArg (D.toSection · y) h2).trans ?_
    refine ofLp_injective 2 (Prod.ext (ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => ?_)))
      (congrFun hv y).symm)
    exact zero_div 2
  rw [h3] at h1
  refine ⟨(isParallel_sndL (F := D.metric.sliceForms) (F' := D.spinors)).mapSections
    (D.sectionEquiv w), snd_prodSlice_symm_add (F := D.metric.sliceForms) (F' := D.spinors)
      (h := D.isParallelSymbol_slicePairSymbol)
      (fun i p => congrArg WithLp.snd (slicePairSymbol_apply i p)) h1, funext fun y => ?_⟩
  have h4 : extendedSection.symm ⇑w = decoupledHessian D.isLocalFrameOn D.field D.perturbation ε c
      (0, (0, Φ)) := by rw [hw, LinearEquiv.symm_apply_apply, h2]
  exact congrArg (fun w : Extended D.Slice =>
    toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero w.2.2 y) h4

/-- **The decoupled operator is complex linear** on spinors. -/
theorem isLinearTerm (hc : IsConfiguration D.frame c) (h0 : c.radius = 0) :
    D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors (spinorPart β) := fun v => by
  obtain ⟨a, r, φ⟩ := c
  obtain rfl : r = 0 := h0
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  obtain ⟨V, hV⟩ := D.sectionEquiv.surjective
    ((isParallel_lpInr (F := D.metric.sliceForms) (F' := D.spinors)).mapSections v)
  have hΦ := (isSmoothExtended_symm V.contMDiff).2.2
  have hv : v = toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
      (extendedSection.symm ⇑V).2.2 := funext fun y =>
    congrArg (fun s : SmoothSection D.pairs => (s y).snd) hV.symm
  obtain ⟨w, h1, hw⟩ := hβ.exists_spinorPart_add hΦ hv
  obtain ⟨w', h2, hw'⟩ := hβ.exists_spinorPart_add (v := D.isComplexField_spinors.sections v)
    (contMDiff_spinorSMul hn (g := fun _ => Complex.I) contMDiff_const hΦ) (funext fun y =>
      (congrArg (phase Complex.I) (congrFun hv y)).trans
        (phase_toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero _))
  rw [h1, h2, IsComplexField.term_coe]
  refine congrArg Completion.coe' (DFunLike.ext _ _ fun y => (congrFun hw' y).trans ?_)
  rw [decoupledHessian_spinorSMul D.contMDiff_field D.field_ne_zero D.isTame ε hc hΦ]
  exact (phase_toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero _).symm.trans
    (congrArg (phase Complex.I) (congrFun hw y)).symm

end IsDecoupledTerm

end FurtherProofs.MonopoleKnot.SliceDatum
