/-
One-forms over the cylinder along paths on a circle of flat connections.
-/
import Canon.Lemmas.MonopoleFloer.Decoupling.FormTerms
import Canon.Lemmas.MonopoleFloer.Push.NormalPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.GapPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovedKernel

/-!
# One-forms and a circle of flat connections

Minus the projection to the functions changes the operator `(f, b) ↦ (d* b, *db + df)` on a closed
three-manifold such that its kernel consists of the harmonic one-forms.  If these are a line, a
multiple of the projection to it makes the equation over the cylinder invertible.  If the multiple
changes its sign with the time, the equation has at most one solution.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.eq_zero_of_formLine_const`: constant multiples.
* `FurtherProofs.MonopoleKnot.SliceDatum.eq_zero_of_formLine`: multiples which change the sign.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction RealInnerProductSpace
open Manifold Manifold.FrameHodge MeasureTheory MonopoleFloer Module UniformSpace WithLp
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (exists_eigenBasis)
open SeibergWitten (imQCLM)
open SpectralFlow (RegularOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Manifold.FrameHodge

/-- A one-form whose exterior derivative is the gradient of its codifferential, up to factors, is
harmonic. -/
private theorem eq_zero_and_mem_harmonicForms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e .univ}
    {f : M → ℝ} {b : M → Fin 3 → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    (h1 : ∀ x, codifferential he (fun i y => b y i) x = r * f x)
    (h2 : ∀ k x, frameCurl he (fun i y => b y i) k x = s * frameDeriv e k f x) :
    f = 0 ∧ b ∈ harmonicForms he := by
  have ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x k => frameDeriv e k f x := contMDiff_pi_space.2
    fun k => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf
  have h3 := integral_sum_frameCurl_mul_eq_zero he hb ha fun k x => frameCurl_frameDeriv he hf k x
  simp only [h2, mul_assoc, ← Finset.mul_sum] at h3
  rw [integral_const_mul] at h3
  have h4 (x : M) : imQCLM (fun k => frameDeriv e k f x) = 0 := by
    refine eq_zero_of_integral_inner_self he (d := fun x => imQCLM fun k => frameDeriv e k f x)
      (imQCLM.continuous.comp ha.continuous) ?_ x
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans ((mul_eq_zero.1 h3).resolve_left hs)
    simp only [inner_eq_coord, reCoord_imQCLM, imCoord_imQCLM, mul_zero, zero_add]
  have h5 (k : Fin 3) (x : M) : frameDeriv e k f x = 0 := by
    simpa using congrArg (imCoord k) (h4 x)
  have h6 := (integral_sum_frameDeriv_mul_eq_neg he (fun i => (contMDiff_pi_space.1 hb i).of_le
    (by simp)) hf (HasCompactSupport.of_compactSpace f)).2
  simp only [h5, zero_mul, Finset.sum_const_zero, integral_zero] at h6
  have h7 : ∫ x, f x * (r * f x) ∂frameVolume e = 0 := by
    simp only [← h1, codifferential, mul_neg]
    rw [integral_neg, ← h6]
  simp only [mul_left_comm _ r] at h7
  rw [integral_const_mul] at h7
  have h8 (x : M) : f x = 0 := by
    have h8 := eq_zero_of_integral_inner_self he (d := fun x => mk (f x) 0)
      (contMDiff_mk_zero hf).continuous ((integral_congr_ae (ae_of_all _ fun x => by
        simp only [inner_mk, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero])).trans
          ((mul_eq_zero.1 h7).resolve_left hr)) x
    simpa using congrArg reCoord h8
  exact ⟨funext h8, (mem_harmonicForms he).2 ⟨hb, fun k x => by rw [h2, h5, mul_zero],
    fun x => by rw [h1, h8, mul_zero]⟩⟩

end Manifold.FrameHodge

namespace FurtherProofs.InstantonKnot

/-- If the kernel of an operator is a line, a multiple of the projection to it makes a gap. -/
private theorem hasGap_of_ker_eq_span {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T Q : End ℝ S} {φ : S} {c : ℝ} {B : Completion S →L[ℝ] Completion S}
    (hT : RegularOperator (-T + Q)) (hQ : Q.IsSymmetric)
    (hφ : ∀ v, (-T + Q) v = 0 ↔ v ∈ Submodule.span ℝ {φ}) (hc : c ≠ 0)
    (hB : ∀ v : S, B v = (Q v + (c * ⟪φ, v⟫) • φ : S)) : HasGap T 0 B := by
  let R : End ℝ S := (c • innerₗ S φ).smulRight φ
  have hR (v : S) : R v = (c * ⟪φ, v⟫) • φ := rfl
  obtain ⟨ι, b, e, lam, hb, he, -⟩ := exists_eigenBasis hT
  have h1 (k : ι) : ∃ m : ℝ, m ≠ 0 ∧ (-T + (Q + R)) (e k) = m • e k := by
    have h2 : (-T + (Q + R)) (e k) = lam k • e k + (c * ⟪φ, e k⟫) • φ := by
      rw [← add_assoc, LinearMap.add_apply, he, hR]
    by_cases h0 : lam k = 0
    · have h3 := he k
      rw [h0, zero_smul, hφ, Submodule.mem_span_singleton] at h3
      obtain ⟨t, ht⟩ := h3
      have h4 : e k ≠ 0 := fun h => b.orthonormal.ne_zero k (by rw [← hb, h, Completion.coe_zero])
      have h5 : φ ≠ 0 := fun h => h4 (by rw [← ht, h, smul_zero])
      refine ⟨c * ⟪φ, φ⟫, mul_ne_zero hc (inner_self_ne_zero.2 h5), ?_⟩
      rw [h2, h0, zero_smul, zero_add, ← ht, real_inner_smul_right]
      module
    · have h3 : ⟪φ, e k⟫ = 0 := by
        have h4 := hT.isSymmetric φ (e k)
        rw [(hφ φ).2 (Submodule.mem_span_singleton_self φ), inner_zero_left, he,
          real_inner_smul_right] at h4
        exact (mul_eq_zero.1 h4.symm).resolve_left h0
      exact ⟨lam k, h0, by rw [h2, h3, mul_zero, zero_smul, add_zero]⟩
  refine hasGap_of_inner_eq (Q := Q + R) (Q' := Q + R) (fun v => hB v) (fun v w => ?_)
    fun m τ x y hm h => ?_
  · rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, hQ, hR, hR,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm φ v]
    ring
  · obtain rfl := abs_nonpos_iff.1 hm
    have h2 (k : ι) : ⟪x, b k⟫ = 0 ∧ ⟪y, b k⟫ = 0 := by
      obtain ⟨m, hm, h3⟩ := h1 k
      have h4 := h (e k)
      rw [h3, Completion.coe_smul, hb, real_inner_smul_right, real_inner_smul_right] at h4
      have h5 : (m ^ 2 + τ ^ 2) * ⟪x, b k⟫ = 0 := by linear_combination m * h4.1 - τ * h4.2
      have h6 : ⟪x, b k⟫ = 0 := (mul_eq_zero.1 h5).resolve_left (by positivity)
      exact ⟨h6, by simpa [h6, hm] using h4.2⟩
    have h3 {x : Completion S} (h : ∀ k, ⟪x, b k⟫ = 0) : x = 0 :=
      b.repr.map_eq_zero_iff.1 (lp.ext (funext fun k => by
        rw [b.repr_apply_apply, real_inner_comm, h]; rfl))
    exact ⟨h3 fun k => (h2 k).1, h3 fun k => (h2 k).2⟩

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

section Operator

variable {w : Extended D.Slice} (hw : IsSmoothExtended w)

private theorem operator_mk_toSection {w' : Extended D.Slice}
    (h : pairHessian D.isLocalFrameOn D.field 0 0 w = w') (hw' : IsSmoothExtended w') :
    D.isParallelSymbol_slicePairSymbol.operator
      (.mk D.pairs (D.toSection w) (D.isSmooth_toSection hw)) =
        .mk D.pairs (D.toSection w') (D.isSmooth_toSection hw') := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  set V : FrameFields D.isLocalFrameOn SpinorPair := .mk _ _ (contMDiff_extendedSection hw)
  have h2 : extendedSection.symm ⇑V = w := extendedSection.symm_apply_apply w
  have h3 : D.sectionEquiv V = .mk D.pairs (D.toSection w) (D.isSmooth_toSection hw) :=
    DFunLike.ext _ _ fun y => congrArg (D.toSection · y) h2
  have h4 : ⇑(-freeOperator hn V) = extendedSection w' := by
    rw [← h, ← h2]
    exact neg_neg _
  have h5 := sectionEquiv_freeOperator (hn := hn) V
  rw [← h3, ← neg_eq_iff_eq_neg.2 h5, ← map_neg]
  exact DFunLike.ext _ _ fun y => congrArg (D.toSection · y)
    ((congrArg extendedSection.symm h4).trans (extendedSection.symm_apply_apply w'))

/-- The operator of first order on functions and one-forms. -/
private theorem operator_formSection {w' : Extended D.Slice}
    (h : pairHessian D.isLocalFrameOn D.field 0 0 w = w') (hw' : IsSmoothExtended w') :
    D.metric.isParallelSymbol_sliceForms.operator (formSection hw) = formSection hw' :=
  (IsParallel.mapSections_operator
    (isParallel_fstL (F := D.metric.sliceForms) (F' := D.spinors))
    D.isParallelSymbol_slicePairSymbol D.metric.isParallelSymbol_sliceForms
    (fun i p => congrArg WithLp.fst (slicePairSymbol_apply i p))
    (.mk D.pairs (D.toSection w) (D.isSmooth_toSection hw))).symm.trans
      (congrArg (isParallel_fstL (F := D.metric.sliceForms) (F' := D.spinors)).mapSections
        (operator_mk_toSection hw h hw'))

/-- **The kernel of the operator** consists of the harmonic one-forms. -/
private theorem operator_sub_functionPart_eq_zero_iff :
    (D.metric.isParallelSymbol_sliceForms.operator - D.functionPart.toLinearMap) (formSection hw) =
      0 ↔ w.1 = 0 ∧ w.2.1 ∈ harmonicForms D.isLocalFrameOn := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have h1 := isSmoothExtended_pairHessian hn isSmoothMap_zero (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩ hw
  have h2 : D.metric.isParallelSymbol_sliceForms.operator (formSection hw) = formSection h1 :=
    operator_formSection hw rfl h1
  have h3 (y : D.Slice) : (pairHessian D.isLocalFrameOn D.field (fun _ => 0) 0 w).1 y =
      -(1 / 2) * codifferential D.isLocalFrameOn (fun i y => w.2.1 y i) y := by
    simp [pairHessian, orbitAdjoint, codifferential, SeibergWitten.spinorSMul]
  have h4 := pairHessian_zero_form hw
  have h5 (y : D.Slice) : (formSection h1 - D.functionPart (formSection hw)) y =
      toLp 2 (-(1 / 2) * codifferential D.isLocalFrameOn (fun i y => w.2.1 y i) y - w.1 y,
        toLp 2 fun k => (frameCurl D.isLocalFrameOn (fun i z => w.2.1 z i) k y -
          2 * frameDeriv D.frame k w.1 y) / 2) := by
    refine ofLp_injective 2 (Prod.ext (congrArg (· - w.1 y) (h3 y)) (PiLp.ext fun k => ?_))
    exact (congrArg (· - 0) (congrArg (· / 2) (congrFun (congrFun h4 y) k))).trans (sub_zero _)
  rw [LinearMap.sub_apply, h2]
  refine ⟨fun h => ?_, fun ⟨h6, h7⟩ => DFunLike.ext _ _ fun y => (h5 y).trans ?_⟩
  · have h6 (y : D.Slice) := (h5 y).symm.trans (congrArg (fun s => s y) h)
    refine eq_zero_and_mem_harmonicForms hw.1 hw.2.1 (r := -2) (s := 2) (by norm_num) (by norm_num)
      (fun y => ?_) fun k y => ?_
    · have h7 : -(1 / 2) * codifferential D.isLocalFrameOn (fun i y => w.2.1 y i) y - w.1 y = 0 :=
        congrArg WithLp.fst (h6 y)
      linarith
    · have h7 : (frameCurl D.isLocalFrameOn (fun i z => w.2.1 z i) k y -
          2 * frameDeriv D.frame k w.1 y) / 2 = 0 :=
        congrArg (fun p : WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) => p.snd k) (h6 y)
      linarith
  · obtain ⟨-, h8, h9⟩ := (mem_harmonicForms _).1 h7
    have h10 (k : Fin 3) : frameDeriv D.frame k (0 : D.Slice → ℝ) y = 0 :=
      frameDeriv_constant 0 k y
    simp only [h6, h8, h9, h10, mul_zero, sub_zero, zero_div, Pi.zero_apply]
    rfl

end Operator

private theorem isSymmetric_functionPart : D.functionPart.toLinearMap.IsSymmetric := fun v w => by
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show ⟪(v y).fst, (w y).fst⟫ + ⟪(0 : PiLp 2 fun _ : Fin 3 => ℝ), (w y).snd⟫ =
    ⟪(v y).fst, (w y).fst⟫ + ⟪(v y).snd, (0 : PiLp 2 fun _ : Fin 3 => ℝ)⟫
  rw [inner_zero_left, inner_zero_right]

private theorem regularOperator_operator :
    RegularOperator D.metric.isParallelSymbol_sliceForms.operator := by
  obtain ⟨_, _, h⟩ := D.metric.isParallelSymbol_sliceForms.exists_isDirac inner_hessianMap
    hessianMap_hessianMap (D.metric.isParallelSymbol_sliceForms.isSymmetric_operator
      inner_hessianMap) (Y := 0) fun _ _ => (add_zero _).symm
  exact h.solvableOperator.toRegularOperator

private theorem regularOperator_sub_functionPart : RegularOperator
    (D.metric.isParallelSymbol_sliceForms.operator - D.functionPart.toLinearMap) := by
  obtain ⟨_, _, h⟩ := D.metric.isParallelSymbol_sliceForms.exists_isDirac inner_hessianMap
    hessianMap_hessianMap ((D.metric.isParallelSymbol_sliceForms.isSymmetric_operator
      inner_hessianMap).sub isSymmetric_functionPart)
        (Y := fun _ => -((lpInl ℝ (PiLp 2 fun _ : Fin 3 => ℝ)).toLinearMap ∘ₗ
          (fstL 2 ℝ ℝ (PiLp 2 fun _ : Fin 3 => ℝ)).toLinearMap)) fun u x => sub_eq_add_neg _ _
  exact h.solvableOperator.toRegularOperator

section Circle

variable {h : D.Slice → Fin 3 → ℝ} (hh : Submodule.span ℝ {h} = harmonicForms D.isLocalFrameOn)
  {σ : SmoothSection D.metric.sliceForms} (hσ : ∀ y, σ y = toLp 2 (0, toLp 2 (h y)))

include hh hσ

/-- The kernel is the line of `σ`. -/
private theorem operator_sub_functionPart_eq_zero_iff_mem_span
    (v : SmoothSection D.metric.sliceForms) :
    (D.metric.isParallelSymbol_sliceForms.operator - D.functionPart.toLinearMap) v = 0 ↔
      v ∈ Submodule.span ℝ {σ} := by
  obtain ⟨w, hw, rfl⟩ : ∃ (w : Extended D.Slice) (hw : IsSmoothExtended w), formSection hw = v := by
    obtain ⟨V, hV⟩ := D.sectionEquiv.surjective
      ((isParallel_lpInl (F := D.metric.sliceForms) (F' := D.spinors)).mapSections v)
    exact ⟨_, isSmoothExtended_symm V.contMDiff, DFunLike.ext _ _ fun y =>
      congrArg (fun s : SmoothSection D.pairs => (s y).fst) hV⟩
  rw [operator_sub_functionPart_eq_zero_iff, ← hh, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  refine ⟨fun ⟨h1, t, ht⟩ => ⟨t / 2, DFunLike.ext _ _ fun y => ?_⟩, fun ⟨t, ht⟩ =>
    ⟨funext fun y => ?_, 2 * t, funext fun y => funext fun k => ?_⟩⟩
  · rw [formSection_apply, h1, ← ht]
    show (t / 2) • σ y = _
    rw [hσ]
    refine ofLp_injective 2 (Prod.ext (smul_zero _) (PiLp.ext fun k => ?_))
    show t / 2 * h y k = t * h y k / 2
    ring
  · have h2 : (t • σ y).fst = w.1 y := congrArg (fun s => (s y).fst) ht
    rw [hσ] at h2
    exact h2.symm.trans (smul_zero t)
  · have h2 : (t • σ y).snd k = w.2.1 y k / 2 := congrArg (fun s => (s y).snd k) ht
    rw [hσ] at h2
    show 2 * t * h y k = w.2.1 y k
    have h3 : t * h y k = w.2.1 y k / 2 := h2
    linarith

private theorem hasGap_form {r : ℝ} (hr : r ≠ 0) :
    HasGap (-D.metric.isParallelSymbol_sliceForms.operator) 0
      (D.functionTerm + r • lineTerm σ) := by
  have h1 : -(-D.metric.isParallelSymbol_sliceForms.operator) + -D.functionPart.toLinearMap =
      D.metric.isParallelSymbol_sliceForms.operator - D.functionPart.toLinearMap := by
    rw [neg_neg, sub_eq_add_neg]
  refine hasGap_of_ker_eq_span (Q := -D.functionPart.toLinearMap) (φ := σ) (c := r)
    (h1 ▸ regularOperator_sub_functionPart) (fun v w => (inner_neg_left _ _).trans
      ((congrArg Neg.neg (isSymmetric_functionPart v w)).trans (inner_neg_right _ _).symm))
    (fun v => ?_) hr fun v => ?_
  · rw [h1, operator_sub_functionPart_eq_zero_iff_mem_span hh hσ]
  · rw [functionTerm_add_lineTerm_coe]

/-- **Constant equations** for paths of functions and one-forms. -/
private theorem isInvertible_evolution_form {r : ℝ} (hr : r ≠ 0) :
    (D.metric.sliceForms.evolution (hessianSymbol ℝ) (.const ℝ
      (D.functionTerm + r • lineTerm σ))).IsInvertible := by
  obtain ⟨c, hc, h3⟩ := (hasGap_form hh hσ hr).exists_isHyperbolic regularOperator_operator.neg
    (m := 0) (by simp)
  rw [neg_neg, zero_smul, sub_zero] at h3
  exact D.metric.isParallelSymbol_sliceForms.isInvertible_evolution inner_hessianMap
    hessianMap_hessianMap hc h3

end Circle

variable (D) in
/-- One-forms over the cylinder are paths of functions and one-forms. -/
private theorem exists_formJets :
    ∃ Φ : D.metric.lineForms.jets ≃L[ℝ] D.metric.sliceForms.cylinder.jets,
      (∀ K, D.metric.sliceForms.cylinder.jetValue (Φ K) =
        (consForm 3 ℝ).symm.toContinuousLinearEquiv.compLpL D.metric.cylinder.volume 2
          (D.metric.lineForms.jetValue K)) ∧
      ∀ b K, D.metric.sliceForms.evolution (hessianSymbol ℝ) b (Φ K) =
        (consForm 3 ℝ).symm.toContinuousLinearEquiv.compLpL D.metric.cylinder.volume 2
          (D.metric.formLine b K) := by
  have h := MetricBundle.exists_evolution_eq (Ψ := D.metric.cylinderEnd 1 (by norm_num))
    (F := D.metric.sliceForms) (F' := D.metric.lineForms) (γ := valueSymbol ℝ)
    (β := hessianSymbol ℝ) (ρ := (consForm 3 ℝ).symm.toContinuousLinearEquiv)
    (σ := (consForm 3 ℝ).symm.toContinuousLinearEquiv) D.metric.isParallel_lineForms
    D.metric.isParallel_lineForms.symm (fun i p => by
      obtain ⟨p, rfl⟩ := (consForm 3 ℝ).surjective p
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [valueSymbol_zero]
        rfl
      · exact ((consForm 3 ℝ).symm_apply_eq.2 (valueSymbol_succ i p)).trans
          (congrArg (hessianSymbol ℝ i) ((consForm 3 ℝ).symm_apply_apply p).symm))
  obtain ⟨Φ, -, h1, h2⟩ := h
  exact ⟨Φ, h1, h2⟩

/-- Products of one-forms over the cylinder. -/
private theorem inner_consForm_symm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 μ} :
    ⟪(consForm 3 ℝ).symm.toContinuousLinearEquiv.compLpL μ 2 f,
      (consForm 3 ℝ).symm.toContinuousLinearEquiv.compLpL μ 2 g⟫ = ⟪f, g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(consForm 3 ℝ).symm.toContinuousLinearEquiv.coeFn_compLpL μ 2 f,
    (consForm 3 ℝ).symm.toContinuousLinearEquiv.coeFn_compLpL μ 2 g] with p h1 h2
  rw [h1, h2]
  exact (consForm 3 ℝ).symm.inner_map_map _ _

/-- The functions and one-forms over the cylinder of triples. -/
private theorem consForm_symm_lpProd (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    (consForm 3 ℝ).symm.toContinuousLinearEquiv.compLpL D.metric.cylinder.volume 2
      (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume f).1 =
    (fstL 2 ℝ (WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)) ℍ[ℝ]).compLpL 2 D.metric.cylinder.volume
      (D.pairLp f) := by
  refine Lp.ext ?_
  filter_upwards [(consForm 3 ℝ).symm.toContinuousLinearEquiv.coeFn_compLpL
      D.metric.cylinder.volume 2
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume f).1,
    (fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).coeFn_compLpL (p := 2) f,
    (fstL 2 ℝ (WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)) ℍ[ℝ]).coeFn_compLpL (p := 2) (D.pairLp f),
    coeFn_pairLp f] with p h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h4]
  exact congrArg (consForm 3 ℝ).symm h2

/-- Multiples of a triple: the functions and one-forms. -/
private theorem sliceEquiv_formLp {w : Extended D.Slice} (hw : IsSmoothExtended w)
    {z : ℝ → Extended D.Slice} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hz : ∀ t, z t = χ t • w) :
    D.metric.sliceForms.sliceEquiv
        ((consForm 3 ℝ).symm.toContinuousLinearEquiv.compLpL D.metric.cylinder.volume 2
          (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume (D.pathLp z)).1)
      =ᵐ[volume] fun t =>
        χ t • (formSection hw : Completion (SmoothSection D.metric.sliceForms)) := by
  rw [consForm_symm_lpProd]
  filter_upwards [(isParallel_fstL (F := D.metric.sliceForms)
      (F' := D.spinors)).coeFn_sliceEquiv_compLpL (D.pairLp (D.pathLp z)),
    sliceEquiv_pathLp_of_eq_smul (v := .mk _ _ (contMDiff_extendedSection hw)) rfl hχ hχc hz]
    with t h1 h2
  refine h1.trans ((congrArg _ h2).trans ((map_smul _ _ _).trans (congrArg (χ t • ·) ?_)))
  refine (ContinuousLinearMap.completion_apply_coe _ _).trans (congrArg Completion.coe' ?_)
  exact DFunLike.ext _ _ fun y => congrArg (fun w => (D.toSection w y).fst)
    (extendedSection.symm_apply_apply w)

section Circle

variable {h : D.Slice → Fin 3 → ℝ} (hh : Submodule.span ℝ {h} = harmonicForms D.isLocalFrameOn)
  {σ : SmoothSection D.metric.sliceForms} (hσ : ∀ y, σ y = toLp 2 (0, toLp 2 (h y)))

include hh hσ

/-- **Constant multiples** of the projection to the harmonic one-forms. -/
theorem eq_zero_of_formLine_const {r : ℝ} (hr : r ≠ 0) {v : D.metric.lineForms.jets}
    (hv : D.metric.formLine (.const ℝ (D.functionTerm + r • lineTerm σ)) v = 0) :
    v = 0 := by
  obtain ⟨Φ, -, h1⟩ := D.exists_formJets
  refine Φ.map_eq_zero_iff.1 ((isInvertible_evolution_form hh hσ hr).injective ?_)
  rw [h1, hv, map_zero, map_zero]

/-- The operator has no values on the line of `σ`. -/
private theorem inner_operator_add (v : SmoothSection D.metric.sliceForms) :
    ⟪(σ : Completion (SmoothSection D.metric.sliceForms)),
      D.metric.isParallelSymbol_sliceForms.operator v + D.functionTerm v⟫ = 0 := by
  have h1 := (D.metric.isParallelSymbol_sliceForms.isSymmetric_operator inner_hessianMap).sub
    isSymmetric_functionPart σ v
  rw [(operator_sub_functionPart_eq_zero_iff_mem_span hh hσ σ).2
    (Submodule.mem_span_singleton_self σ), inner_zero_left] at h1
  rw [functionTerm, neg_apply, ContinuousLinearMap.completion_apply_coe, ← Completion.coe_neg,
    ← Completion.coe_add, Completion.inner_coe, ← sub_eq_add_neg]
  exact h1.symm

/-- **Multiples of the projection which change their sign** with the time. -/
theorem eq_zero_of_formLine (h0 : h ≠ 0) {l : ℝ → ℝ} (hl : Continuous l) {M R ε : ℝ} (hε : 0 < ε)
    (hM : ∀ t, |l t| ≤ M) (hl₁ : ∀ t, R ≤ t → ε ≤ l t) (hl₀ : ∀ t, t ≤ -R → l t ≤ -ε)
    {a : ℝ →ᵇ D.FormPart} (ha : ∀ t, a t = D.functionTerm + l t • lineTerm σ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t)
    (hχ1 : χ ≠ 0) {v : D.metric.lineForms.jets} (hv : D.metric.formLine a v = 0)
    (hi : ⟪(lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume
      (D.pathLp fun t => (0, (χ t • h, 0)))).1, D.metric.lineForms.jetValue v⟫ = 0) : v = 0 := by
  have hs : IsSmoothExtended ((0, (h, 0)) : Extended D.Slice) :=
    ⟨contMDiff_const, ((mem_harmonicForms _).1 (hh ▸ Submodule.mem_span_singleton_self h)).1,
      contMDiff_const⟩
  have h1 : (formSection hs : Completion (SmoothSection D.metric.sliceForms)) =
      (2⁻¹ : ℝ) • (σ : Completion (SmoothSection D.metric.sliceForms)) := by
    rw [← Completion.coe_smul]
    refine congrArg Completion.coe' (DFunLike.ext _ _ fun y => ?_)
    show formSection hs y = (2⁻¹ : ℝ) • σ y
    rw [hσ, formSection_apply]
    refine ofLp_injective 2 (Prod.ext (smul_zero _).symm (PiLp.ext fun k => ?_))
    exact (div_eq_inv_mul _ _)
  obtain ⟨Φ, h2, h3⟩ := D.exists_formJets
  refine Φ.map_eq_zero_iff.1 (eq_zero_of_evolution_eq_zero D.metric.isParallelSymbol_sliceForms
    inner_hessianMap hessianMap_hessianMap (P := lineTerm σ) (χ := fun t => χ t * 2⁻¹)
      (fun h4 => h0 (funext fun y => ?_)) (fun x => rfl) (inner_operator_add hh hσ)
      (fun J hJ => ?_) hl hε hM hl₁ hl₀ ha (hχ.continuous.mul continuous_const) hχc.mul_right
      (fun t => mul_nonneg (hχ0 t) (by norm_num))
      (fun h4 => hχ1 (funext fun t => (mul_eq_zero.1 (congrFun h4 t)).resolve_right (by norm_num)))
      ((sliceEquiv_formLp hs hχ hχc (z := fun t => (0, (χ t • h, 0))) fun t =>
        Prod.ext (smul_zero _).symm (Prod.ext rfl (smul_zero _).symm)).trans
          (.of_forall fun t => ?_)) ?_ ?_)
  · have h5 := (hσ y).symm.trans (congrArg (fun s => s y) h4)
    exact congrArg (fun p : WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) => ofLp p.snd) h5
  · have h5 := isInvertible_evolution_form hh hσ one_ne_zero
    rw [one_smul] at h5
    exact h5.injective (hJ.trans (map_zero _).symm)
  · rw [h1]
    exact smul_smul _ _ _
  · rw [h3, hv, map_zero]
  · rw [h2, inner_consForm_symm, hi]

end Circle

end FurtherProofs.MonopoleKnot.SliceDatum
