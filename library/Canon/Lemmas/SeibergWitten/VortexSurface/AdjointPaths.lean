/-
The adjoints of the linearised monopole equations over a line, on test fields.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Cores
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Cylinder
import Canon.Lemmas.SeibergWitten.VortexSurface.Adjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.QuaternionLine
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnStructure

/-!
# Adjoints on test fields

The linearised monopole equations over a cylinder are given by bounded operators on paths of
sections over the slice.  On test fields the adjoint operators are the formal adjoint of the
linearised equations, up to the derivative of the perturbation.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.sectionPaths`: sections over the cylinder as paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.fieldGreen`: the inverse of a constant operator.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isInverse_adjoint_fieldGreen`: the adjoints of the
  inverses are injective with a dense range.
* `FurtherProofs.MonopoleKnot.SliceDatum.isKnownOn_adjoint`: **the adjoint operators on test
  fields.**
-/

open Manifold MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.VortexSurface Set
open UniformSpace
open FloerAnalysis (fibreMul)
open ContinuousLinearMap (adjoint)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

section Abstract

/-- The adjoint of an operator whose values are known. -/
private theorem adjoint_eq_of_forall {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R : X →L[ℝ] X} {ι : Type*} {g r : ι → X} (hR : ∀ J, R (g J) = r J)
    (hg : Function.Surjective g) {x y : X} (h : ∀ J, ⟪y, r J⟫ = ⟪x, g J⟫) : adjoint R y = x := by
  refine ext_inner_right ℝ fun f => ?_
  obtain ⟨J, rfl⟩ := hg f
  rw [ContinuousLinearMap.adjoint_inner_left, hR, h]

/-- The values of the adjoint. -/
private theorem inner_adjoint_of_forall {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R : X →L[ℝ] X} {ι : Type*} {g r : ι → X} (hR : ∀ J, R (g J) = r J)
    {x y : X} (h : x = adjoint R y) (J : ι) : ⟪x, g J⟫ = ⟪y, r J⟫ := by
  rw [h, ContinuousLinearMap.adjoint_inner_left, hR]

/-- The adjoint of an operator with a dense range is injective. -/
private theorem injective_adjoint_of_forall {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {R : X →L[ℝ] X} {ι : Type*} {g r : ι → X}
    (hR : ∀ J, R (g J) = r J) (hr : DenseRange r) : Function.Injective (adjoint R) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  refine hr.eq_zero_of_inner_left ℝ fun J => ?_
  rw [← hR, ← ContinuousLinearMap.adjoint_inner_left, hy, inner_zero_left]

/-- Vectors which are values of an injective operator on a dense set. -/
private theorem exists_denseRange_of_forall {X Z ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {S : X → X} (hS : Function.Injective S) {G r : Z → X} (hG : Continuous G)
    (hs : Function.Surjective G) (h : ∀ K, S (G K) = r K) {x : ι → X} (hx : ∀ i, ∃ K, r K = x i)
    (hd : Dense {K | ∃ i, r K = x i}) : ∃ g : ι → X, DenseRange g ∧ ∀ i, S (g i) = x i := by
  choose K hK using hx
  refine ⟨fun i => G (K i), (hs.denseRange.dense_image hG hd).mono ?_, fun i => (h _).trans (hK i)⟩
  rintro _ ⟨L, ⟨i, hi⟩, rfl⟩
  exact ⟨i, hS (by rw [h, h, hK, hi])⟩

end Abstract

variable (D : SliceDatum)

/-- Sections over the cylinder as paths of sections over the slice. -/
def sectionPaths : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ]
    SquarePaths (Completion (SmoothSection D.pairs)) :=
  MetricBundle.valuePaths (Ψ := D.metric.cylinderEnd 1 (by norm_num)) D.pairs
    slicePair.symm.toContinuousLinearEquiv

/-- The inverse of the operator over the cylinder with the constant term `β`, on paths. -/
def fieldGreen (β : D.ZeroTerm) : PathOperator (Completion (SmoothSection D.pairs)) :=
  MetricBundle.lineGreen (Ψ := D.metric.cylinderEnd 1 (by norm_num)) D.pairs D.spinc.pairs
    pairSymbol slicePair.toContinuousLinearEquiv slicePair.symm.toContinuousLinearEquiv β

variable {D} {β : D.ZeroTerm}

theorem sectionPaths_apply (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    D.sectionPaths f = D.pairs.sliceEquiv (D.pairLp f) := rfl

theorem fieldPath_eq (V : ℝ → D.Slice → SpinorPair) :
    D.fieldPath V = D.sectionPaths (D.quaternionLp V) := rfl

/-- Inner products of sections. -/
theorem inner_sectionPaths (f g : Lp PairSpace 2 D.metric.cylinder.volume) :
    ⟪D.sectionPaths f, D.sectionPaths g⟫ = ⟪f, g⟫ := by
  rw [sectionPaths_apply, sectionPaths_apply]
  refine (D.pairs.sliceEquiv.inner_map_map _ _).trans ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [slicePair.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2) f,
    slicePair.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2) g] with p h1 h2
  exact (congrArg₂ (fun a b : SlicePair => ⟪a, b⟫) h1 h2).trans (slicePair.inner_map_map _ _)

/-- The inverse of the constant operator, on its values. -/
theorem fieldGreen_line (hβ : (D.line (.const ℝ β)).IsInvertible) (J : D.spinc.pairs.jets) :
    D.fieldGreen β (D.sectionPaths (D.line (.const ℝ β) J)) =
      D.sectionPaths (D.spinc.pairs.jetValue J) := by
  refine Eq.trans ?_ (sectionPaths_apply _).symm
  unfold fieldGreen sectionPaths
  exact MetricBundle.lineGreen_valuePaths (Ψ := D.metric.cylinderEnd 1 (by norm_num)) (F := D.pairs)
    (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
      (e := slicePair.symm.toContinuousLinearEquiv) hβ J

/-- Other operators over the cylinder. -/
theorem greenOperator_fieldGreen_line (hβ : (D.line (.const ℝ β)).IsInvertible)
    (b : ℝ →ᵇ D.ZeroTerm) (J : D.spinc.pairs.jets) :
    greenOperator (D.fieldGreen β) (b - .const ℝ β) (D.sectionPaths (D.line (.const ℝ β) J)) =
      D.sectionPaths (D.line b J) := by
  unfold fieldGreen sectionPaths
  exact MetricBundle.greenOperator_lineGreen (Ψ := D.metric.cylinderEnd 1 (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
      (e := slicePair.symm.toContinuousLinearEquiv) hβ b J

/-- The term of order zero over the cylinder. -/
private theorem exists_line_eq (β : D.ZeroTerm) :
    ∃ B, D.line (.const ℝ β) = D.spinc.pairs.diracOperator pairSymbol B := ⟨_, rfl⟩

/-- The adjoint of the inverse, on values of the formal adjoint. -/
private theorem adjoint_fieldGreen_formalAdjoint (hβ : (D.line (.const ℝ β)).IsInvertible)
    {B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hB : D.line (.const ℝ β) = D.spinc.pairs.diracOperator pairSymbol B)
    (K : D.spinc.targets.jets) :
    adjoint (D.fieldGreen β) (D.sectionPaths (D.spinc.targets.formalAdjoint pairSymbol B K)) =
      D.sectionPaths (D.spinc.targets.jetValue K) := by
  refine adjoint_eq_of_forall (g := fun J => D.sectionPaths (D.line (.const ℝ β) J))
    (fieldGreen_line hβ) (D.sectionPaths.surjective.comp hβ.bijective.surjective) fun J => ?_
  rw [inner_sectionPaths, inner_sectionPaths, hB, real_inner_comm,
    real_inner_comm (D.spinc.pairs.diracOperator pairSymbol B J)]
  exact (D.spinc.isParallelSymbol_pairSymbol.inner_diracOperator J K).symm

/-- Weak solutions are values of the formal adjoint. -/
private theorem exists_eq_formalAdjoint_of_forall
    {B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    {p q : Lp PairSpace 2 D.metric.cylinder.volume}
    (h : ∀ J, ⟪p, D.spinc.pairs.diracOperator pairSymbol B J⟫ = ⟪q, D.spinc.pairs.jetValue J⟫) :
    ∃ K, q = D.spinc.targets.formalAdjoint pairSymbol B K := by
  have h1 := D.cylinder.isEndSystem
  obtain ⟨N, hN⟩ := h1.exists_isCurvatureBound fun i => (D.cylinder.toEnd i).isSliceBundle_targets
  obtain ⟨K, -, hK⟩ := D.spinc.isParallelSymbol_pairSymbol.exists_jet_of_weakSolution
    isDiracSymbol_pairSymbol h1.isExhaustion hN h
  exact ⟨K, hK.symm⟩

/-- All paths are values of the formal adjoint. -/
private theorem exists_eq_formalAdjoint (hβ : (D.line (.const ℝ β)).IsInvertible)
    {B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hB : D.line (.const ℝ β) = D.spinc.pairs.diracOperator pairSymbol B)
    (q : Lp PairSpace 2 D.metric.cylinder.volume) :
    ∃ K, q = D.spinc.targets.formalAdjoint pairSymbol B K := by
  obtain ⟨p, hp⟩ := D.sectionPaths.surjective (adjoint (D.fieldGreen β) (D.sectionPaths q))
  refine exists_eq_formalAdjoint_of_forall (p := p) fun J => ?_
  have h3 := inner_adjoint_of_forall (g := fun J => D.sectionPaths (D.line (.const ℝ β) J))
    (fieldGreen_line hβ) hp J
  rwa [inner_sectionPaths, inner_sectionPaths, hB] at h3

/-- The linearised equations over the cylinder on test fields. -/
private theorem exists_norm_line_sub_le {a : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) {b : ℝ →ᵇ D.ZeroTerm}
    (hb : ∀ t, b t = D.limitTerm (isSmoothField_slice hz t)) {η : ℝ}
    (hq : ∀ t h, IsSmoothField h → fieldNorm D.frame 0
      (fieldDerivative (D.perturbation - fun _ => a) ![h] (z t)) ≤ η * fieldNorm D.frame 0 h)
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    ∃ J : D.spinc.pairs.jets, D.spinc.pairs.jetValue J = D.quaternionLp V ∧
      ‖D.line b J - D.quaternionLp (pathHessian D.isLocalFrameOn D.field 1
        (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V)‖ ≤ 2 * η * ‖D.quaternionLp V‖ := by
  obtain ⟨G, hG, hv⟩ := exists_isTurnStructure (D := D) (v := fun _ => Pi.single 0 1)
    contMDiff_const fun _ => by simp
  obtain ⟨J, hJ, h1⟩ := exists_norm_line_deformedPath_sub_le hG hv hz hb hq (θ := 0) contDiff_const
    (fun _ => ⟨le_rfl, zero_le_one⟩) 0 hV
  refine ⟨J, hJ, ?_⟩
  have h2 : deformedPath hG 0 0 b = b := BoundedContinuousFunction.ext fun t => by
    rw [deformedPath_apply hG (θ := 0) continuous_zero (C := 0) (fun t => by simp)]
    simp
  have h3 : VortexSurface.deformedHessian D.isLocalFrameOn D.field (fun _ _ => Pi.single 0 1) 1
      (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) 0 0 V = pathHessian D.isLocalFrameOn D.field 1
        (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V := by
    ext1 t
    ext1 y
    simp [VortexSurface.deformedHessian]
  rwa [h2, h3, hJ] at h1

/-- Test fields as sections of class `L²_1`. -/
private theorem exists_jetValue_eq {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    ∃ K : D.spinc.targets.jets, D.spinc.targets.jetValue K = D.quaternionLp V := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  obtain ⟨h1, h2⟩ := isSmooth_section hU hV
  obtain ⟨K, hK⟩ := (isSmooth_targets.2 h1).exists_isJet h2
  exact ⟨K, Lp.ext
    (hK.fst_ae_eq.trans (coeFn_quaternionLp hU (IsTestField.isCompactPath hV)).symm)⟩

/-- Test fields are dense in the sections of class `L²_1`. -/
private theorem dense_jetValue_eq : Dense {K : D.spinc.targets.jets |
    ∃ V, IsTestField univ V ∧ D.spinc.targets.jetValue K = D.quaternionLp V} := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  refine MetricBundle.jets_induction isClosed_closure fun J w hw hJ => subset_closure ?_
  obtain ⟨V, hV, rfl⟩ := exists_isTestField hU (isSmooth_targets.1 hJ.isSmooth) hw
  exact ⟨V, hV, Lp.ext
    (hJ.fst_ae_eq.trans (coeFn_quaternionLp hU (IsTestField.isCompactPath hV)).symm)⟩

/-- The adjoint of the inverse is injective. -/
private theorem injective_adjoint_fieldGreen (hβ : (D.line (.const ℝ β)).IsInvertible) :
    Function.Injective (adjoint (D.fieldGreen β)) :=
  injective_adjoint_of_forall (fieldGreen_line hβ)
    (D.sectionPaths.surjective.denseRange.comp D.spinc.pairs.denseRange_jetValue
      D.sectionPaths.continuous)

/-- Test fields are values of the adjoint. -/
private theorem exists_adjoint_eq (hβ : (D.line (.const ℝ β)).IsInvertible)
    {B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hB : D.line (.const ℝ β) = D.spinc.pairs.diracOperator pairSymbol B) :
    ∃ g : {V : ℝ → D.Slice → SpinorPair // IsTestField univ V} →
      SquarePaths (Completion (SmoothSection D.pairs)), DenseRange g ∧
        ∀ V, adjoint (D.fieldGreen β) (g V) = D.fieldPath V.1 := by
  have h1 := injective_adjoint_fieldGreen hβ
  have h2 : Continuous fun K => D.sectionPaths (D.spinc.targets.formalAdjoint pairSymbol B K) :=
    D.sectionPaths.continuous.comp (D.spinc.targets.formalAdjoint pairSymbol B).continuous
  have h3 : Function.Surjective
      fun K => D.sectionPaths (D.spinc.targets.formalAdjoint pairSymbol B K) :=
    D.sectionPaths.surjective.comp fun q =>
      (exists_eq_formalAdjoint hβ hB q).imp fun K hK => hK.symm
  have h4 (V : {V : ℝ → D.Slice → SpinorPair // IsTestField univ V}) :
      ∃ K, D.sectionPaths (D.spinc.targets.jetValue K) = D.fieldPath V.1 :=
    (exists_jetValue_eq V.2).imp fun K hK => congrArg D.sectionPaths hK
  have h5 : Dense {K | ∃ V : {V : ℝ → D.Slice → SpinorPair // IsTestField univ V},
      D.sectionPaths (D.spinc.targets.jetValue K) = D.fieldPath V.1} :=
    dense_jetValue_eq.mono fun K hK => ⟨⟨hK.choose, hK.choose_spec.1⟩,
      congrArg D.sectionPaths hK.choose_spec.2⟩
  exact exists_denseRange_of_forall h1 h2 h3 (adjoint_fieldGreen_formalAdjoint hβ hB) h4 h5

/-- Test fields are dense. -/
private theorem denseRange_fieldPath : DenseRange
    fun V : {V : ℝ → D.Slice → SpinorPair // IsTestField univ V} => D.fieldPath V.1 := by
  have h1 := D.dense_fieldPath
  rwa [image_eq_range] at h1

/-- **The adjoints of the inverses** are injective with a dense range. -/
theorem isInverse_adjoint_fieldGreen (hβ : (D.line (.const ℝ β)).IsInvertible) :
    IsInverse (adjoint (D.fieldGreen β)) :=
  ⟨injective_adjoint_fieldGreen hβ, (exists_line_eq β).elim fun _ hB =>
    (exists_adjoint_eq hβ hB).elim fun _ hg => denseRange_fieldPath.mono <|
      range_subset_iff.2 fun V => ⟨_, hg.2 V⟩⟩

/-- Norms of sections. -/
private theorem norm_sectionPaths (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    ‖D.sectionPaths f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_sectionPaths, real_inner_self_eq_norm_sq]

/-- Inner products of test fields. -/
theorem inner_fieldPath {V W : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
    (hW : IsTestField univ W) : ⟪D.fieldPath V, D.fieldPath W⟫ =
      ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume D.frame)) := by
  rw [fieldPath_eq, fieldPath_eq, inner_sectionPaths]
  exact inner_quaternionLp (IsTestField.isCompactPath hV) (IsTestField.isCompactPath hW)

section Known

variable {a : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
  (hz : IsSmoothFamily z)

include hz

/-- The linearised equations on test fields. -/
private theorem exists_fieldGreen_eq (hβ : (D.line (.const ℝ β)).IsInvertible)
    {b : ℝ →ᵇ D.ZeroTerm} (hb : ∀ t, b t = D.limitTerm (isSmoothField_slice hz t)) {η : ℝ}
    (hq : ∀ t h, IsSmoothField h → fieldNorm D.frame 0
      (fieldDerivative (D.perturbation - fun _ => a) ![h] (z t)) ≤ η * fieldNorm D.frame 0 h)
    (V : {V : ℝ → D.Slice → SpinorPair // IsTestField univ V}) :
    ∃ f, D.fieldGreen β f = D.fieldPath V.1 ∧ ‖greenOperator (D.fieldGreen β) (b - .const ℝ β) f -
      D.fieldPath (pathHessian D.isLocalFrameOn D.field 1 (fun t y => imQ ((z t).1 y))
        (fun t => (z t).2) V.1)‖ ≤ 2 * η * ‖D.fieldPath V.1‖ :=
  (exists_norm_line_sub_le hz hb hq V.2).elim fun J hJ =>
    ⟨D.sectionPaths (D.line (.const ℝ β) J),
      (fieldGreen_line hβ J).trans (congrArg D.sectionPaths hJ.1), by
    rw [greenOperator_fieldGreen_line hβ, fieldPath_eq, fieldPath_eq, ← map_sub, norm_sectionPaths,
      norm_sectionPaths]
    exact hJ.2⟩

/-- The formal adjoint on test fields. -/
private theorem inner_fieldPath_pathHessian {V W : ℝ → D.Slice → SpinorPair}
    (hV : IsTestField univ V) (hW : IsTestField univ W) :
    ⟪D.fieldPath (pathHessian D.isLocalFrameOn D.field 1 (fun t y => imQ ((z t).1 y))
      (fun t => (z t).2) V), D.fieldPath W⟫ = ⟪D.fieldPath V, D.fieldPath (pathHessian
        D.isLocalFrameOn D.field (-1) (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) W)⟫ := by
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × D.Slice => imQ ((z p.1).1 p.2) := imQCLM.contMDiff.comp hz.1
  have h1 {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (s : ℝ) :=
    IsTestField.pathHessian (he := D.isLocalFrameOn) (A := fun t y => imQ ((z t).1 y))
      (φ := fun t => (z t).2) D.contMDiff_field D.field_ne_zero hA hz.2 hV s
  rw [inner_fieldPath (h1 hV 1) hW, inner_fieldPath hV (h1 hW (-1))]
  exact integral_inner_pathHessian (he := D.isLocalFrameOn) D.contMDiff_field D.field_ne_zero hA
    hz.2 hV hW 1

/-- **The adjoint operators on test fields.** -/
theorem isKnownOn_adjoint (hβ : (D.line (.const ℝ β)).IsInvertible) {b : ℝ →ᵇ D.ZeroTerm}
    (hb : ∀ t, b t = D.limitTerm (isSmoothField_slice hz t)) {η : ℝ} (hη : 0 ≤ η)
    (hq : ∀ t h, IsSmoothField h → fieldNorm D.frame 0
      (fieldDerivative (D.perturbation - fun _ => a) ![h] (z t)) ≤ η * fieldNorm D.frame 0 h) :
    IsKnownOn (adjoint (D.fieldGreen β))
      (greenOperator (adjoint (D.fieldGreen β)) (adjointTerm (b - .const ℝ β))) (2 * η)
      (fun V : {V : ℝ → D.Slice → SpinorPair // IsTestField univ V} => D.fieldPath V.1)
      fun V => D.fieldPath (pathHessian D.isLocalFrameOn D.field (-1)
        (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V.1) :=
  (exists_line_eq β).elim fun _ hB => (exists_adjoint_eq hβ hB).elim fun _ hg =>
    IsKnownOn.adjoint (exists_fieldGreen_eq hz hβ hb hq) denseRange_fieldPath (by positivity)
      (fun V W => inner_fieldPath_pathHessian hz V.2 W.2) hg.1 hg.2

end Known

end FurtherProofs.MonopoleKnot.SliceDatum
