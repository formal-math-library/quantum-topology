/-
The linearised operators with turn defect, and the evenness of their flows.
-/
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.Invariance.Sign.FrameCongruence
import Canon.Lemmas.SeibergWitten.TurnDefect.Turn

/-!
# Operators with turn defect

On a closed framed three-manifold the linearised operators, with a multiple of the turn defect of
a unit field `q` added, form a continuous family of self-adjoint operators with compact resolvent.
At configurations with a real spinor which is zero where `q` is not the direction the operators
with the whole defect are congruent to operators which commute with a turn without fixed vectors.
So the flow between two of them is even.

## Main definitions

* `SeibergWitten.defectL`: multiplication by the turn defect.
* `SeibergWitten.defectFamily`: the operators at a configuration and a multiple of the defect.
* `SeibergWitten.IsTurned`: the configurations where the defect makes the operator commute.

## Main results

* `SeibergWitten.compactResolvent_defectFamily`: compact resolvent.
* `SeibergWitten.even_segmentFlow_defectFamily`: the flow between turned configurations is even.
-/

open MeasureTheory Set Module Quaternion Manifold Filter AffineMap Manifold.SobolevEmbedding
  SpectralFlow.CompactResolvent
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The derivative of a field of unit vectors is orthogonal to it. -/
theorem dotProduct_frameDeriv_of_unit {q : M → Fin 3 → ℝ}
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) (i : Fin 3) (x : M) :
    q x ⬝ᵥ frameDeriv e i q x = 0 := by
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun j => ContinuousLinearMap.proj j
  have hd : ∀ j, MDifferentiableAt I 𝓘(ℝ) (fun y => q y j) x := fun j =>
    ((p j).contMDiff.comp hq).mdifferentiableAt (by simp)
  have hp : ∀ j, frameDeriv e i (fun y => q y j) x = frameDeriv e i q x j := fun j =>
    frameDeriv_clm_apply e i (p j) (hq.mdifferentiableAt (by simp))
  have hm : ∀ j, MDifferentiableAt I 𝓘(ℝ) (fun y => q y j * q y j) x := fun j => (hd j).mul (hd j)
  have h01 : MDifferentiableAt I 𝓘(ℝ) (fun y => q y 0 * q y 0 + q y 1 * q y 1) x :=
    (hm 0).add (hm 1)
  have hc : (fun y => q y 0 * q y 0 + q y 1 * q y 1 + q y 2 * q y 2) = fun _ : M => (1 : ℝ) := by
    funext y
    rw [← hq1 y]
    simp [dotProduct, Fin.sum_univ_three]
  have h := frameDeriv_fun_const (e := e) i (1 : ℝ) x
  rw [← hc, frameDeriv_fun_add e i h01 (hm 2), frameDeriv_fun_add e i (hm 0) (hm 1),
    frameDeriv_fun_mul e i (hd 0) (hd 0), frameDeriv_fun_mul e i (hd 1) (hd 1),
    frameDeriv_fun_mul e i (hd 2) (hd 2), hp 0, hp 1, hp 2] at h
  simp only [dotProduct, Fin.sum_univ_three]
  linarith

/-- The defect depends continuously on the point. -/
theorem continuous_turnDefect (he : IsLocalFrameOn I E ∞ e univ) {q : M → Fin 3 → ℝ}
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) : Continuous (turnDefect he q) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hB : Continuous (formBase he) := continuous_toContinuousLinearMap fun v => by
    have hc := fun i j k => (contMDiff_structureFunction he i j k).continuous
    simp only [formBase_apply, frameDivergence]
    fun_prop
  have hK : Continuous fun x => formTurn (q x) := formTurn.continuous.comp hq.continuous
  have hK' : ∀ i, Continuous fun x => formTurn (frameDeriv e i q x) := fun i =>
    formTurn.continuous.comp (continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hq (by simp))
  show Continuous fun x => (-(1 / 2) : ℝ) •
    (formTurn (q x) ∘L (∑ i, (tripleClifford i).toContinuousLinearMap ∘L
        formTurn (frameDeriv e i q x)) +
      formTurn (q x) ∘L formBase he x ∘L formTurn (q x) + formBase he x)
  exact (((hK.clm_comp (continuous_finsetSum _ fun i _ =>
    continuous_const.clm_comp (hK' i))).add (hK.clm_comp (hB.clm_comp hK))).add hB).const_smul (-(1 / 2) : ℝ)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- The turn defect in the coordinates `(φ, b, f)`, bilinear in a number and a triple. -/
def defectField (he : IsLocalFrameOn I E ∞ e univ) {q : M → Fin 3 → ℝ}
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) : C(M, ℝ →L[ℝ] V₈ →L[ℝ] TripleSpace) :=
  ⟨fun x => (ContinuousLinearMap.id ℝ ℝ).smulRight
      ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L scaleFunction 2 ∘L turnDefect he q x ∘L
        scaleFunction 2),
    (ContinuousLinearMap.smulRightL ℝ ℝ (V₈ →L[ℝ] TripleSpace)
      (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
      (continuous_const.clm_comp (continuous_const.clm_comp
        ((continuous_turnDefect he hq).clm_comp continuous_const)))⟩

/-- **Multiplication by the turn defect.** -/
def defectL (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ) {q : M → Fin 3 → ℝ}
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) :
    ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  haveI := isFiniteMeasure_frameVolume he
  jetFieldMul hE he (defectField he hq)
    (ContinuousMap.toLp 4 (frameVolume e) ℝ (ContinuousMap.const M (1 : ℝ)))

variable (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)

/-- Multiplication by the defect is pointwise. -/
theorem coeFn_defectL (J : ↥(frameSobolevJets V₈ he)) :
    defectL hE he hq J =ᵐ[frameVolume e] fun x =>
      tripleEquiv (scaleFunction 2 (turnDefect he q x (scaleFunction 2 (J.1 x).1))) := by
  have := isFiniteMeasure_frameVolume he
  filter_upwards [coeFn_jetFieldMul hE he (defectField he hq)
      (ContinuousMap.toLp 4 (frameVolume e) ℝ (ContinuousMap.const M (1 : ℝ))) J,
    ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) (frameVolume e) (ContinuousMap.const M (1 : ℝ))]
    with x hx h1
  rw [defectL, hx, h1]
  show ((ContinuousLinearMap.id ℝ ℝ).smulRight
    ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L scaleFunction 2 ∘L turnDefect he q x ∘L
      scaleFunction 2)) (1 : ℝ) (J.1 x).1 = _
  simp

/-- The operators at a configuration and a multiple of the defect. -/
def defectFamily (p : Lp C₇ 4 (frameVolume e) × ℝ) :
    ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  linearizationL hE he hu p.1 + p.2 • defectL hE he hq

/-- They depend continuously on the configuration and the multiple. -/
theorem continuous_defectFamily : Continuous (defectFamily hE he hu hq) :=
  ((continuous_linearizationL hE he hu).comp continuous_fst).add
    (continuous_snd.smul continuous_const)

/-- Without defect they are the linearised operators. -/
@[simp]
theorem defectFamily_zero (c : Lp C₇ 4 (frameVolume e)) :
    defectFamily hE he hu hq (c, 0) = linearizationL hE he hu c := by
  simp [defectFamily]

variable (hq1 : ∀ x, q x ⬝ᵥ q x = 1)

include hq1 in
/-- Multiplication by the defect is symmetric. -/
theorem inner_defectL (J K : ↥(frameSobolevJets V₈ he)) :
    ⟪defectL hE he hq J, tripleIncl he K⟫ = ⟪tripleIncl he J, defectL hE he hq K⟫ := by
  simp only [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_defectL hE he hq J, coeFn_defectL hE he hq K, coeFn_tripleIncl he J,
    coeFn_tripleIncl he K] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  have hs : ∀ a b : V₈, ⟪tripleEquiv (scaleFunction 2 a), tripleEquiv b⟫ =
      ⟪tripleEquiv a, tripleEquiv (scaleFunction 2 b)⟫ := fun a b => by
    simp [inner_tripleEquiv 0]
    ring
  rw [hs, inner_turnDefect he (hq1 x) (dotProduct_frameDeriv_of_unit hq hq1 · x), hs]

include hq1 in
/-- **Compact resolvent** of the operators with defect. -/
theorem compactResolvent_defectFamily (p : Lp C₇ 4 (frameVolume e) × ℝ) :
    SpectralFlow.CompactResolvent (tripleIncl he) (defectFamily hE he hu hq p) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := isFiniteMeasure_frameVolume he
  refine SpectralFlow.CompactResolvent.add (compactResolvent_linearizationL hE he hu p.1)
    ((isCompactOperator_jetFieldMul hE he (defectField he hq)
      (ContinuousMap.toLp 4 (frameVolume e) ℝ (ContinuousMap.const M (1 : ℝ)))).smul p.2)
    fun a b => ?_
  simp only [smul_apply, inner_smul_left, inner_smul_right, conj_trivial]
  rw [inner_defectL hE he hq hq1]

/-- A configuration is **turned** by `q` when almost everywhere its spinor is real and `q` is the
direction where the spinor is not zero. -/
def IsTurned (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (q : M → Fin 3 → ℝ) (c : Lp C₇ 4 (frameVolume e)) : Prop :=
  ∀ᵐ x ∂frameVolume e,
    (c x).1 = (((c x).1.re : ℝ) : ℍ[ℝ]) ∧ ((c x).1 = 0 ∨ q x = direction he u x)

omit [T2Space M] [CompactSpace M] [BoundarylessManifold I M] in
/-- The zero configuration is turned by every field. -/
theorem isTurned_zero : IsTurned he u q 0 := by
  filter_upwards [Lp.coeFn_zero C₇ 4 (frameVolume e)] with x hx
  rw [show ((0 : Lp C₇ 4 (frameVolume e)) : M → C₇) x = 0 from hx]
  simp

omit [T2Space M] [CompactSpace M] [BoundarylessManifold I M] in
/-- The turned configurations form a convex set. -/
theorem IsTurned.lineMap {c c' : Lp C₇ 4 (frameVolume e)} (h : IsTurned he u q c)
    (h' : IsTurned he u q c') (t : ℝ) : IsTurned he u q (AffineMap.lineMap c c' t) := by
  rw [lineMap_apply_module]
  filter_upwards [h, h', Lp.coeFn_add ((1 - t) • c) (t • c'), Lp.coeFn_smul (1 - t) c,
    Lp.coeFn_smul t c'] with x hx hx' a1 a2 a3
  rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply]
  refine ⟨?_, ?_⟩
  · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hx.1, hx'.1]
    ext <;> simp
  · rcases hx.2 with h0 | hn
    · rcases hx'.2 with h0' | hn'
      · exact Or.inl (by simp [h0, h0'])
      · exact Or.inr hn'
    · exact Or.inr hn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The transported jet for one frame. -/
theorem jetTransportAt_self {B : M → V₈ →L[ℝ] V₈} (x : M) (J : V₈ × (Fin 3 → V₈)) :
    jetTransportAt he e B x J =
      (B x J.1, fun i => B x (J.2 i) + frameDeriv e i B x J.1) := by
  have h : ∀ i k, frameMatrix he e x i k = if i = k then 1 else 0 := fun i k => by
    show he.coeff k x (e i x) = _
    exact he.coeff_self (mem_univ x) k i
  simp [jetTransportAt, h]

omit [T2Space M] [BoundarylessManifold I M] [CompactSpace M] in
/-- A pointwise self-adjoint map of triples is self-adjoint. -/
private theorem coeFn_adjoint_halve {Φ : Lp TripleSpace 2 (frameVolume e) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e)}
    (hΦ : ∀ y : Lp TripleSpace 2 (frameVolume e),
      Φ y =ᵐ[frameVolume e] fun x => halveFunction (y x))
    (y : Lp TripleSpace 2 (frameVolume e)) :
    ContinuousLinearMap.adjoint Φ y =ᵐ[frameVolume e] fun x => halveFunction (y x) := by
  have h : ContinuousLinearMap.adjoint Φ y = Φ y := by
    refine ext_inner_right ℝ fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΦ y, hΦ z] with x h1 h2
    rw [h1, h2, inner_halveFunction]
  rw [h]
  exact hΦ y

/-- **Halving the function is a congruence without flow**: it is joined to the identity by
bijections. -/
theorem exists_halving :
    ∃ (Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e))
      (ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he)),
      (∀ y : Lp TripleSpace 2 (frameVolume e),
        ContinuousLinearMap.adjoint Φ.toContinuousLinearMap y =ᵐ[frameVolume e]
          fun x => halveFunction (y x)) ∧
      (∀ b, ∀ᵐ x ∂frameVolume e, (ΦX b).1 x =
        (scaleFunction 2⁻¹ (b.1 x).1, fun i => scaleFunction 2⁻¹ ((b.1 x).2 i))) ∧
      (∀ b, tripleIncl he (ΦX b) = Φ (tripleIncl he b)) ∧
      ∀ θ ∈ Icc (0 : ℝ) 1,
        Function.Bijective (mapSegment θ
          (ContinuousLinearMap.id ℝ (Lp TripleSpace 2 (frameVolume e))) Φ.toContinuousLinearMap) ∧
        Function.Bijective (mapSegment θ
          (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he)) ΦX.toContinuousLinearMap) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨Φ, ΦX, hΦ, hΦX, hΦj⟩ := exists_tripleTransport he he
    (B := fun _ => scaleFunction 2⁻¹) contMDiff_const fun x v w h => by
      simpa [Prod.ext_iff] using h
  refine ⟨Φ, ΦX, coeFn_adjoint_halve fun y => hΦ y, fun b => ?_, hΦj, ?_⟩
  · filter_upwards [hΦX b] with x hx
    rw [hx, jetTransportAt_self]
    simp [frameDeriv_fun_const]
  intro θ hθ
  have hne : (1 - θ) + θ * (2 : ℝ)⁻¹ ≠ 0 := ne_of_gt (by linarith [hθ.1, hθ.2])
  obtain ⟨Ψ, ΨX, hΨ, hΨX, -⟩ := exists_tripleTransport he he
    (B := fun _ => scaleFunction ((1 - θ) + θ * 2⁻¹)) contMDiff_const fun x v w h => by
      simpa [Prod.ext_iff, hne] using h
  have e1 : mapSegment θ (ContinuousLinearMap.id ℝ (Lp TripleSpace 2 (frameVolume e)))
      Φ.toContinuousLinearMap = Ψ.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun y => Lp.ext ?_
    rw [mapSegment_apply]
    filter_upwards [Lp.coeFn_add ((1 - θ) • y) (θ • Φ y), Lp.coeFn_smul (1 - θ) y,
      Lp.coeFn_smul θ (Φ y), hΦ y, hΨ y] with x a1 a2 a3 a4 a5
    refine a1.trans (Eq.trans ?_ a5.symm)
    rw [Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, a4]
    obtain ⟨v, hv⟩ := tripleEquiv.surjective (y x)
    rw [← hv]
    simp only [tripleConj_apply, ContinuousLinearEquiv.symm_apply_apply, ← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [← add_smul]
    · simp [← add_smul]
    · simp
      ring
  have e2 : mapSegment θ (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he))
      ΦX.toContinuousLinearMap = ΨX.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun b => Subtype.ext (Lp.ext ?_)
    rw [mapSegment_apply]
    filter_upwards [Lp.coeFn_add ((1 - θ) • b.1) (θ • (ΦX b).1), Lp.coeFn_smul (1 - θ) b.1,
      Lp.coeFn_smul θ (ΦX b).1, hΦX b, hΨX b] with x a1 a2 a3 a4 a5
    refine a1.trans (Eq.trans ?_ a5.symm)
    rw [Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, a4, jetTransportAt_self,
      jetTransportAt_self]
    have hlin : ∀ v : V₈, (1 - θ) • v + θ • scaleFunction 2⁻¹ v =
        scaleFunction ((1 - θ) + θ * 2⁻¹) v := fun v => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [← add_smul]
      · simp [← add_smul]
      · simp
        ring
    simp only [frameDeriv_fun_const, _root_.zero_apply, add_zero]
    exact Prod.ext (hlin _) (funext fun i => hlin _)
  rw [e1, e2]
  exact ⟨Ψ.bijective, ΨX.bijective⟩

omit [T2Space M] [CompactSpace M] in
/-- A congruence joined to the identity by bijections keeps the flows. -/
theorem segmentFlow_congruence_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace ↥(frameSobolevJets V₈ he)]
    {Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hΦj : ∀ b, tripleIncl he (ΦX b) = Φ (tripleIncl he b))
    (hseg : ∀ θ ∈ Icc (0 : ℝ) 1,
      Function.Bijective (mapSegment θ
        (ContinuousLinearMap.id ℝ (Lp TripleSpace 2 (frameVolume e))) Φ.toContinuousLinearMap) ∧
      Function.Bijective (mapSegment θ
        (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he)) ΦX.toContinuousLinearMap))
    {S : Y → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)} (hS : Continuous S)
    (hcr : ∀ p, SpectralFlow.CompactResolvent (tripleIncl he) (S p)) (x y : Y) :
    SpectralFlow.segmentFlow (tripleIncl he)
      (fun p => congruence (S p) Φ.toContinuousLinearMap ΦX.toContinuousLinearMap) x y =
    SpectralFlow.segmentFlow (tripleIncl he) S x y := by
  have hpath := segmentFlow_congruence_path (j := tripleIncl he) (j' := tripleIncl he) (x := x)
    (y := y) convex_univ hS.continuousOn (fun p _ => hcr p)
    (fun θ => mapSegment θ (ContinuousLinearMap.id ℝ (Lp TripleSpace 2 (frameVolume e)))
      Φ.toContinuousLinearMap)
    (fun θ => mapSegment θ (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he))
      ΦX.toContinuousLinearMap)
    (continuous_mapSegment _ _).continuousOn (continuous_mapSegment _ _).continuousOn hseg
    (fun θ _ a => by simp [mapSegment_apply, hΦj]) trivial trivial
  simp only [mapSegment_zero, mapSegment_one] at hpath
  have hid : ∀ p, congruence (S p) (ContinuousLinearMap.id ℝ (Lp TripleSpace 2 (frameVolume e)))
      (ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he)) = S p := fun p => by
    rw [congruence, ContinuousLinearMap.adjoint_id]
    rfl
  simp only [hid] at hpath
  exact hpath.symm

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- The operator with defect in scaled coordinates, at a point. -/
private theorem halveFunction_defect_apply (x : M) (c : C₇) (J : V₈ × (Fin 3 → V₈)) :
    halveFunction (tripleEquiv (linearizationSymbol he u x c.1 c.2
        (scaleFunction 2⁻¹ J.1, fun i => scaleFunction 2⁻¹ (J.2 i))) +
      tripleEquiv (scaleFunction 2 (turnDefect he q x
        (scaleFunction 2 (scaleFunction 2⁻¹ J.1))))) =
      tripleEquiv (scaledSymbol he u x c J + turnDefect he q x J.1) := by
  have h2 : ∀ v : V₈, scaleFunction 2⁻¹ (scaleFunction 2 v) = v := fun v => by simp
  have h2' : ∀ v : V₈, scaleFunction 2 (scaleFunction 2⁻¹ v) = v := fun v => by simp
  simp only [halveFunction, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ← map_add, ContinuousLinearEquiv.symm_apply_apply, h2']
  rw [map_add (scaleFunction 2⁻¹), h2]
  rfl

include hu hq hq1 in
/-- The turn by the direction and the field gives compatible maps of square one less. -/
theorem exists_turnTransport :
    ∃ (R : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e))
      (RX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)),
      (∀ y, R (R y) = -y) ∧ (∀ b, tripleIncl he (RX b) = R (tripleIncl he b)) ∧
      (∀ y : Lp TripleSpace 2 (frameVolume e), R y =ᵐ[frameVolume e] fun x =>
        tripleEquiv (turnPair (direction he u x, q x) (tripleEquiv.symm (y x)))) ∧
      ∀ b, ∀ᵐ x ∂frameVolume e, (RX b).1 x =
        (turnPair (direction he u x, q x) (b.1 x).1, fun i =>
          turnPair (direction he u x, q x) ((b.1 x).2 i) +
            turnPair (frameDeriv e i (direction he u) x, frameDeriv e i q x) (b.1 x).1) := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hL : ContMDiff 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) 𝓘(ℝ, V₈ →L[ℝ] V₈) ∞
      (turnPair : (Fin 3 → ℝ) × (Fin 3 → ℝ) →L[ℝ] V₈ →L[ℝ] V₈) := ContinuousLinearMap.contMDiff _
  have hB : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈) ∞ fun x => turnPair (direction he u x, q x) :=
    hL.comp (hdir.prodMk_space hq)
  have hunit : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x => by
    rw [← direction_sq_add_sq_add_sq he u (hu.2 x)]
    simp [dotProduct, Fin.sum_univ_three, sq]
  have hB2 : ∀ x v, turnPair (direction he u x, q x) (turnPair (direction he u x, q x) v) = -v :=
    fun x => turnPair_turnPair (hunit x) (hq1 x)
  obtain ⟨R, RX, hR, hRX, hRj⟩ := exists_tripleTransport he he hB fun x v w h => by
    have := congrArg (turnPair (direction he u x, q x)) h
    rwa [hB2, hB2, neg_inj] at this
  refine ⟨R, RX, fun y => Lp.ext ?_, hRj, fun y => hR y, fun b => ?_⟩
  · filter_upwards [hR (R y), hR y, Lp.coeFn_neg y] with x h1 h2 h3
    rw [h1, h2, h3]
    simp [hB2]
  have hd : ∀ i x, frameDeriv e i (fun y => turnPair (direction he u y, q y)) x =
      turnPair (frameDeriv e i (direction he u) x, frameDeriv e i q x) := fun i x => by
    have hf : MDifferentiableAt I 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
        (fun y => (direction he u y, q y)) x := (hdir.prodMk_space hq).mdifferentiableAt (by simp)
    refine (frameDeriv_clm_apply (V := (Fin 3 → ℝ) × (Fin 3 → ℝ)) (W := V₈ →L[ℝ] V₈) e i
      turnPair hf).trans ?_
    refine congrArg _ ?_
    exact Prod.ext (frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ _ _) hf).symm
      (frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ _ _) hf).symm
  filter_upwards [hRX b] with x hx
  rw [hx, jetTransportAt_self]
  simp only [hd]

include hu in
/-- The halved operator with the whole defect in scaled coordinates. -/
theorem coeFn_congruence_defectFamily
    {Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hadj : ∀ y : Lp TripleSpace 2 (frameVolume e),
      ContinuousLinearMap.adjoint Φ.toContinuousLinearMap y =ᵐ[frameVolume e]
        fun x => halveFunction (y x))
    (hΦX : ∀ b, ∀ᵐ x ∂frameVolume e, (ΦX b).1 x =
      (scaleFunction 2⁻¹ (b.1 x).1, fun i => scaleFunction 2⁻¹ ((b.1 x).2 i)))
    (p : Lp C₇ 4 (frameVolume e)) (b : ↥(frameSobolevJets V₈ he)) :
    congruence (defectFamily hE he hu hq (p, 1)) Φ.toContinuousLinearMap ΦX.toContinuousLinearMap b
      =ᵐ[frameVolume e] fun x => tripleEquiv
        (scaledSymbol he u x (p x) (b.1 x) + turnDefect he q x (b.1 x).1) := by
  filter_upwards [hadj (defectFamily hE he hu hq (p, 1) (ΦX b)),
    Lp.coeFn_add (linearizationL hE he hu p (ΦX b)) ((1 : ℝ) • defectL hE he hq (ΦX b)),
    Lp.coeFn_smul (1 : ℝ) (defectL hE he hq (ΦX b)),
    coeFn_linearizationL hE he hu p (ΦX b), coeFn_defectL hE he hq (ΦX b), hΦX b]
    with x a0 a1 a2 a3 a4 a5
  refine a0.trans ?_
  rw [show defectFamily hE he hu hq (p, 1) (ΦX b) x = _ from a1, Pi.add_apply, a2,
    Pi.smul_apply, one_smul, a3, a4, a5]
  exact halveFunction_defect_apply he x (p x) (b.1 x)

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
include hu hq hq1 in
/-- The halved operator at a turned configuration commutes with the turn, pointwise. -/
private theorem scaledSymbol_turn_of_isTurned {p : Lp C₇ 4 (frameVolume e)}
    (hp : IsTurned he u q p) :
    ∀ᵐ x ∂frameVolume e, ∀ J : V₈ × (Fin 3 → V₈),
      scaledSymbol he u x (p x) (turnPair (direction he u x, q x) J.1, fun i =>
          turnPair (direction he u x, q x) (J.2 i) +
            turnPair (frameDeriv e i (direction he u) x, frameDeriv e i q x) J.1) +
          turnDefect he q x (turnPair (direction he u x, q x) J.1) =
        turnPair (direction he u x, q x) (scaledSymbol he u x (p x) J + turnDefect he q x J.1) := by
  filter_upwards [hp] with x hx J
  have hpx : p x = ((((p x).1.re : ℝ) : ℍ[ℝ]), (p x).2) := Prod.ext hx.1 rfl
  rw [hpx]
  exact scaledSymbol_turn he hu.2 (contMDiff_direction he u hu.1 hu.2) (hq1 x)
    (dotProduct_frameDeriv_of_unit hq hq1 · x) _ _
    (hx.2.imp_left fun h => by simpa using congrArg QuaternionAlgebra.re h) J

include hu hq hq1 in
/-- At a turned configuration the halved operator with the whole defect commutes with the turn. -/
theorem congruence_defectFamily_turn
    {Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hadj : ∀ y : Lp TripleSpace 2 (frameVolume e),
      ContinuousLinearMap.adjoint Φ.toContinuousLinearMap y =ᵐ[frameVolume e]
        fun x => halveFunction (y x))
    (hΦX : ∀ b, ∀ᵐ x ∂frameVolume e, (ΦX b).1 x =
      (scaleFunction 2⁻¹ (b.1 x).1, fun i => scaleFunction 2⁻¹ ((b.1 x).2 i)))
    {R : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {RX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)}
    (hR : ∀ y : Lp TripleSpace 2 (frameVolume e), R y =ᵐ[frameVolume e] fun x =>
      tripleEquiv (turnPair (direction he u x, q x) (tripleEquiv.symm (y x))))
    (hRX : ∀ b, ∀ᵐ x ∂frameVolume e, (RX b).1 x =
      (turnPair (direction he u x, q x) (b.1 x).1, fun i =>
        turnPair (direction he u x, q x) ((b.1 x).2 i) +
          turnPair (frameDeriv e i (direction he u) x, frameDeriv e i q x) (b.1 x).1))
    {p : Lp C₇ 4 (frameVolume e)} (hp : IsTurned he u q p) (a : ↥(frameSobolevJets V₈ he)) :
    congruence (defectFamily hE he hu hq (p, 1)) Φ.toContinuousLinearMap ΦX.toContinuousLinearMap
      (RX a) = R (congruence (defectFamily hE he hu hq (p, 1)) Φ.toContinuousLinearMap
        ΦX.toContinuousLinearMap a) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_congruence_defectFamily hE he hu hq hadj hΦX p (RX a),
    hR (congruence (defectFamily hE he hu hq (p, 1)) Φ.toContinuousLinearMap
      ΦX.toContinuousLinearMap a),
    coeFn_congruence_defectFamily hE he hu hq hadj hΦX p a, hRX a,
    scaledSymbol_turn_of_isTurned he hu hq hq1 hp] with x b1 b2 b3 b4 b5
  rw [b1, b2, b3, b4, ContinuousLinearEquiv.symm_apply_apply, b5]

/-- A flow is even when the operators commute with a map of square minus one. -/
private theorem even_segmentFlow_of_turn {Y 𝓗 X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {j : X →L[ℝ] 𝓗} {S : Y → X →L[ℝ] 𝓗}
    (hS : Continuous S) (hcr : ∀ y, SpectralFlow.CompactResolvent j (S y)) (hj : Function.Injective j)
    {x y : Y} (R : 𝓗 ≃L[ℝ] 𝓗) (RX : X → X) (hR : ∀ v, R (R v) = -v)
    (hjR : ∀ a, j (RX a) = R (j a))
    (hcomm : ∀ (t : ℝ) a, S (lineMap x y t) (RX a) = R (S (lineMap x y t) a)) :
    Even (SpectralFlow.segmentFlow j S x y) := by
  refine even_segmentFlow (S := S) convex_univ hS.continuousOn (fun z _ => hcr z) trivial trivial
    R.toLinearEquiv.toLinearMap RX (fun v => ?_) hjR (fun t _ a => hcomm t a) fun t _ a ha => ?_
  · show R (R (R (R v))) = v
    rw [hR, hR, neg_neg]
  · have h : R (R (j a)) = j a := ha
    have h2 : (2 : ℝ) • j a = 0 := by rw [two_smul, ← sub_eq_zero.2 h.symm, hR, sub_neg_eq_add]
    rw [hj ((smul_eq_zero.1 h2).resolve_left two_ne_zero |>.trans (map_zero j).symm), map_zero,
      map_zero]

include hq1 in
/-- **The flow between turned configurations with the whole defect is even.** -/
theorem even_segmentFlow_defectFamily {c c' : Lp C₇ 4 (frameVolume e)} (hc : IsTurned he u q c)
    (hc' : IsTurned he u q c') :
    Even (SpectralFlow.segmentFlow (tripleIncl he) (defectFamily hE he hu hq) (c, 1) (c', 1)) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨Φ, ΦX, hadj, hΦX, hΦj, hseg⟩ := exists_halving (e := e) he
  obtain ⟨R, RX, hR2, hRj, hR, hRX⟩ := exists_turnTransport he hu hq hq1
  rw [← segmentFlow_congruence_eq he hΦj hseg (continuous_defectFamily hE he hu hq)
    (compactResolvent_defectFamily hE he hu hq hq1)]
  refine even_segmentFlow_of_turn ?_ (fun z => compactResolvent_congruence
    (compactResolvent_defectFamily hE he hu hq hq1 z) Φ ΦX hΦj) (injective_tripleIncl he) R RX hR2
    hRj fun t a => ?_
  · exact continuousOn_univ.1 ((continuous_defectFamily hE he hu hq).continuousOn.congruence
      continuousOn_const continuousOn_const)
  have hline : AffineMap.lineMap (c, (1 : ℝ)) (c', (1 : ℝ)) t =
      (AffineMap.lineMap c c' t, 1) := by simp [lineMap_apply_module]
  rw [hline]
  exact congruence_defectFamily_turn hE he hu hq hq1 hadj hΦX hR hRX (hc.lineMap he hc' t) a

end SeibergWitten

end
