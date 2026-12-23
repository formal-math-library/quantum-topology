/-
Small zeros of the equations completed by the gauge condition are monopoles.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.GaugeKernel
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Perturbed
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Regularity
import Canon.Lemmas.SeibergWitten.Cylinder.EndPersistence
import Canon.Lemmas.SeibergWitten.TurnDefect.Operator

/-!
# Small zeros on a manifold with an end are monopoles

For a perturbation which integrates to zero against the differentials of functions with compact
support, the equations at a smooth configuration are orthogonal to its gauge directions, compact
manifold or not.  So let a jet `y` of class `L²_1` solve the equations completed by the gauge
condition at `c`, and let the gauge directions at `c` bound functions.  The residual at `c + y` is
minus the gauge direction at `c` of the function `φ` of `y`, and it is orthogonal to the gauge
direction of `φ` at `c + y`, which differs from that at `c` by a product of `φ` and `y`.  When
`y` is small this forces `φ = 0`, so `c + y` is a monopole.

## Main results

* `SeibergWitten.Cylinder.integral_configurationPairing_gaugeDirectionField`: the orthogonality.
* `SeibergWitten.Cylinder.exists_isEndMonopole_of_small_zero`: the monopole.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → C₇} {s : ℝ}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

section Orthogonal

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
include hu

set_option maxHeartbeats 800000 in
/-- **The equations are orthogonal to the gauge orbits up to the differential of the
perturbation**: at a smooth configuration the product with the gauge direction of a function `w`
with compact support integrates to `-2` times the integral of `dw ∧ η`. -/
theorem integral_configurationPairing_gaugeDirectionField
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hwc : HasCompactSupport w) :
    ∫ x, configurationPairing (seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x))
        (gaugeDirectionField he u f w x) ∂frameVolume e =
      -2 * ∫ x, ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x] ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hdd := fun x => dotProduct_direction_self he u (hu.2 x)
  have hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => by
      rw [← hdd x]
      simp [dotProduct, Fin.sum_univ_three, sq]
  set n := direction he u with hndef
  set G := gaugeDirectionField he u f w with hGdef
  obtain ⟨hG, hjet⟩ := gaugeDirectionField_jet he hdir (hf.of_le (by simp)) hw
  have hGc : HasCompactSupport G := hwc.mono' fun x hx => by
    by_contra hn'
    refine hx ?_
    simp [hGdef, gaugeDirectionField, image_eq_zero_of_notMem_tsupport hn',
      frameDeriv_eq_zero_of_notMem_tsupport e _ hn', Prod.ext_iff, funext_iff]
  -- the boundary form on the pairs and on their one-forms
  let B : Fin 3 → C₇ →L[ℝ] C₇ →L[ℝ] ℝ := fun i =>
    (chernSimonsDiracBoundary i).toContinuousBilinearMap
  let L₀ : C₇ →L[ℝ] C₇ := (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  let W : Fin 3 → M → ℝ := fun i x => (B i + (B i).bilinearComp L₀ L₀) (f x) (G x)
  have hW : ∀ i, ContMDiff I 𝓘(ℝ) 1 (W i) := fun i =>
    contMDiff_bilin (B i + (B i).bilinearComp L₀ L₀) (hf.of_le (by simp)) hG
  have hWc : ∀ i, HasCompactSupport (W i) := fun i =>
    hGc.mono fun x hx h0 => hx (by simp [W, h0])
  have hdW : ∀ i x, frameDeriv e i (W i) x =
      (B i + (B i).bilinearComp L₀ L₀) (frameDeriv e i f x) (G x) +
        (B i + (B i).bilinearComp L₀ L₀) (f x) (frameDeriv e i G x) := fun i x =>
    frameDeriv_fun_bilin e i _ (hf.mdifferentiableAt (by simp))
      (hG.mdifferentiableAt one_ne_zero)
  -- the pointwise identity
  have key : ∀ x, configurationPairing (seibergWittenAt he u η x
      (f x, fun i => frameDeriv e i f x)) (G x) =
      -(1 / 2) * ∑ i, (frameDeriv e i (W i) x + frameDivergence he i x * W i x) -
        2 * ∑ k, frameDeriv e k w x * curvature he u x 0 0 (k + 1) (k + 2) -
        2 * ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x] := fun x => by
    have hA := configurationPairing_seibergWittenAt_gaugeDirectionJet he u η x
      (fun i => frameDeriv e i n x)
      (fun i => frameDeriv_imQ_direction_of_contMDiff he (hdir.of_le (by simp)) i x) (hn x)
      (f x, fun i => frameDeriv e i f x) (w x) (fun k => frameDeriv e k w x)
      (fun i j => frameDeriv e i (frameDeriv e j w) x)
      (fun i j => frameDeriv_frameDeriv_sub he i j hw x)
    rw [← hjet x] at hA
    have e2 : ∀ i, (frameDeriv e i G x).2 =
        (2 : ℝ) • fun j => frameDeriv e i (frameDeriv e j w) x := fun i => by
      have h2 := congrArg (fun J => (J.2 i).2) (hjet x)
      exact h2
    have e3 : (G x).2 = (2 : ℝ) • fun k => frameDeriv e k w x := rfl
    refine hA.trans ?_
    simp only [hdW, chernSimonsDiracDivergence, mul_add, Finset.sum_add_distrib]
    simp only [W, B, L₀, _root_.add_apply, ContinuousLinearMap.bilinearComp_apply,
      LinearMap.toContinuousBilinearMap_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, mul_add,
      Finset.sum_add_distrib]
    simp only [hGdef] at e2 e3 ⊢
    simp only [e2, e3]
    ring
  obtain ⟨i3, z3⟩ := integral_sum_frameDeriv_mul_curvature_zero he hdir hn
    (fun i x => dotProduct_frameDeriv_of_unit hdir hdd i x) hw hwc
  have i1 : Integrable (fun x => ∑ i, (frameDeriv e i (W i) x + frameDivergence he i x * W i x))
      (frameVolume e) := integrable_finsetSum _ fun i _ => by
    simpa only [smul_eq_mul] using
      integrable_frameDeriv_add_frameDivergence_smul he i (hW i) (hWc i)
  have i2 : Integrable (fun x => ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x])
      (frameVolume e) := integrable_finsetSum _ fun k _ =>
    Continuous.integrable_of_hasCompactSupport
      ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hw).continuous.mul
        (hη _ _).continuous)
      (HasCompactSupport.mul_right (hwc.mono' fun x hx => by
        by_contra h0
        exact hx (frameDeriv_eq_zero_of_notMem_tsupport e _ h0)))
  have i3' := i3.const_mul 2
  have i1' := i1.const_mul (-(1 / 2))
  rw [integral_congr_ae (ae_of_all _ key), integral_sub, integral_sub, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_sum_frameDeriv_add_frameDivergence_mul (he := he) hW hWc, z3]
  · ring
  exacts [i1', i3', i1'.sub i3', i2.const_mul 2]

end Orthogonal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The cross term with a function is a spinor. -/
private theorem tripleCross_function_apply (x : M) (v : V₈) (k : ℝ) :
    tripleCross he u x v (functionTriple k) =
      tripleEquiv (k • (v.1 * imQ (direction he u x)), 0, 0) := by
  rw [functionTriple_apply, tripleCross_apply, linearizationCross_function, tripleToPair_apply]

/-- The gauge direction of a function at a shifted configuration, on triples. -/
private theorem gaugeDirection_shift (n : Fin 3 → ℝ) (p q : ℍ[ℝ]) (k : ℝ) (d : Fin 3 → ℝ) :
    tripleEquiv ((k • (p * imQ n), (2 : ℝ) • d, 0) : V₈) +
        tripleEquiv ((k • (q * imQ n), 0, 0) : V₈) =
      pairToTripleSpace ((k • ((p + q) * imQ n), (2 : ℝ) • d) : C₇) := by
  rw [← map_add]
  simp [pairToTripleSpace, add_mul]

/-- A jet of a triple is the jet of its pair and the jet of its function. -/
private theorem jet_eq_pair_add_function (J : V₈ × (Fin 3 → V₈)) :
    J = pairJetToTriple (tripleToPair J.1, fun i => tripleToPair (J.2 i)) +
      ((0, 0, J.1.2.2), fun i => (0, 0, (J.2 i).2.2)) := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    (funext fun i => Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp

/-- A vector orthogonal to a sum of itself with a smaller one vanishes. -/
private theorem eq_zero_of_inner_add_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {g q : V} {θ : ℝ} (hθ : θ < 1) (h : ⟪g, g + q⟫ = 0)
    (hq : ‖q‖ ≤ θ * ‖g‖) : g = 0 := by
  rw [inner_add_right, real_inner_self_eq_norm_mul_norm] at h
  have h1 := (abs_le.1 ((abs_real_inner_le_norm g q).trans
    (mul_le_mul_of_nonneg_left hq (norm_nonneg g)))).1
  refine norm_le_zero_iff.1 (le_of_not_gt fun hg => ?_)
  nlinarith [mul_pos hg hg]

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

omit [T2Space M] [SigmaCompactSpace M] in
/-- At a solution of the completed equations the residual at the pair is minus the gauge
direction of the function, and the gauge condition holds. -/
private theorem ae_residual_of_endEquation
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (y : ↥(frameSobolevJets V₈ he))
    (heq : ∀ᵐ x ∂frameVolume e,
      pairToTripleSpace (seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)) +
        boundedLinearization he u c hc y x +
        endQuadratic (direction he u x) (y.1 x).1 (y.1 x).1 = 0) :
    ∀ᵐ x ∂frameVolume e, (linearizationSymbol he u x (c x).1 (c x).2 (y.1 x)).2.2 = 0 ∧
      pairToTripleSpace (seibergWittenAt he u η x (c x + tripleToPair (y.1 x).1,
        fun i => frameDeriv e i c x + tripleToPair ((y.1 x).2 i))) =
      -gaugeImage he u c hc (jetCompL he functionPart y) x := by
  filter_upwards [heq, coeFn_boundedLinearization hc y,
    coeFn_gaugeImage hc (jetCompL he functionPart y), coeFn_jetCompL he functionPart y]
    with x hx h1 h2 h3
  rw [h1, endQuadratic_eq] at hx
  set J : V₈ × (Fin 3 → V₈) := y.1 x
  have h0 := congrArg (tripleEquiv.symm : TripleSpace →L[ℝ] V₈) hx
  simp only [pairToTripleSpace, map_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, map_zero] at h0
  refine ⟨by simpa using congrArg (fun v : V₈ => v.2.2) h0, ?_⟩
  have hp := congrArg tripleToPair h0
  simp only [map_add, map_zero] at hp
  have hL : linearizationSymbol he u x (c x).1 (c x).2 J =
      linearizationSymbol he u x (c x).1 (c x).2
        (pairJetToTriple (tripleToPair J.1, fun i => tripleToPair (J.2 i))) +
      linearizationSymbol he u x (c x).1 (c x).2 ((0, 0, J.1.2.2), fun i => (0, 0, (J.2 i).2.2)) :=
    (congrArg _ (jet_eq_pair_add_function J)).trans
      ((linearizationAt he u x (c x).1 (c x).2).map_add _ _)
  rw [hL, linearizationSymbol_function_jet, map_add] at hp
  rw [h2, h3, show ((c x + tripleToPair J.1, fun i => frameDeriv e i c x + tripleToPair (J.2 i)) :
      C₇ × (Fin 3 → C₇)) = (c x, fun i => frameDeriv e i c x) +
        (tripleToPair J.1, fun i => tripleToPair (J.2 i)) from rfl,
    seibergWittenAt_add_quadratic]
  simp only [functionPart_apply, pairToTripleSpace, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ← map_neg]
  refine congrArg tripleEquiv ?_
  simp only [pairToTriple_apply, tripleToPair_apply] at hp ⊢
  have p1 := congrArg Prod.fst hp
  have p2 := congrArg Prod.snd hp
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at p1 p2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ p1)
    simp only [Prod.fst_add]
    abel
  · refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ p2)
    simp only [Prod.snd_add]
    abel
  · simp

variable (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
  (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))

include hu hend in
/-- The gauge direction of the function of a solution is orthogonal to the gauge directions at the
shifted configuration. -/
private theorem orth_gaugeImage
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    (hη0 : ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w → HasCompactSupport w →
      ∫ x, ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x] ∂frameVolume e = 0)
    (y : ↥(frameSobolevJets V₈ he)) {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hfy : ∀ᵐ x ∂frameVolume e, f x = c x + tripleToPair (y.1 x).1)
    {φ : ↥(frameSobolevJets ℝ he)} (hres : ∀ᵐ x ∂frameVolume e,
      pairToTripleSpace (seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)) =
      -gaugeImage he u c hc φ x)
    {Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e)}
    (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)
    (k : ↥(frameSobolevJets ℝ he)) :
    ⟪gaugeImage he u c hc φ, gaugeImage he u c hc k + Q y (jetCompL he functionTriple k)⟫ = 0 := by
  refine induction_on_smooth_function hend
    (P := fun k => ⟪gaugeImage he u c hc φ,
      gaugeImage he u c hc k + Q y (jetCompL he functionTriple k)⟫ = 0)
    (isClosed_eq (continuous_const.inner ((gaugeImage he u c hc).continuous.add
      ((Q y).continuous.comp (jetCompL he functionTriple).continuous))) continuous_const)
    (fun K w hw hwc hK => ?_) k
  have h0 := integral_configurationPairing_gaugeDirectionField (he := he) hu hη hf hw hwc
  rw [hη0 w hw hwc, mul_zero] at h0
  rw [L2.inner_def, ← neg_eq_zero, ← integral_neg, ← h0]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (gaugeImage he u c hc K) (Q y (jetCompL he functionTriple K)), coeFn_gaugeImage hc K, hQ y (jetCompL he functionTriple K),
    coeFn_jetCompL he functionTriple K, hK, hfy, hres] with x g1 g2 g3 g4 g5 g6 g7
  rw [g1, Pi.add_apply, g2, g3, g4, g5, tripleCross_function_apply, gaugeDirection_shift,
    ← inner_neg_left, ← g7,
    show (((c x).1 + (y.1 x).1.1) : ℍ[ℝ]) = (f x).1 by rw [g6]; simp]
  exact inner_tripleEquiv_pairToTriple _ _

include hu hend in
/-- The function of a small solution of the completed equations vanishes. -/
private theorem function_eq_zero_of_small
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    (hη0 : ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w → HasCompactSupport w →
      ∫ x, ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x] ∂frameVolume e = 0)
    {S₄ : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S₄ * ENNReal.ofReal ‖J‖)
    {b : ℝ≥0} (hb : ∀ x v w, ‖tripleCross he u x v w‖ ≤ b * ‖v‖ * ‖w‖)
    {C : ℝ} (hCb : ∀ J, ‖J‖ ≤ C * ‖boundedLinearization he u c hc J‖)
    (y : ↥(frameSobolevJets V₈ he)) (hsmall : C * (b * S₄ * S₄) * ‖y‖ < 1)
    {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hfy : ∀ᵐ x ∂frameVolume e, f x = c x + tripleToPair (y.1 x).1)
    (hres : ∀ᵐ x ∂frameVolume e,
      pairToTripleSpace (seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)) =
      -gaugeImage he u c hc (jetCompL he functionPart y) x) :
    ∀ᵐ x ∂frameVolume e, (y.1 x).1.2.2 = 0 := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  set G := gaugeImage he u c hc
  set F := jetCompL he functionTriple
  set φ := jetCompL he functionPart y
  obtain ⟨Q, hQ⟩ := exists_endBilin (q := tripleCross he u) (aestronglyMeasurable_tripleCross hu)
    hb hsob
  have horth := orth_gaugeImage hu hend hc hη hη0 y hf hfy hres hQ
  -- the gauge direction of the function vanishes
  have h2 : G φ = 0 := eq_zero_of_inner_add_eq_zero hsmall (horth φ) <|
    calc ‖Q y (F φ)‖ ≤ ‖Q‖ * ‖y‖ * ‖F φ‖ := Q.le_opNorm₂ _ _
      _ ≤ (b * S₄ * S₄) * ‖y‖ * (C * ‖G φ‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (norm_endBilin_le hsob hb hQ) (norm_nonneg y))
          (hCb (F φ)) (norm_nonneg (F φ)) (by positivity)
      _ = _ := by ring
  have h3 : F φ = 0 := norm_le_zero_iff.1 ((hCb (F φ)).trans_eq (by
    rw [show boundedLinearization he u c hc (F φ) = G φ from rfl, h2, norm_zero, mul_zero]))
  filter_upwards [coeFn_jetCompL he functionTriple φ, coeFn_jetCompL he functionPart y,
    Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)] with x q1 q2 q3
  rw [show jetCompL he functionTriple φ = 0 from h3, ZeroMemClass.coe_zero, q3] at q1
  have h4 := congrArg (fun v => v.1.2.2) q1
  rw [show φ.1 x = _ from q2] at h4
  simpa using h4.symm

include hu hend hs hlim in
/-- **A small solution of the completed equations is a monopole**: if the jet `y` solves them at
the smooth `c` and is small against the bound below of the operator there, then `c + y` is a
monopole, and `y` has no function. -/
theorem exists_isEndMonopole_of_small_zero (hE : finrank ℝ E = 3)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    (hη0 : ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w → HasCompactSupport w →
      ∫ x, ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x] ∂frameVolume e = 0)
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c) {R : M → C₇}
    (hcR : MemLp (fun x => c x - R x) 2 (frameVolume e))
    (hcR' : ∀ i, MemLp (fun x => frameDeriv e i c x - frameDeriv e i R x) 2 (frameVolume e))
    {S₄ : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S₄ * ENNReal.ofReal ‖J‖)
    {b : ℝ≥0} (hb : ∀ x v w, ‖tripleCross he u x v w‖ ≤ b * ‖v‖ * ‖w‖)
    {C : ℝ} (hCb : ∀ J, ‖J‖ ≤ C * ‖boundedLinearization he u c hc J‖)
    (y : ↥(frameSobolevJets V₈ he)) (hsmall : C * (b * S₄ * S₄) * ‖y‖ < 1)
    (heq : ∀ᵐ x ∂frameVolume e,
      pairToTripleSpace (seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)) +
        boundedLinearization he u c hc y x +
        endQuadratic (direction he u x) (y.1 x).1 (y.1 x).1 = 0) :
    ∃ g : M → C₇, IsEndMonopole he u η R g ∧ ∀ᵐ x ∂frameVolume e,
      g x = c x + tripleToPair (y.1 x).1 ∧
        (∀ i, frameDeriv e i g x = frameDeriv e i c x + tripleToPair ((y.1 x).2 i)) ∧
        (y.1 x).1.2.2 = 0 := by
  obtain ⟨K, hK⟩ := exists_norm_endQuadratic_le
  obtain ⟨w, hw, hyw⟩ := exists_contMDiff_of_endEquation hend hs hu hc hlim hsob
    (r := fun _ => 0) (fun _ _ _ _ => by simp) (Br := 0) (fun _ _ _ => by simp)
    (q := fun x => endQuadratic (direction he u x)) (fun x => endQuadratic_comm _)
    (fun x h p p' => by
      rw [endQuadratic_apply, endQuadratic_apply, real_inner_smul_left, real_inner_smul_right,
        inner_pairPotentialAt he hu])
    (fun x v w => hK _ (norm_direction_le_one he u x) v w)
    hE hcs contMDiff_const (contMDiff_endQuadratic hu) 0 y (b₀ := fun _ => 0) contMDiff_const
    (by filter_upwards [Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)] with x hx
        rw [ZeroMemClass.coe_zero, hx]
        rfl)
    (a := fun x => pairToTripleSpace
      (-seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)))
    (pairToTripleSpace.contMDiff.comp (contMDiff_seibergWittenAt_jet hu hη hcs).neg)
    (heq.mono fun x hx => by
      rw [_root_.zero_apply, _root_.zero_apply, add_zero, map_neg, eq_neg_iff_add_eq_zero, ← hx]
      abel)
  set f : M → C₇ := fun x => c x + tripleToPair (w x) with hfdef
  have hwP : ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => tripleToPair (w x) := tripleToPair.contMDiff.comp hw
  have hfd : ∀ i x, frameDeriv e i f x =
      frameDeriv e i c x + tripleToPair (frameDeriv e i w x) := fun i x => by
    rw [hfdef, frameDeriv_fun_add e i (hcs.mdifferentiableAt (by simp))
      (hwP.mdifferentiableAt (by simp)),
      frameDeriv_clm_apply e i tripleToPair (hw.mdifferentiableAt (by simp))]
  have hres := ae_residual_of_endEquation hc y heq
  have hfun := function_eq_zero_of_small hu hend hc hη hη0 hsob hb hCb y hsmall
    (hcs.add hwP) (f := f) (by filter_upwards [hyw] with x hx; rw [hx]) (by
      filter_upwards [hres, hyw] with x hx hx'
      rw [← hx.2, hx']
      exact congrArg (fun d => pairToTripleSpace (seibergWittenAt he u η x (f x, d)))
        (funext fun i => hfd i x))
  have hfun' : jetCompL he functionPart y = 0 := Subtype.ext (Lp.ext (by
    have hd : ∀ᵐ x ∂frameVolume e, ∀ i, ((y.1 x).2 i).2.2 = 0 := ae_all_iff.2 fun i =>
      (((y.2 i).clm_comp functionPart).congr hfun (ae_eq_refl _)).ae_eq (isWeakFrameDeriv_zero he i)
    filter_upwards [coeFn_jetCompL he functionPart y, hfun, hd,
      Lp.coeFn_zero (ℝ × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h1 h2 h3 h4
    rw [h1, ZeroMemClass.coe_zero, h4]
    exact Prod.ext (by simpa using h2) (funext fun i => by simpa using h3 i)))
  obtain ⟨g, hg, hgy⟩ := exists_isEndMonopole_of_jet hend hs hu hc hlim hsob hE hη hcs hcR hcR' y
    hfun (hres.mono fun x hx => hx.1) (by
      filter_upwards [hres, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x hx h0
      have h := hx.2
      rw [hfun', map_zero, h0, Pi.zero_apply, neg_zero] at h
      simpa [pairToTripleSpace, Prod.ext_iff] using h)
  exact ⟨g, hg, by filter_upwards [hgy, hfun] with x h1 h2; exact ⟨h1.1, h1.2, h2⟩⟩

end SeibergWitten.Cylinder

end
