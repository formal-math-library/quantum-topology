/-
The small solutions of the gauge fixed equations are monopoles.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Newton
import Canon.Lemmas.SeibergWitten.Invariance.Decomposition
import Canon.Lemmas.SeibergWitten.FrameTransport.GaugeOrthogonal

/-!
# Monopoles near an approximate monopole

For a perturbation which is weakly closed the equations at a configuration are orthogonal to its
orbit direction.  So a small solution `(h, f)` of the gauge fixed equations at `c` has `f = 0`:
`c + h` is a monopole with `h` in the slice at `c`, and the only one nearby.

## Main definitions

* `SeibergWitten.Cylinder.IsWeaklyClosed`: closed perturbations, tested on smooth functions.
* `SeibergWitten.Cylinder.IsInSlice`: the slice at a configuration.

## Main results

* `SeibergWitten.Cylinder.exists_orbitColumn`: the column, orthogonal to the equations.
* `SeibergWitten.Cylinder.existsUnique_isMonopole_near`: the monopole nearby.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open Set Filter Manifold Quaternion MeasureTheory Module Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The spinor part of the orbit direction, as a bilinear map. -/
def orbitSpinor (n : Fin 3 → ℝ) : C₇ →L[ℝ] ℝ →L[ℝ] C₇ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] C₇ →L[ℝ] C₇).flip ∘L
    (ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ) ∘L
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ n) ∘L ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))

/-- Its value. -/
theorem orbitSpinor_apply (n : Fin 3 → ℝ) (p : C₇) (w : ℝ) :
    orbitSpinor n p w = (w • (p.1 * imQ n), 0) := by
  simp [orbitSpinor]

/-- The bound of the orbit direction in the configuration. -/
def orbitConstant : ℝ :=
  ‖pairToTripleSpace‖ * ‖imQCLM‖ * ‖tripleToPair‖ *
    ‖(ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))‖

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The perturbation is closed, tested on smooth functions. -/
def IsWeaklyClosed (e : Fin 3 → (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w →
    ∫ x, ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x] ∂frameVolume e = 0

/-- The increment `h` is in the slice at `c`. -/
def IsInSlice (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c h : Configuration he) : Prop :=
  ∀ᵐ y ∂frameVolume e, (linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2
    (pairJetToTriple (h.1 y))).2.2 = 0

variable {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The orbit column**, and the equations are orthogonal to it. -/
theorem exists_orbitColumn (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e)) (hcl : IsWeaklyClosed e η) :
    ∃ G : Configuration he → ↥(frameSobolevJets ℝ he) → Lp C₇ 2 (frameVolume e),
      (∀ c w, G c w =ᵐ[frameVolume e] fun y =>
        ((w.1 y).1 • ((c.1 y).1.1 * imQ (direction he u y)), (2 : ℝ) • (w.1 y).2)) ∧
      ∀ (c : Configuration he) (w : ↥(frameSobolevJets ℝ he)) (Y : Lp C₇ 2 (frameVolume e)),
        (Y =ᵐ[frameVolume e] fun y => seibergWittenAt he u η y (c.1 y)) →
        ⟪pairEmbedding (frameVolume e) Y, pairEmbedding (frameVolume e) (G c w)⟫ = 0 := by
  have := isFiniteMeasure_frameVolume he
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hq : Continuous fun y => imQ (direction he u y) := continuous_imQ.comp hdir.continuous
  have hBc : Continuous fun y => orbitSpinor (direction he u y) :=
    continuous_toContinuousLinearMap fun p => continuous_toContinuousLinearMap fun w => by
      simp only [orbitSpinor_apply]
      fun_prop
  obtain ⟨B, hB⟩ := exists_bilinLp hE he hBc
  obtain ⟨Q, D, -, -, hF⟩ := exists_monopoleMap hE he hu.1 hu.2
  obtain ⟨F, hF0, hFd, -⟩ := hF η hη
  refine ⟨fun c w => B c w + (2 : ℝ) • exactPair he w, fun c w => ?_, fun c w Y hY => ?_⟩
  · filter_upwards [Lp.coeFn_add (B c w) ((2 : ℝ) • exactPair he w), hB c w,
      Lp.coeFn_smul (2 : ℝ) (exactPair he w), coeFn_exactPair he w] with y h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, orbitSpinor_apply]
    simp
  obtain rfl : Y = F c := Lp.ext (hY.trans (hF0 c).1.symm)
  have hcont : Continuous fun p : Configuration he × ↥(frameSobolevJets ℝ he) =>
      ⟪pairEmbedding (frameVolume e) (F p.1),
        pairEmbedding (frameVolume e) (B p.1 p.2 + (2 : ℝ) • exactPair he p.2)⟫ :=
    continuous_inner_pairEmbedding ((hFd 0).2.continuous.comp continuous_fst)
      (((B.continuous.comp continuous_fst).clm_apply continuous_snd).add
        (((2 : ℝ) • exactPair he).continuous.comp continuous_snd))
  obtain ⟨f, hf, hflim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he c
  obtain ⟨v, hv, hvlim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he w
  refine tendsto_nhds_unique ((hcont.tendsto (c, w)).comp (hflim.prodMk_nhds hvlim))
    (tendsto_const_nhds.congr fun n => ?_)
  show 0 = ⟪pairEmbedding (frameVolume e) (F _), pairEmbedding (frameVolume e) _⟫
  rw [inner_pairEmbedding]
  have hint := integral_configurationPairing_seibergWittenAt_gaugeDirectionField (η := η) he hdir
    (fun x => by simpa [Fin.sum_univ_three] using sum_direction_sq he u (hu.2 x))
    (fun i x => sum_direction_mul_mfderiv he u hu.2
      (hdir.mdifferentiableAt (by simp)) (e i x))
    (fun k => ((ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ).comp_memLp' hη).integrable
      one_le_two) ((hf n).of_le (by simp)) (hv n)
  rw [hcl (v n) (hv n), mul_zero] at hint
  rw [← hint]
  refine integral_congr_ae ?_
  filter_upwards [(hF0 (FrameHodge.smoothJet he (hf n))).1,
    Lp.coeFn_add (B (FrameHodge.smoothJet he (hf n)) (FrameHodge.smoothJet he (hv n)))
      ((2 : ℝ) • exactPair he (FrameHodge.smoothJet he (hv n))),
    hB (FrameHodge.smoothJet he (hf n)) (FrameHodge.smoothJet he (hv n)),
    Lp.coeFn_smul (2 : ℝ) (exactPair he (FrameHodge.smoothJet he (hv n))),
    coeFn_exactPair he (FrameHodge.smoothJet he (hv n)), FrameHodge.coeFn_smoothJet he (hf n),
    FrameHodge.coeFn_smoothJet he (hv n)] with y h1 h2 h3 h4 h5 h6 h7
  rw [inner_tripleEquiv_pairToTriple, h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5, h6, h7,
    orbitSpinor_apply]
  simp [gaugeDirectionField]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The linearised operator on a jet with a function only is the orbit direction. -/
theorem linearizationSymbol_function (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (y : M) (c : C₇) (w : ℝ) (dw : Fin 3 → ℝ) :
    linearizationSymbol he u y c.1 c.2 (((0, 0, w), fun i => (0, 0, dw i)) : V₈ × (Fin 3 → V₈)) =
      pairToTriple (w • (c.1 * imQ (direction he u y)), (2 : ℝ) • dw) := by
  simp [linearizationSymbol, linearizationSpinor, linearizationForm, linearizationFunction,
    dirac, spinorDeriv, quadraticPolar_im, spinorInner, clifford, spinorSMul,
    show imQ (0 : Fin 3 → ℝ) = 0 from map_zero imQCLM, funext_iff]

omit [T2Space M] [CompactSpace M] in
/-- The orbit direction moves with the configuration by at most the product of the `L⁴` norms. -/
theorem norm_orbit_sub_le {he : IsLocalFrameOn I E ∞ e univ} {S : ℝ} (hS0 : 0 ≤ S)
    {J K : ↥(frameSobolevJets V₈ he)}
    (hJ4 : eLpNorm (fun y => (J.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖J‖))
    (hK4 : eLpNorm (fun y => (K.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖K‖))
    {c h : Configuration he} {w : ↥(frameSobolevJets ℝ he)}
    (hh : ∀ᵐ y ∂frameVolume e,
      h.1 y = (tripleToPair (J.1 y).1, fun i => tripleToPair ((J.1 y).2 i)))
    (hw : ∀ᵐ y ∂frameVolume e, K.1 y =
      (((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
          (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ)) (w.1 y).1,
        fun i => ((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
          (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ)) ((w.1 y).2 i)))
    {G G' : Lp C₇ 2 (frameVolume e)}
    (hG : G =ᵐ[frameVolume e] fun y =>
      ((w.1 y).1 • ((c.1 y).1.1 * imQ (direction he u y)), (2 : ℝ) • (w.1 y).2))
    (hG' : G' =ᵐ[frameVolume e] fun y =>
      ((w.1 y).1 • (((c + h : Configuration he).1 y).1.1 * imQ (direction he u y)),
        (2 : ℝ) • (w.1 y).2)) :
    ‖pairEmbedding (frameVolume e) G' - pairEmbedding (frameVolume e) G‖ ≤
      orbitConstant * S ^ 2 * ‖J‖ * ‖K‖ := by
  set π : V₈ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))
  set f : M → V₈ := fun y => (J.1 y).1
  set g : M → V₈ := fun y => (K.1 y).1
  have hpt : ∀ᵐ y ∂frameVolume e,
      ‖pairEmbedding (frameVolume e) (G' - G) y‖ ≤ orbitConstant * ‖‖f y‖ * ‖g y‖‖ := by
    filter_upwards [pairToTripleSpace.coeFn_compLp (G' - G), Lp.coeFn_sub G' G, hG, hG',
      Lp.coeFn_add c.1 h.1, hh, hw] with y h1 h2 h3 h4 h5 h6 h7
    rw [show pairEmbedding (frameVolume e) (G' - G) y = pairToTripleSpace ((G' - G : _) y) from h1,
      h2, Pi.sub_apply, h3, h4, show (c + h : Configuration he).1 y = c.1 y + h.1 y from h5, h6]
    have hwy : (w.1 y).1 = π (g y) := by simp [π, g, h7]
    refine (pairToTripleSpace.le_opNorm _).trans ?_
    simp only [Prod.fst_add, add_mul, smul_add, Prod.mk_sub_mk, add_sub_cancel_left, sub_self]
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul, hwy, orbitConstant,
      Real.norm_eq_abs (‖f y‖ * ‖g y‖), abs_of_nonneg (by positivity : 0 ≤ ‖f y‖ * ‖g y‖)]
    have hq : ‖imQ (direction he u y)‖ ≤ ‖imQCLM‖ := by
      have h := imQCLM.le_opNorm_of_le (norm_direction_le_one he u y)
      rw [mul_one] at h
      exact h
    calc ‖pairToTripleSpace‖ * (‖π (g y)‖ * ‖(tripleToPair (f y)).1 * imQ (direction he u y)‖)
        ≤ ‖pairToTripleSpace‖ * ((‖π‖ * ‖g y‖) * (‖tripleToPair‖ * ‖f y‖ * ‖imQCLM‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (π.le_opNorm _) ?_ (norm_nonneg _)
            (by positivity)) (ContinuousLinearMap.opNorm_nonneg _)
          rw [norm_mul]
          exact mul_le_mul ((norm_fst_le _).trans (tripleToPair.le_opNorm _)) hq (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  rw [← map_sub]
  have hfm : AEStronglyMeasurable f (frameVolume e) :=
    continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable J.1)
  have hgm : AEStronglyMeasurable g (frameVolume e) :=
    continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable K.1)
  have h4 : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := holderTriple_four
  have hfg : eLpNorm (fun y => ‖f y‖ * ‖g y‖) 2 (frameVolume e) ≤
      ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f 4 (frameVolume e) * eLpNorm g 4 (frameVolume e) :=
    eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm hfm hgm (fun a b => ‖a‖ * ‖b‖) 1
      (ae_of_all _ fun y => by simp)
  have hC : 0 ≤ orbitConstant := by unfold orbitConstant; positivity
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hpt 2).trans ?_
  refine (mul_le_mul' le_rfl (hfg.trans (mul_le_mul' (mul_le_mul' le_rfl hJ4) hK4))).trans
    (le_of_eq ?_)
  rw [ENNReal.coe_one, one_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
  congr 1
  ring

omit [T2Space M] [CompactSpace M] in
/-- The operator on a function alone is the orbit column. -/
theorem eq_pairEmbedding_of_orbit {he : IsLocalFrameOn I E ∞ e univ} {c : Configuration he}
    {K : ↥(frameSobolevJets V₈ he)} {w : ↥(frameSobolevJets ℝ he)}
    {t : Lp TripleSpace 2 (frameVolume e)} {G : Lp C₇ 2 (frameVolume e)}
    (ht : t =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (K.1 y)))
    (hK : ∀ᵐ y ∂frameVolume e, K.1 y =
      (((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
          (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ)) (w.1 y).1,
        fun i => ((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
          (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ)) ((w.1 y).2 i)))
    (hG : G =ᵐ[frameVolume e] fun y =>
      ((w.1 y).1 • ((c.1 y).1.1 * imQ (direction he u y)), (2 : ℝ) • (w.1 y).2)) :
    t = pairEmbedding (frameVolume e) G := Lp.ext (by
  filter_upwards [ht, hK, hG, pairToTripleSpace.coeFn_compLp G] with y h2 h3 h4 h5
  rw [h2, h3]
  refine Eq.trans ?_ h5.symm
  rw [h4]
  show _ = tripleEquiv (pairToTriple _)
  rw [← linearizationSymbol_function he u y ((c.1 y).1.1, (c.1 y).1.2)]
  simp)

omit [T2Space M] [CompactSpace M] in
/-- The pair and the function of a solution of the gauge fixed equations. -/
theorem ae_pair_of_isGaugedZero {he : IsLocalFrameOn I E ∞ e univ} {c h : Configuration he}
    {J : ↥(frameSobolevJets V₈ he)} {w : ↥(frameSobolevJets ℝ he)}
    (hJ : IsGaugedZero he u η c J)
    (hh : ∀ᵐ y ∂frameVolume e,
      h.1 y = (tripleToPair (J.1 y).1, fun i => tripleToPair ((J.1 y).2 i)))
    (hw : ∀ᵐ y ∂frameVolume e, w.1 y =
      (((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))) (J.1 y).1,
        fun i => ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))) ((J.1 y).2 i))) :
    ∀ᵐ y ∂frameVolume e,
      seibergWittenAt he u η y ((c + h : Configuration he).1 y) +
          ((w.1 y).1 • ((c.1 y).1.1 * imQ (direction he u y)), (2 : ℝ) • (w.1 y).2) = 0 ∧
        (linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (pairJetToTriple (h.1 y))).2.2 = 0 := by
  filter_upwards [hJ, hh, hw, Lp.coeFn_add c.1 h.1] with y h0 h1 h2 h3
  have hsplit : J.1 y = pairJetToTriple (h.1 y) +
      (((0, 0, (w.1 y).1), fun i => (0, 0, (w.1 y).2 i)) : V₈ × (Fin 3 → V₈)) := by
    rw [h1, h2]
    simp [Prod.ext_iff, funext_iff]
  rw [hsplit, linearizationSymbol_add, linearizationSymbol_function] at h0
  have h4 := congrArg tripleToPair h0
  have h5 := congrArg (fun q : V₈ => q.2.2) h0
  have htp : ∀ p : C₇, tripleToPair (pairToTriple p) = p := fun p => by simp
  simp only [map_add, map_zero, htp] at h4
  refine ⟨?_, by simpa using h5⟩
  rw [show (c + h : Configuration he).1 y = c.1 y + h.1 y from h3, seibergWittenAt_add_quadratic]
  have hv : tripleToPair (pairJetToTriple (h.1 y) +
      (((0, 0, (w.1 y).1), fun i => (0, 0, (w.1 y).2 i)) : V₈ × (Fin 3 → V₈))).1 = (h.1 y).1 := by
    simp
  rw [hv] at h4
  rw [← h4]
  abel

/-- A vector whose image is orthogonal to a nearby vector vanishes, if it is small. -/
theorem eq_zero_of_orthogonal {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : V →L[ℝ] W} (P : X →L[ℝ] W) {k : V} {Y G G' : X} {c b : ℝ} (hY : Y = -G)
    (h : ⟪P Y, P G'⟫ = 0) (ht : S k = P G) (hc : 0 ≤ c) (hk : ‖k‖ ≤ c * ‖S k‖)
    (hB : ‖P G' - P G‖ ≤ b * ‖k‖) (hsmall : c * b < 1) : k = 0 ∧ P G = 0 := by
  rw [hY, map_neg, inner_neg_left, neg_eq_zero, ← ht] at h
  rw [← ht] at hB
  set t := S k
  set A' := P G'
  have h1 := abs_le.1 (abs_real_inner_le_norm t (A' - t))
  rw [inner_sub_right, h, real_inner_self_eq_norm_sq] at h1
  have h2 : ‖t‖ ≤ ‖A' - t‖ := by
    rcases (norm_nonneg t).eq_or_lt with h3 | h3
    · rw [← h3]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left (by nlinarith) h3
  suffices hk0 : k = 0 by
    refine ⟨hk0, ?_⟩
    rw [← ht]
    show S k = 0
    rw [hk0, map_zero]
  by_contra hne
  have h3 := hk.trans (mul_le_mul_of_nonneg_left (h2.trans hB) hc)
  nlinarith [norm_pos_iff.2 hne]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [ChartedSpace H M]
  [TopologicalSpace M] in
/-- Pairs are embedded in the triples. -/
theorem eq_zero_of_pairEmbedding_eq_zero {μ : Measure M} {G : Lp C₇ 2 μ}
    (hG : pairEmbedding μ G = 0) : G = 0 := by
  refine Lp.ext ?_
  filter_upwards [pairToTripleSpace.coeFn_compLp G, Lp.coeFn_zero TripleSpace 2 μ,
    Lp.coeFn_zero C₇ 2 μ] with y h2 h3 h4
  rw [h4]
  have h5 : pairToTripleSpace (G y) = 0 := by
    rw [← h2, show pairToTripleSpace.compLp G = pairEmbedding μ G from rfl, hG, h3]
    rfl
  have h6 := congrArg (fun v => tripleToPair (tripleEquiv.symm v)) h5
  simpa [pairToTripleSpace, Prod.zero_eq_mk] using h6

omit [T2Space M] [CompactSpace M] in
/-- A triple whose function vanishes is the jet of its pair. -/
theorem ae_eq_pairJet_of_function_eq_zero {he : IsLocalFrameOn I E ∞ e univ}
    {J K : ↥(frameSobolevJets V₈ he)} {h : Configuration he} {w : ↥(frameSobolevJets ℝ he)}
    (hh : ∀ᵐ y ∂frameVolume e,
      h.1 y = (tripleToPair (J.1 y).1, fun i => tripleToPair ((J.1 y).2 i)))
    (hw : ∀ᵐ y ∂frameVolume e, w.1 y =
      (((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))) (J.1 y).1,
        fun i => ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))) ((J.1 y).2 i)))
    (hK : ∀ᵐ y ∂frameVolume e, K.1 y =
      (((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
          (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ)) (w.1 y).1,
        fun i => ((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
          (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ)) ((w.1 y).2 i)))
    (hK0 : K = 0) : ∀ᵐ y ∂frameVolume e, J.1 y = pairJetToTriple (h.1 y) := by
  subst hK0
  filter_upwards [hh, hw, hK, Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)]
    with y h1 h2 h3 h4
  rw [show ((0 : ↥(frameSobolevJets V₈ he)).1 y) = 0 from h4, h2] at h3
  rw [h1]
  simp [Prod.ext_iff, funext_iff] at h3 ⊢
  exact ⟨h3.1.symm, fun i => (h3.2 i).symm⟩

omit [T2Space M] [CompactSpace M] in
/-- The value of the equations is minus the orbit column. -/
theorem eq_neg_of_ae_pair {he : IsLocalFrameOn I E ∞ e univ} {c c' : Configuration he}
    {w : ↥(frameSobolevJets ℝ he)} {P : M → Prop} {Y G : Lp C₇ 2 (frameVolume e)}
    (h : ∀ᵐ y ∂frameVolume e, seibergWittenAt he u η y (c'.1 y) +
      ((w.1 y).1 • ((c.1 y).1.1 * imQ (direction he u y)), (2 : ℝ) • (w.1 y).2) = 0 ∧ P y)
    (hY : Y =ᵐ[frameVolume e] fun y => seibergWittenAt he u η y (c'.1 y))
    (hG : G =ᵐ[frameVolume e] fun y =>
      ((w.1 y).1 • ((c.1 y).1.1 * imQ (direction he u y)), (2 : ℝ) • (w.1 y).2)) : Y = -G := by
  refine Lp.ext ?_
  filter_upwards [hY, h, Lp.coeFn_neg G, hG] with y h1 h2 h3 h4
  rw [h1, h3, Pi.neg_apply, h4]
  exact eq_neg_of_add_eq_zero_left h2.1

/-- The function of a small solution and the value of the equations at its pair vanish. -/
theorem eq_zero_of_isGaugedZero (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e)) (hcl : IsWeaklyClosed e η) {c h : Configuration he}
    {J K : ↥(frameSobolevJets V₈ he)} {w : ↥(frameSobolevJets ℝ he)}
    {Y : Lp C₇ 2 (frameVolume e)} {t : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {c₀ S : ℝ} (hc₀ : 0 ≤ c₀) (hinv : ‖K‖ ≤ c₀ * ‖t K‖) (hS0 : 0 ≤ S)
    (hJ4 : eLpNorm (fun y => (J.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖J‖))
    (hK4 : eLpNorm (fun y => (K.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖K‖))
    (hh : ∀ᵐ y ∂frameVolume e,
      h.1 y = (tripleToPair (J.1 y).1, fun i => tripleToPair ((J.1 y).2 i)))
    (hK : ∀ᵐ y ∂frameVolume e, K.1 y =
      (((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
          (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ)) (w.1 y).1,
        fun i => ((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
          (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ)) ((w.1 y).2 i)))
    (ht : t K =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (K.1 y)))
    (hY : Y =ᵐ[frameVolume e] fun y => seibergWittenAt he u η y ((c + h : Configuration he).1 y))
    (hdec : ∀ᵐ y ∂frameVolume e,
      seibergWittenAt he u η y ((c + h : Configuration he).1 y) +
          ((w.1 y).1 • ((c.1 y).1.1 * imQ (direction he u y)), (2 : ℝ) • (w.1 y).2) = 0 ∧
        (linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (pairJetToTriple (h.1 y))).2.2 = 0)
    (hsmall : c₀ * (orbitConstant * S ^ 2 * ‖J‖) < 1) : K = 0 ∧ Y = 0 := by
  obtain ⟨G, hG, horth⟩ := exists_orbitColumn hE he hu hη hcl
  have hYG : Y = -G c w := eq_neg_of_ae_pair hdec hY (hG c w)
  obtain ⟨hK0, hA0⟩ := eq_zero_of_orthogonal (pairEmbedding (frameVolume e)) hYG
    (horth (c + h) w Y hY) (eq_pairEmbedding_of_orbit ht hK (hG c w)) hc₀ hinv
    (norm_orbit_sub_le hS0 hJ4 hK4 hh hK (hG c w) (hG (c + h) w)) hsmall
  exact ⟨hK0, hYG.trans (neg_eq_zero.2 (eq_zero_of_pairEmbedding_eq_zero hA0))⟩

/-- **A small solution of the gauge fixed equations is a monopole in the slice**: its function
vanishes. -/
theorem exists_pair_of_isGaugedZero (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e)) (hcl : IsWeaklyClosed e η) {c : Configuration he}
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hT : ∀ J, T J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (J.1 y)))
    {c₀ S : ℝ} (hc₀ : 0 ≤ c₀) (hinv : ∀ J, ‖J‖ ≤ c₀ * ‖T J‖) (hS0 : 0 ≤ S)
    (hS : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun y => (J.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖J‖))
    {J : ↥(frameSobolevJets V₈ he)} (hJ : IsGaugedZero he u η c J)
    (hsmall : c₀ * (orbitConstant * S ^ 2) * ‖J‖ < 1) :
    ∃ h : Configuration he, (∀ᵐ y ∂frameVolume e, J.1 y = pairJetToTriple (h.1 y)) ∧
      IsMonopole he u η (c + h) ∧ IsInSlice he u c h := by
  obtain ⟨Q, D, -, -, hF⟩ := exists_monopoleMap hE he hu.1 hu.2
  obtain ⟨F, hF0, -, -⟩ := hF η hη
  obtain ⟨P, hP⟩ := exists_jetComp he tripleToPair
  obtain ⟨W, hW⟩ := exists_jetComp he ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)))
  obtain ⟨ι', hι⟩ := exists_jetComp he ((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
    (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ))
  have hdec := ae_pair_of_isGaugedZero hJ (hP J) (hW J)
  obtain ⟨hK0, hY0⟩ := eq_zero_of_isGaugedZero hE he hu hη hcl hc₀ (hinv (ι' (W J))) hS0 (hS J)
    (hS _) (hP J) (hι (W J)) (hT _) (hF0 (c + P J)).1 hdec (by linarith)
  exact ⟨P J, ae_eq_pairJet_of_function_eq_zero (hP J) (hW J) (hι (W J)) hK0,
    (hF0 (c + P J)).2.2 hY0, hdec.mono fun y hy => hy.2⟩

omit [T2Space M] [CompactSpace M] in
/-- A triple which is the jet of a pair has its norm. -/
theorem norm_eq_of_ae_pairJet {he : IsLocalFrameOn I E ∞ e univ}
    {J : ↥(frameSobolevJets V₈ he)} {h : Configuration he}
    (hJ : ∀ᵐ y ∂frameVolume e, J.1 y = pairJetToTriple (h.1 y)) : ‖J‖ = ‖h‖ := by
  rw [Submodule.coe_norm, Submodule.coe_norm, Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
  filter_upwards [hJ] with y hy
  have hp : ∀ p : C₇, ‖pairToTriple p‖ = ‖p‖ := fun p => by
    simp [Prod.norm_def]
  rw [hy, show pairJetToTriple (h.1 y) =
    (pairToTriple (h.1 y).1, fun i => pairToTriple ((h.1 y).2 i)) by simp, Prod.norm_mk, hp,
    show ‖h.1 y‖ = max ‖(h.1 y).1‖ ‖(h.1 y).2‖ from Prod.norm_def _, Pi.norm_def, Pi.norm_def]
  congr 3
  funext i
  exact Subtype.ext (hp _)

omit [T2Space M] [CompactSpace M] in
/-- A monopole in the slice solves the gauge fixed equations. -/
theorem isGaugedZero_of_isMonopole {he : IsLocalFrameOn I E ∞ e univ} {c h : Configuration he}
    {J : ↥(frameSobolevJets V₈ he)} (hJ : ∀ᵐ y ∂frameVolume e, J.1 y = pairJetToTriple (h.1 y))
    (hm : IsMonopole he u η (c + h)) (hs : IsInSlice he u c h) : IsGaugedZero he u η c J := by
  filter_upwards [hJ, hm, hs, Lp.coeFn_add c.1 h.1] with y h1 h2 h3 h4
  rw [show (c + h : Configuration he).1 y = c.1 y + h.1 y from h4,
    seibergWittenAt_add_quadratic] at h2
  have hfst : tripleToPair (J.1 y).1 = (h.1 y).1 := by rw [h1]; simp
  rw [hfst, h1]
  set L := linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (pairJetToTriple (h.1 y))
  have hL : L = pairToTriple (tripleToPair L) := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simpa using h3
  rw [hL, ← map_add, add_right_comm, h2, map_zero]

/-- **The monopole near an approximate monopole**: with `‖T⁻¹‖ ≤ c₀`, the embedding in `L⁴`
bounded by `S`, a radius `r` below the thresholds and a residual below it, exactly one increment of
norm at most `r` in the slice gives a monopole. -/
theorem existsUnique_isMonopole_near (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e)) (hcl : IsWeaklyClosed e η) {c : Configuration he}
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hT : ∀ J, T J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c.1 y).1.1 (c.1 y).1.2 (J.1 y)))
    (hsurj : Function.Surjective T) {c₀ S r : ℝ} (hc₀ : 0 ≤ c₀) (hr : 0 ≤ r)
    (hinv : ∀ J, ‖J‖ ≤ c₀ * ‖T J‖) (hS0 : 0 ≤ S)
    (hS : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun y => (J.1 y).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖J‖))
    (hsmall : 4 * (c₀ * (quadraticConstant * S ^ 2) * r) ≤ 1)
    (horb : c₀ * (orbitConstant * S ^ 2) * r < 1)
    (hres : 2 * (c₀ * (‖pairToTripleSpace‖ *
      (eLpNorm (fun y => seibergWittenAt he u η y (c.1 y)) 2 (frameVolume e)).toReal)) ≤ r) :
    ∃! h : Configuration he, ‖h‖ ≤ r ∧ IsMonopole he u η (c + h) ∧ IsInSlice he u c h := by
  obtain ⟨J, ⟨hJr, hJ0⟩, huniq⟩ := existsUnique_isGaugedZero hE he hu hη hT hsurj hc₀ hr hinv hS0
    hS hsmall hres
  have hle : c₀ * (orbitConstant * S ^ 2) * ‖J‖ ≤ c₀ * (orbitConstant * S ^ 2) * r :=
    mul_le_mul_of_nonneg_left hJr (mul_nonneg hc₀ (mul_nonneg
      (by unfold orbitConstant; positivity) (sq_nonneg S)))
  obtain ⟨h, hJh, hm, hs⟩ := exists_pair_of_isGaugedZero hE he hu hη hcl hT hc₀ hinv hS0 hS hJ0
    (hle.trans_lt horb)
  refine ⟨h, ⟨(norm_eq_of_ae_pairJet hJh).symm.trans_le hJr, hm, hs⟩, fun k ⟨hkr, hkm, hks⟩ => ?_⟩
  obtain ⟨ι, hι⟩ := exists_jetComp he pairToTriple
  have hK : ∀ᵐ y ∂frameVolume e, (ι k).1 y = pairJetToTriple (k.1 y) := by
    filter_upwards [hι k] with y hy
    rw [hy]
    simp
  have heq : ι k = J := huniq _ ⟨(norm_eq_of_ae_pairJet hK).trans_le hkr,
    isGaugedZero_of_isMonopole hK hkm hks⟩
  refine Subtype.ext (Lp.ext ?_)
  rw [heq] at hK
  filter_upwards [hK, hJh] with y h1 h2
  have h3 := h1.symm.trans h2
  simp [Prod.ext_iff, funext_iff] at h3 ⊢
  exact h3

end SeibergWitten.Cylinder
