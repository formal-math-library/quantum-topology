/-
Isolation of monopoles on a manifold with an end.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.SliceTail
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeNear
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge

/-!
# Isolation of monopoles

A monopole near a monopole `c` in square mean is conjugate to it if the operator at `c` is bounded
below, with a threshold which only depends on that bound, on the constant of the Sobolev
inequality in degree four and on bounds of the spinors: not on the frame or the configurations.

Screening the one-form of the difference makes it small in `L²_1`, as the remaining spinor is
bounded.  Screening the difference itself then leaves a remainder of degree two, so repeated
screening makes the difference as small as one likes, and below the threshold of the gauge fixing
at `c` the difference solves an equation of degree two and vanishes.

## Main results

* `SeibergWitten.Cylinder.exists_forall_isConjugate_of_near`: isolation.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

section Bounds

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The norm in `L²` from a bound by two functions. -/
private theorem norm_le_of_ae_le_add_two {z : Lp TripleSpace 2 μ} {f g : X → ℝ} {a b : ℝ}
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, ‖z x‖ ≤ f x + g x) (hf : eLpNorm f 2 μ ≤ ENNReal.ofReal a)
    (hg : eLpNorm g 2 μ ≤ ENNReal.ofReal b) : ‖z‖ ≤ a + b := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ha hb) ?_
  refine (eLpNorm_mono_ae_real h).trans ((eLpNorm_add_le hfm hgm one_le_two).trans ?_)
  rw [ENNReal.ofReal_add ha hb]
  exact add_le_add hf hg

/-- Multiples. -/
private theorem eLpNorm_const_mul_le {p : ℝ≥0∞} {f : X → ℝ} {r a : ℝ} (hr : 0 ≤ r)
    (h : eLpNorm f p μ ≤ ENNReal.ofReal a) :
    eLpNorm (fun x => r * f x) p μ ≤ ENNReal.ofReal (r * a) := by
  rw [ENNReal.ofReal_mul hr]
  refine (eLpNorm_const_smul_le (c := r) (f := f)).trans ?_
  rw [Real.enorm_eq_ofReal hr]
  exact mul_le_mul' le_rfl h

/-- Products of two functions in `L⁴`. -/
private theorem eLpNorm_two_mul_le {f g : X → ℝ} {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : eLpNorm f 4 μ ≤ ENNReal.ofReal a) (hg : eLpNorm g 4 μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun x => r * (f x * g x)) 2 μ ≤ ENNReal.ofReal (r * (a * b)) := by
  have h4 : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := holderTriple_four
  refine eLpNorm_const_mul_le hr ((eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 4) (q := 4)
    hfm hgm (fun a b => a * b) 1 (ae_of_all _ fun y => by simp)).trans ?_)
  rw [ENNReal.coe_one, one_mul, ENNReal.ofReal_mul ha]
  exact mul_le_mul' hf hg

/-- Sums. -/
private theorem eLpNorm_add_le_ofReal {p : ℝ≥0∞} {f g : X → ℝ} {a b : ℝ} (hp : 1 ≤ p)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : eLpNorm f p μ ≤ ENNReal.ofReal a) (hg : eLpNorm g p μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun x => f x + g x) p μ ≤ ENNReal.ofReal (a + b) :=
  (eLpNorm_add_le hfm hgm hp).trans (by rw [ENNReal.ofReal_add ha hb]; exact add_le_add hf hg)

end Bounds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c f : M → C₇} {s : ℝ}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The function of the operator at a spinor is bounded by the two spinors. -/
private theorem norm_functionTriple_linearizationField_spinor_le {x : M}
    (hn : direction he u x ⬝ᵥ direction he u x = 1) (z : ℍ[ℝ]) :
    ‖tripleEquiv (functionTriple (functionPart (tripleEquiv.symm
      (linearizationField he u c x ((z, 0, 0) : V₈)))))‖ ≤
      ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * (‖(c x).1‖ * ‖z‖) := by
  refine ((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [linearizationField_apply_zero, ContinuousLinearEquiv.symm_apply_apply, functionPart_apply]
  simp only [functionTriple_apply, Prod.norm_mk, norm_zero]
  have h : (linearizationSymbol he u x (c x).1 (c x).2 (((z, 0, 0) : V₈), 0)).2.2 =
      -(z * star (spinorSMul (direction he u x) Complex.I (c x).1)).re := by
    simp [linearizationSymbol, linearizationFunction, spinorInner]
  rw [h, Real.norm_eq_abs, abs_neg, max_eq_right (le_max_of_le_right (abs_nonneg _)),
    max_eq_right (abs_nonneg _)]
  have h2 : ‖spinorSMul (direction he u x) Complex.I (c x).1‖ ≤ ‖(c x).1‖ := by
    simp [spinorSMul, norm_imQ hn]
  calc |(z * star (spinorSMul (direction he u x) Complex.I (c x).1)).re|
      ≤ ‖z * star (spinorSMul (direction he u x) Complex.I (c x).1)‖ := by
        refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        nlinarith
    _ ≤ ‖(c x).1‖ * ‖z‖ := by
        rw [norm_mul, _root_.norm_star, mul_comm]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- Functions as triples have the norm of the functions. -/
private theorem norm_jetCompL_functionTriple (k : ↥(frameSobolevJets ℝ he)) :
    ‖jetCompL he functionTriple k‖ = ‖k‖ := by
  show ‖(jetCompL he functionTriple k).1‖ = ‖k.1‖
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
  filter_upwards [coeFn_jetCompL he functionTriple k] with x hx
  rw [hx]
  simp [Prod.norm_def, Pi.norm_def, Prod.nnnorm_def]

/-- The values of a jet of functions in `L⁴`. -/
private theorem eLpNorm_four_function_le {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    (k : ↥(frameSobolevJets ℝ he)) :
    eLpNorm (fun x => |(k.1 x).1|) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖k‖) := by
  have hk : ∀ᵐ x ∂frameVolume e,
      ‖|(k.1 x).1|‖ = ‖((jetCompL he functionTriple k).1 x).1‖ := by
    filter_upwards [coeFn_jetCompL he functionTriple k] with x hx
    simp [hx]
  rw [eLpNorm_congr_norm_ae hk, ENNReal.ofReal_mul S.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ← norm_jetCompL_functionTriple k]
  exact hsob _

/-- The values of a jet of pairs in `L⁴`. -/
private theorem eLpNorm_four_pair_le {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {D : ↥(frameSobolevJets V₈ he)} {p : M → C₇}
    (hD : ∀ᵐ x ∂frameVolume e, (D.1 x).1 = pairToTriple (p x)) :
    eLpNorm (fun x => ‖p x‖) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖D‖) := by
  have h : ∀ᵐ x ∂frameVolume e, ‖‖p x‖‖ = ‖(D.1 x).1‖ := by
    filter_upwards [hD] with x hx
    rw [hx, norm_norm, norm_pairToTriple]
  rw [eLpNorm_congr_norm_ae h, ENNReal.ofReal_mul S.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact hsob D

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The right hand side of the screened equation of two monopoles. -/
private theorem norm_equation_le {x : M} (hn : direction he u x ⬝ᵥ direction he u x = 1) {B K : ℝ}
    (hB : ‖(c x).1‖ ≤ B)
    (hK : ∀ n : Fin 3 → ℝ, ‖n‖ ≤ 1 → ‖pairPotentialAt n‖ ≤ K ∧
      ∀ p : C₇, ‖pairPotentialAt n p (pairToTriple p)‖ ≤ K * ‖p.1‖ * ‖p‖)
    (p : C₇) (z : ℍ[ℝ]) :
    ‖-((1 / 2 : ℝ) • pairPotentialAt (direction he u x) p (pairToTriple p)) +
      tripleEquiv (functionTriple (functionPart (tripleEquiv.symm
        (linearizationField he u c x ((z, 0, 0) : V₈)))))‖ ≤
      max K ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * (‖p.1‖ * ‖p‖) +
        max K ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * (B * ‖z‖) := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
      (((hK _ (norm_direction_le_one he u x)).2 p).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact (norm_functionTriple_linearizationField_spinor_le hn z).trans (mul_le_mul
      (le_max_right _ _) (mul_le_mul_of_nonneg_right hB (norm_nonneg z))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_of_le_right (norm_nonneg _)))

variable [T2Space M] [SigmaCompactSpace M]
  (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
  (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
  (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)

include hend hs hu hlim hcs in
/-- The screened difference of two monopoles: its equation. -/
private theorem exists_step_equation {C B : ℝ} (hC : 0 ≤ C)
    (heqc : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
    (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖)
    (hsob₆ : ∃ S₆ : ℝ≥0, ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S₆ * ENNReal.ofReal ‖J‖)
    (hB : ∀ x, ‖(c x).1‖ ≤ B) (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (heqf : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    {D : ↥(frameSobolevJets V₈ he)}
    (hD : ∀ᵐ x ∂frameVolume e, D.1 x = (pairToTriple (f x - c x),
      fun i => frameDeriv e i (fun y => pairToTriple (f y - c y)) x))
    (hf4 : MemLp (fun x => (f x).1 - (c x).1) 4 (frameVolume e)) :
    ∃ (w : M → ℝ) (k : ↥(frameSobolevJets ℝ he)) (D' : ↥(frameSobolevJets V₈ he)),
      ContMDiff I 𝓘(ℝ) ∞ w ∧
      (∀ᵐ x ∂frameVolume e, k.1 x = (w x, fun i => frameDeriv e i w x)) ∧
      ‖gaugeImage he u c hc k‖ ≤ ‖tripleIncl he D‖ ∧
      (∀ x, seibergWittenAt he u η x
        (phaseGauge he u w f x, fun i => frameDeriv e i (phaseGauge he u w f) x) = 0) ∧
      (∀ᵐ x ∂frameVolume e, D'.1 x = (pairToTriple (phaseGauge he u w f x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (phaseGauge he u w f y - c y)) x)) ∧
      ∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc D' x =
        -((1 / 2 : ℝ) • pairPotentialAt (direction he u x) (phaseGauge he u w f x - c x)
            (pairToTriple (phaseGauge he u w f x - c x))) +
          tripleEquiv (functionTriple (functionPart (tripleEquiv.symm (linearizationField he u c x
            ((phaseGauge he u w f x).1 - (c x).1 - (gaugeDirectionField he u c w x).1 -
              (f x - c x).1, 0, 0))))) := by
  obtain ⟨S₆, hS₆⟩ := hsob₆
  obtain ⟨N, -, hN⟩ := hend.exists_bound_frameDeriv_direction hu
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu.2 x)
  have hp : ContMDiff I 𝓘(ℝ, C₇) ∞ fun y => f y - c y := hf.sub hcs
  have hDv : ∀ᵐ x ∂frameVolume e, (D.1 x).1 = pairToTriple (f x - c x) :=
    hD.mono fun x hx => congrArg Prod.fst hx
  have hLp := Lp.memLp D.1
  have hf2 : MemLp (fun x => f x - c x) 2 (frameVolume e) :=
    ((tripleToPair ∘L ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' hLp).ae_eq
      (hDv.mono fun x hx => by simp [hx]; rfl)
  have hdf2 : ∀ i, MemLp (fun x => frameDeriv e i f x - frameDeriv e i c x) 2 (frameVolume e) :=
    fun i => ((tripleToPair ∘L ContinuousLinearMap.proj i ∘L
      ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈)).comp_memLp' hLp).ae_eq
      (hD.mono fun x hx => by
        have h1 := frameDeriv_fun_add e i (hp.mdifferentiableAt (by simp) (x := x))
          (hcs.mdifferentiableAt (by simp) (x := x))
        simp only [sub_add_cancel] at h1
        simp only [Function.comp_apply, hx, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.proj_apply]
        rw [frameDeriv_clm_apply e i pairToTriple (hp.mdifferentiableAt (by simp)),
          eq_sub_of_add_eq h1.symm]
        simp [pairToTriple, tripleToPair]
        rfl)
  obtain ⟨w, k, G, hw, hk, hG, -, -, hPk, hfn⟩ := exists_pairPhase hu hc hend hs hlim hcs
    (memLp_gaugeDefect_of_monopole heqc) (gaugeDefect_eq_zero heqc ▸ contMDiff_const) hC hCb hp D
    hD
  obtain ⟨D', hD'⟩ := exists_jet_phaseGauge hu hS₆ hB hN hcs hf hf2 hdf2 hf4 hw hk hG
  have hDeq := linearization_pairGaugeFixed_eq (η := η) hu hc hcs hf hw hp (fun _ => rfl) hG hD hfn
    hD'
  have heq' : ∀ x, seibergWittenAt he u η x
      (phaseGauge he u w f x, fun i => frameDeriv e i (phaseGauge he u w f) x) = 0 := fun x =>
    norm_eq_zero.1 (by rw [norm_seibergWittenAt_phaseGauge hu hn hf hw x, heqf x, norm_zero])
  refine ⟨w, k, D', hw, hk, hPk, heq', hD', hDeq.mono fun x hx => ?_⟩
  rwa [heq' x, heqc x, sub_zero, map_zero, map_zero, add_zero] at hx

include hend hs hu hlim hcs in
/-- **One step**: screening the difference of two monopoles leaves a difference of degree two. -/
private theorem exists_step {C B : ℝ} {S : ℝ≥0} (hC : 0 ≤ C) (hB0 : 0 ≤ B)
    (heqc : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
    (hinv : ∀ J, ‖J‖ ≤ C * ‖boundedLinearization he u c hc J‖)
    (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖)
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    (hsob₆ : ∃ S₆ : ℝ≥0, ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S₆ * ENNReal.ofReal ‖J‖)
    (hB : ∀ x, ‖(c x).1‖ ≤ B) {K : ℝ} (hK : 0 ≤ K)
    (hKb : ∀ {x : M}, direction he u x ⬝ᵥ direction he u x = 1 → ∀ {B : ℝ}, ‖(c x).1‖ ≤ B →
      ∀ (p : C₇) (z : ℍ[ℝ]),
        ‖-((1 / 2 : ℝ) • pairPotentialAt (direction he u x) p (pairToTriple p)) +
          tripleEquiv (functionTriple (functionPart (tripleEquiv.symm
            (linearizationField he u c x ((z, 0, 0) : V₈)))))‖ ≤
          K * (‖p.1‖ * ‖p‖) + K * (B * ‖z‖))
    {a : ℝ} (ha : a = ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖)
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (heqf : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    {D : ↥(frameSobolevJets V₈ he)}
    (hD : ∀ᵐ x ∂frameVolume e, D.1 x = (pairToTriple (f x - c x),
      fun i => frameDeriv e i (fun y => pairToTriple (f y - c y)) x))
    (hsm : C * K * S * S * (1 + B * (C * a)) * ‖D‖ ≤ 1 / 2) :
    ∃ (f' : M → C₇) (D' : ↥(frameSobolevJets V₈ he)),
      ContMDiff I 𝓘(ℝ, C₇) ∞ f' ∧ IsConjugate he (u, f) (u, f') ∧
      (∀ x, seibergWittenAt he u η x (f' x, fun i => frameDeriv e i f' x) = 0) ∧
      (∀ᵐ x ∂frameVolume e, D'.1 x = (pairToTriple (f' x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (f' y - c y)) x)) ∧
      ‖D'‖ ≤ 2 * (C * K * B * (1 + 2 * B) * S * S * (C * a) * (1 + C * a)) * ‖D‖ * ‖D‖ := by
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu.2 x)
  have hp : ContMDiff I 𝓘(ℝ, C₇) ∞ fun y => f y - c y := hf.sub hcs
  have hDv : ∀ᵐ x ∂frameVolume e, (D.1 x).1 = pairToTriple (f x - c x) :=
    hD.mono fun x hx => congrArg Prod.fst hx
  have hs4 : eLpNorm (fun x => ‖f x - c x‖) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖D‖) :=
    eLpNorm_four_pair_le hsob hDv
  have hf4 : MemLp (fun x => (f x).1 - (c x).1) 4 (frameVolume e) :=
    ⟨((continuous_fst.comp hf.continuous).sub
      (continuous_fst.comp hcs.continuous)).aestronglyMeasurable,
      (eLpNorm_mono_real fun x => norm_fst_le (f x - c x)).trans_lt
        (hs4.trans_lt ENNReal.ofReal_lt_top)⟩
  obtain ⟨w, k, D', hw, hk, hPk, heq', hD', hDeq⟩ :=
    exists_step_equation hend hs hu hc hlim hcs hC heqc hCb hsob₆ hB hf heqf hD hf4
  set f' := phaseGauge he u w f
  refine ⟨f', D', contMDiff_phaseGauge hu hf hw, isConjugate_phaseGauge hu hn hw, heq', hD', ?_⟩
  have hd : ∀ᵐ x ∂frameVolume e, (D'.1 x).1 = pairToTriple (f' x - c x) :=
    hD'.mono fun x hx => congrArg Prod.fst hx
  have ha0 : 0 ≤ a := ha ▸ norm_nonneg _
  have hkn : ‖k‖ ≤ C * a * ‖D‖ := by
    rw [mul_assoc, ha]
    refine (hCb k).trans (mul_le_mul_of_nonneg_left (hPk.trans ?_) hC)
    exact norm_tripleIncl_le D
  have hk4 : eLpNorm (fun x => |w x|) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖k‖) := by
    refine (eLpNorm_congr_ae (hk.mono fun x hx => ?_)).trans_le (eLpNorm_four_function_le hsob k)
    simp [hx]
  have hwm : AEStronglyMeasurable (fun x => |w x|) (frameVolume e) :=
    hw.continuous.abs.aestronglyMeasurable
  have hsm4 : AEStronglyMeasurable (fun x => ‖f x - c x‖) (frameVolume e) :=
    hp.continuous.norm.aestronglyMeasurable
  have hdm : AEStronglyMeasurable (fun x => ‖f' x - c x‖) (frameVolume e) :=
    ((contMDiff_phaseGauge hu hf hw).continuous.sub hcs.continuous).norm.aestronglyMeasurable
  have hTD : ∀ᵐ x ∂frameVolume e, ‖boundedLinearization he u c hc D' x‖ ≤
      K * ((‖f x - c x‖ + B * |w x|) * ‖f' x - c x‖) +
        K * B * (1 + 2 * B) * (|w x| * (‖f x - c x‖ + |w x|)) := by
    filter_upwards [hDeq] with x hx
    rw [hx]
    refine (hKb (hn x) (hB x) _ _).trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hK) ?_)
    · exact (norm_phaseGauge_fst_sub_le hn x).trans (add_le_add (norm_fst_le (f x - c x))
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)))
    · rw [mul_assoc K, mul_assoc K, mul_assoc B]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hB0) hK
      set g := phaseQuat (direction he u x) (w x)
      rw [show (f' x).1 - (c x).1 - (gaugeDirectionField he u c w x).1 - (f x - c x).1 =
          (f x - c x).1 * (g - 1) + (c x).1 * (g - 1 - w x • imQ (direction he u x)) by
        simp only [f', phaseGauge, gaugeDirectionField, Prod.fst_sub, sub_mul, mul_sub, mul_one,
          mul_smul_comm, g]
        abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h1 : ‖g - 1 - w x • imQ (direction he u x)‖ ≤ 2 * |w x| * |w x| := by
        simpa [g] using norm_phaseQuat_remainder_le (hn x) (w x) 0
      have h2 := mul_le_mul (norm_fst_le (f x - c x)) (norm_phaseQuat_sub_one_le (hn x) (w x))
        (norm_nonneg _) (norm_nonneg _)
      have h3 := mul_le_mul (hB x) h1 (norm_nonneg _) hB0
      have h4 : 0 ≤ |w x| * ‖f x - c x‖ := by positivity
      have h5 : 0 ≤ |w x| * |w x| := by positivity
      nlinarith [mul_nonneg hB0 h4]
  have hsum4 : eLpNorm (fun x => ‖f x - c x‖ + B * |w x|) 4 (frameVolume e) ≤
      ENNReal.ofReal (S * ‖D‖ + B * (S * ‖k‖)) :=
    eLpNorm_add_le_ofReal (by norm_num) hsm4 (hwm.const_mul B) (by positivity) (by positivity) hs4
      (eLpNorm_const_mul_le hB0 hk4)
  have hsum4' : eLpNorm (fun x => ‖f x - c x‖ + |w x|) 4 (frameVolume e) ≤
      ENNReal.ofReal (S * ‖D‖ + S * ‖k‖) :=
    eLpNorm_add_le_ofReal (by norm_num) hsm4 hwm (by positivity) (by positivity) hs4 hk4
  have hT := norm_le_of_ae_le_add_two
    (((hsm4.add (hwm.const_mul B)).mul hdm).const_mul K)
    ((hwm.mul (hsm4.add hwm)).const_mul (K * B * (1 + 2 * B)))
    (by positivity) (by positivity) hTD
    (eLpNorm_two_mul_le hK (by positivity) (hsm4.add (hwm.const_mul B)) hdm hsum4
      (eLpNorm_four_pair_le hsob hd))
    (eLpNorm_two_mul_le (by positivity) (by positivity) hwm (hsm4.add hwm) hk4 hsum4')
  have h1 := (hinv D').trans (mul_le_mul_of_nonneg_left hT hC)
  have h2 : C * (K * ((S * ‖D‖ + B * (S * ‖k‖)) * (S * ‖D'‖))) ≤ 1 / 2 * ‖D'‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsm (norm_nonneg D'))
    calc C * (K * ((S * ‖D‖ + B * (S * ‖k‖)) * (S * ‖D'‖)))
        ≤ C * (K * ((S * ‖D‖ + B * (S * (C * a * ‖D‖))) * (S * ‖D'‖))) := by gcongr
      _ = _ := by ring
  have h3 : K * B * (1 + 2 * B) * (S * ‖k‖ * (S * ‖D‖ + S * ‖k‖)) ≤
      K * B * (1 + 2 * B) * (S * (C * a * ‖D‖) * (S * ‖D‖ + S * (C * a * ‖D‖))) := by gcongr
  have h4 := mul_le_mul_of_nonneg_left h3 hC
  nlinarith

include hend hs hu hlim hcs in
/-- **Entry**: monopoles near in square mean are conjugate to monopoles near in `L²_1`. -/
private theorem exists_entry {C B : ℝ} (hC : 0 ≤ C) (hB0 : 0 ≤ B)
    (heqc : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
    (hinv : ∀ J, ‖J‖ ≤ C * ‖boundedLinearization he u c hc J‖)
    (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖)
    (hsob₆ : ∃ S₆ : ℝ≥0, ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S₆ * ENNReal.ofReal ‖J‖)
    (hB : ∀ x, ‖(c x).1‖ ≤ B) (hBf : ∀ x, ‖(f x).1‖ ≤ B) {K : ℝ} (hK : 0 ≤ K)
    (hKb : ∀ {x : M}, direction he u x ⬝ᵥ direction he u x = 1 → ∀ {B : ℝ}, ‖(c x).1‖ ≤ B →
      ∀ (p : C₇) (z : ℍ[ℝ]),
        ‖-((1 / 2 : ℝ) • pairPotentialAt (direction he u x) p (pairToTriple p)) +
          tripleEquiv (functionTriple (functionPart (tripleEquiv.symm
            (linearizationField he u c x ((z, 0, 0) : V₈)))))‖ ≤
          K * (‖p.1‖ * ‖p‖) + K * (B * ‖z‖))
    {a : ℝ} (ha : a = ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖)
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (heqf : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    (hdf2 : ∀ i, MemLp (fun x => frameDeriv e i f x - frameDeriv e i c x) 2 (frameVolume e))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hf2 : eLpNorm (fun x => f x - c x) 2 (frameVolume e) ≤ ENNReal.ofReal δ) :
    ∃ (f' : M → C₇) (D' : ↥(frameSobolevJets V₈ he)),
      ContMDiff I 𝓘(ℝ, C₇) ∞ f' ∧ IsConjugate he (u, f) (u, f') ∧
      (∀ x, seibergWittenAt he u η x (f' x, fun i => frameDeriv e i f' x) = 0) ∧
      (∀ᵐ x ∂frameVolume e, D'.1 x = (pairToTriple (f' x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (f' y - c y)) x)) ∧
      ‖D'‖ ≤ C * (3 * K * B + K * B * (4 * B + 4) * (C * a)) * δ := by
  obtain ⟨S₆, hS₆⟩ := hsob₆
  obtain ⟨N, -, hN⟩ := hend.exists_bound_frameDeriv_direction hu
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu.2 x)
  have hpc : Continuous fun x => f x - c x := hf.continuous.sub hcs.continuous
  have hsp : ∀ x, ‖(f x).1 - (c x).1‖ ≤ 2 * B := fun x =>
    (norm_sub_le _ _).trans (by linarith [hB x, hBf x])
  have hf4 : MemLp (fun x => (f x).1 - (c x).1) 4 (frameVolume e) :=
    ⟨((continuous_fst.comp hf.continuous).sub
      (continuous_fst.comp hcs.continuous)).aestronglyMeasurable,
      (eLpNorm_four_le_of_sq_le (A := 2 * B) (by positivity) hδ (ae_of_all _ fun x => by
        rw [sq]
        exact mul_le_mul (hsp x) (norm_fst_le (f x - c x)) (norm_nonneg _) (by positivity))
        hf2).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨w, k, b, D', hw, hk, -, hPk, hb, hD', hDeq⟩ :=
    exists_gaugeFixed hu hc hend hs hlim hcs (η := η) (memLp_gaugeDefect_of_monopole heqc)
      (gaugeDefect_eq_zero heqc ▸ contMDiff_const) hC hCb hS₆ hB hN hf
      ⟨hpc.aestronglyMeasurable, hf2.trans_lt ENNReal.ofReal_lt_top⟩ hdf2 hf4
  set f' := phaseGauge he u w f
  have heq' : ∀ x, seibergWittenAt he u η x (f' x, fun i => frameDeriv e i f' x) = 0 := fun x =>
    norm_eq_zero.1 (by rw [norm_seibergWittenAt_phaseGauge hu hn hf hw x, heqf x, norm_zero])
  refine ⟨f', D', contMDiff_phaseGauge hu hf hw, isConjugate_phaseGauge hu hn hw, heq', hD', ?_⟩
  have ha0 : 0 ≤ a := ha ▸ norm_nonneg _
  have hbn : ‖b‖ ≤ a * δ := by
    rw [Lp.norm_def, ha]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x => f x - c x)
      (hb.mono fun x hx => ?_) 2).trans (mul_le_mul' le_rfl hf2)
    rw [hx]
    refine ((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_pairToTriple]
    simp [Prod.norm_def]
  have hkn : ‖k‖ ≤ C * a * δ := by
    rw [mul_assoc]
    exact (hCb k).trans (mul_le_mul_of_nonneg_left (hPk.trans hbn) hC)
  have hTD : ∀ᵐ x ∂frameVolume e, ‖boundedLinearization he u c hc D' x‖ ≤
      3 * K * B * ‖f x - c x‖ + K * B * (4 * B + 4) * ‖k.1 x‖ := by
    filter_upwards [hDeq, hk] with x hx hkx
    rw [hx, heq' x, heqc x, sub_zero, map_zero, map_zero, add_zero]
    have hw1 : |w x| ≤ ‖k.1 x‖ := by
      rw [hkx]
      exact norm_fst_le ((w x, fun i => frameDeriv e i w x) : ℝ × (Fin 3 → ℝ))
    have hw2 : ‖fun i => frameDeriv e i w x‖ ≤ ‖k.1 x‖ := by
      rw [hkx]
      exact norm_snd_le ((w x, fun i => frameDeriv e i w x) : ℝ × (Fin 3 → ℝ))
    have h1 : ‖(f' x - c x).1‖ ≤ 2 * B := by
      refine (norm_sub_le _ _).trans ?_
      show ‖(f x).1 * phaseQuat (direction he u x) (w x)‖ + ‖(c x).1‖ ≤ _
      rw [norm_mul, norm_phaseQuat (hn x), mul_one]
      linarith [hB x, hBf x]
    have h2 : ‖f' x - c x‖ ≤ ‖f x - c x‖ + (B + 2) * ‖k.1 x‖ := by
      refine norm_prod_le_iff.2 ⟨(norm_phaseGauge_fst_sub_le hn x).trans (add_le_add
        (norm_fst_le (f x - c x)) ?_), ?_⟩
      · rw [mul_comm]
        exact mul_le_mul (by linarith [hB x]) hw1 (abs_nonneg _) (by positivity)
      · rw [show (f' x - c x).2 = (f x - c x).2 + (2 : ℝ) • fun i => frameDeriv e i w x by
          simp [f', phaseGauge]; abel]
        refine (norm_add_le _ _).trans (add_le_add (norm_snd_le _) ?_)
        rw [norm_smul, Real.norm_two]
        exact mul_le_mul (by linarith) hw2 (norm_nonneg _) (by positivity)
    refine (hKb (hn x) (hB x) _ _).trans ?_
    have h3 : ‖(f' x).1 - (c x).1 - (gaugeDirectionField he u c w x).1‖ ≤
        ‖f x - c x‖ + 2 * B * ‖k.1 x‖ := by
      refine (norm_sub_le _ _).trans ?_
      have h4 : ‖(gaugeDirectionField he u c w x).1‖ ≤ B * ‖k.1 x‖ := by
        simp only [gaugeDirectionField, norm_smul, norm_mul, norm_imQ (hn x), mul_one,
          Real.norm_eq_abs]
        rw [mul_comm]
        exact mul_le_mul (hB x) hw1 (abs_nonneg _) hB0
      have h5 : |w x| * ‖(c x).1‖ ≤ B * ‖k.1 x‖ := by
        rw [mul_comm]
        exact mul_le_mul (hB x) hw1 (abs_nonneg _) hB0
      linarith [(norm_phaseGauge_fst_sub_le (c := c) (f := f) (k := w) hn x).trans
        (add_le_add (norm_fst_le (f x - c x)) h5)]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hK)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hB0) hK)).trans_eq ?_
    ring
  have hT := norm_le_of_ae_le_add_two (hpc.norm.aestronglyMeasurable.const_mul (3 * K * B))
    ((Lp.aestronglyMeasurable k.1).norm.const_mul (K * B * (4 * B + 4)))
    (by positivity) (by positivity) hTD
    (eLpNorm_const_mul_le (by positivity) (a := δ) (by rw [eLpNorm_norm]; exact hf2))
    (eLpNorm_const_mul_le (by positivity) (a := ‖k‖) (by
      rw [eLpNorm_norm, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top k.1), ← Lp.norm_def]
      rfl))
  refine (hinv D').trans ((mul_le_mul_of_nonneg_left (hT.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hkn (by positivity)))) hC).trans_eq ?_)
  ring

include hend hs hu hlim hcs in
/-- Repeated screening makes the difference as small as one likes. -/
private theorem exists_conjugate_lt {C B : ℝ} {S : ℝ≥0} (hC : 0 ≤ C) (hB0 : 0 ≤ B)
    (heqc : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
    (hinv : ∀ J, ‖J‖ ≤ C * ‖boundedLinearization he u c hc J‖)
    (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖)
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    (hsob₆ : ∃ S₆ : ℝ≥0, ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S₆ * ENNReal.ofReal ‖J‖)
    (hB : ∀ x, ‖(c x).1‖ ≤ B) (hBf : ∀ x, ‖(f x).1‖ ≤ B) {K : ℝ} (hK : 0 ≤ K)
    (hKb : ∀ {x : M}, direction he u x ⬝ᵥ direction he u x = 1 → ∀ {B : ℝ}, ‖(c x).1‖ ≤ B →
      ∀ (p : C₇) (z : ℍ[ℝ]),
        ‖-((1 / 2 : ℝ) • pairPotentialAt (direction he u x) p (pairToTriple p)) +
          tripleEquiv (functionTriple (functionPart (tripleEquiv.symm
            (linearizationField he u c x ((z, 0, 0) : V₈)))))‖ ≤
          K * (‖p.1‖ * ‖p‖) + K * (B * ‖z‖))
    {a : ℝ} (ha : a = ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖)
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (heqf : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    (hdf2 : ∀ i, MemLp (fun x => frameDeriv e i f x - frameDeriv e i c x) 2 (frameVolume e))
    {L₀ L₁ L₂ r : ℝ} (h₀ : L₀ = C * (3 * K * B + K * B * (4 * B + 4) * (C * a)))
    (h₁ : L₁ = C * K * S * S * (1 + B * (C * a)))
    (h₂ : L₂ = 2 * (C * K * B * (1 + 2 * B) * S * S * (C * a) * (1 + C * a)))
    (hr : 0 < r) (hr' : (L₁ + L₂) * r ≤ 1 / 2)
    (hf2 : eLpNorm (fun x => f x - c x) 2 (frameVolume e) ≤ ENNReal.ofReal (r / (L₀ + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : M → C₇) (D : ↥(frameSobolevJets V₈ he)),
      ContMDiff I 𝓘(ℝ, C₇) ∞ g ∧ IsConjugate he (u, f) (u, g) ∧
      (∀ x, seibergWittenAt he u η x (g x, fun i => frameDeriv e i g x) = 0) ∧
      (∀ᵐ x ∂frameVolume e, (D.1 x).1 = pairToTriple (g x - c x)) ∧ ‖D‖ < ε := by
  have ha0 : 0 ≤ a := ha ▸ norm_nonneg _
  have hL₀ : 0 ≤ L₀ := by rw [h₀]; positivity
  have hL₁ : 0 ≤ L₁ := by rw [h₁]; positivity
  have hL₂ : 0 ≤ L₂ := by rw [h₂]; positivity
  have hiter : ∀ n : ℕ, ∃ (g : M → C₇) (D : ↥(frameSobolevJets V₈ he)),
      ContMDiff I 𝓘(ℝ, C₇) ∞ g ∧ IsConjugate he (u, f) (u, g) ∧
      (∀ x, seibergWittenAt he u η x (g x, fun i => frameDeriv e i g x) = 0) ∧
      (∀ᵐ x ∂frameVolume e, D.1 x = (pairToTriple (g x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (g y - c y)) x)) ∧
      ‖D‖ ≤ r * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      obtain ⟨g, D, hg, hfg, heqg, hD, hDn⟩ := exists_entry hend hs hu hc hlim hcs hC hB0 heqc
        hinv hCb hsob₆ hB hBf hK hKb ha hf heqf hdf2 (δ := r / (L₀ + 1)) (by positivity) hf2
      refine ⟨g, D, hg, hfg, heqg, hD, hDn.trans ?_⟩
      rw [← h₀, pow_zero, mul_one, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    | succ n ih =>
      obtain ⟨g, D, hg, hfg, heqg, hD, hDn⟩ := ih
      have hDr : ‖D‖ ≤ r := hDn.trans (mul_le_of_le_one_right hr.le
        (pow_le_one₀ (by norm_num) (by norm_num)))
      obtain ⟨g', D', hg', hgg', heq', hD', hD'n⟩ := exists_step hend hs hu hc hlim hcs hC hB0
        heqc hinv hCb hsob hsob₆ hB hK hKb ha hg heqg hD (by rw [← h₁]; nlinarith [norm_nonneg D])
      refine ⟨g', D', hg', hfg.trans hgg', heq', hD', hD'n.trans ?_⟩
      rw [← h₂]
      have h3 : L₂ * ‖D‖ ≤ 1 / 2 := by nlinarith [norm_nonneg D]
      calc L₂ * ‖D‖ * ‖D‖ ≤ 1 / 2 * (r * (1 / 2) ^ n) :=
            mul_le_mul h3 hDn (norm_nonneg _) (by norm_num)
        _ = _ := by ring
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hr) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨g, D, hg, hfg, heqg, hD, hDn⟩ := hiter n
  refine ⟨g, D, hg, hfg, heqg, hD.mono fun x hx => congrArg Prod.fst hx, hDn.trans_lt ?_⟩
  rw [lt_div_iff₀ hr] at hn
  linarith

include hend hs hu hlim hcs in
/-- Below the threshold of the gauge fixing at `c` a monopole is conjugate to `c`. -/
private theorem exists_isConjugate_of_small (hE : finrank ℝ E = 3) {C : ℝ} {S : ℝ≥0} (hC : 0 ≤ C)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    (heqc : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
    (hinv : ∀ J, ‖J‖ ≤ C * ‖boundedLinearization he u c hc J‖)
    (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖)
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    (hsob₆ : ∃ S₆ : ℝ≥0, ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S₆ * ENNReal.ofReal ‖J‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : M → C₇) (D : ↥(frameSobolevJets V₈ he)),
      ContMDiff I 𝓘(ℝ, C₇) ∞ g →
      (∀ x, seibergWittenAt he u η x (g x, fun i => frameDeriv e i g x) = 0) →
      (∀ᵐ x ∂frameVolume e, (D.1 x).1 = pairToTriple (g x - c x)) → ‖D‖ < δ →
      IsConjugate he (u, g) (u, c) := by
  obtain ⟨S₆, hS₆⟩ := hsob₆
  obtain ⟨K, hK0, hK⟩ := exists_norm_pairPotentialAt_diag_le
  obtain ⟨δ, hδ, hnear⟩ := exists_gauge_near hend hs hu hc hlim hcs hE hS₆ heqc hC hCb
    (ε := 1 / (C * K * S * S + 1)) (by positivity)
  refine ⟨δ, hδ, fun g D hg heqg hD hDs => ?_⟩
  obtain ⟨g', J, hg', hconj, heq', hJn, hJ, hfun⟩ := hnear η g D hη hg heqg hD hDs
  have hj : ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => g' x - c x := hg'.sub hcs
  have hJv : ∀ᵐ x ∂frameVolume e, (J.1 x).1 = pairToTriple (g' x - c x) :=
    hJ.mono fun x hx => congrArg Prod.fst hx
  have hTJ : ∀ᵐ x ∂frameVolume e, ‖boundedLinearization he u c hc J x‖ ≤
      K * (‖g' x - c x‖ * ‖g' x - c x‖) + 0 * 0 := by
    filter_upwards [coeFn_boundedLinearization hc J, hfun, hJ] with x h1 h2 h3
    set v := linearizationSymbol he u x (c x).1 (c x).2 (J.1 x) with hv
    have hjet : J.1 x = pairJetToTriple (g' x - c x,
        fun i => frameDeriv e i (fun y => g' y - c y) x) := h3.trans (Prod.ext rfl (funext fun i =>
      frameDeriv_clm_apply e i pairToTriple (hj.mdifferentiableAt (by simp))))
    have hx := seibergWittenAt_add_quadratic he u η x (c x, fun i => frameDeriv e i c x)
      (g' x - c x, fun i => frameDeriv e i (fun y => g' y - c y) x)
    rw [show ((c x, fun i => frameDeriv e i c x) + (g' x - c x,
        fun i => frameDeriv e i (fun y => g' y - c y) x) : C₇ × (Fin 3 → C₇)) =
          (g' x, fun i => frameDeriv e i g' x) from
      Prod.ext (add_sub_cancel (c x) (g' x)) (funext fun i => by
        show frameDeriv e i c x + frameDeriv e i (fun y => g' y - c y) x = frameDeriv e i g' x
        rw [← frameDeriv_fun_add e i (hcs.mdifferentiableAt (by simp))
          (hj.mdifferentiableAt (by simp))]
        simp only [add_sub_cancel]), heq' x, heqc x, zero_add, ← hjet] at hx
    have hv2 : v =
        pairToTriple (-monopoleQuadratic (direction he u x) (g' x - c x) (g' x - c x)) := by
      rw [← eq_neg_of_add_eq_zero_left hx.symm]
      exact Prod.ext rfl (Prod.ext rfl h2)
    rw [h1, hv2, map_neg, map_neg, norm_neg, mul_zero, add_zero, ← mul_assoc]
    have h4 : tripleEquiv (pairToTriple (monopoleQuadratic (direction he u x) (g' x - c x)
        (g' x - c x))) = (1 / 2 : ℝ) • pairPotentialAt (direction he u x) (g' x - c x)
          (pairToTriple (g' x - c x)) := by
      rw [monopoleQuadratic_apply, map_smul, map_smul, pairPotentialAt_apply]
      simp [pairToTriple, tripleToPair]
    rw [h4, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
      (((hK _ (norm_direction_le_one he u x)).2 _).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_fst_le _) hK0) (norm_nonneg _)
  have hm : AEStronglyMeasurable (fun x => ‖g' x - c x‖) (frameVolume e) :=
    hj.continuous.norm.aestronglyMeasurable
  have h4 := eLpNorm_four_pair_le hsob hJv
  have hT := norm_le_of_ae_le_add_two ((hm.mul hm).const_mul K)
    (aestronglyMeasurable_const (b := (0 : ℝ) * 0)) (by positivity) le_rfl hTJ
    (eLpNorm_two_mul_le hK0 (by positivity) hm hm h4 h4) (by simp)
  have hJ0 : J = 0 := by
    refine norm_le_zero_iff.1 ?_
    have h1 := (hinv J).trans (mul_le_mul_of_nonneg_left hT hC)
    rw [lt_div_iff₀ (by positivity)] at hJn
    nlinarith [norm_nonneg J]
  have hgc : g' = c := by
    have := isOpenPosMeasure_frameVolume he
    refine Measure.eq_of_ae_eq (μ := frameVolume e) ?_ hg'.continuous hcs.continuous
    filter_upwards [hJv, Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)] with x h1 h2
    rw [hJ0, ZeroMemClass.coe_zero, h2] at h1
    have h3 := congrArg tripleToPair h1
    simp at h3
    exact sub_eq_zero.1 (Prod.ext h3.1.symm h3.2.symm)
  exact hgc ▸ hconj

omit [T2Space M] [SigmaCompactSpace M] in
/-- **Isolation.**  The threshold only depends on the bound of the inverse of the operator, the
Sobolev constant and the bound of the spinors. -/
theorem exists_forall_isConjugate_of_near [T2Space M] [SigmaCompactSpace M]
    (hE : finrank ℝ E = 3) (C : ℝ) (S : ℝ≥0) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {e : Fin 3 → (x : M) → TangentSpace I x}
      {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} {τ : M → ℝ}
      {c f : M → C₇} {s : ℝ} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ},
      IsCylindricalEnd he u τ → s ≠ 0 →
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) →
      ∀ hc : MemLp (linearizationField he u c) ∞ (frameVolume e),
      Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)) → ContMDiff I 𝓘(ℝ, C₇) ∞ c →
      (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) →
      (∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0) →
      (∀ J, ‖J‖ ≤ C * ‖boundedLinearization he u c hc J‖) →
      (∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖) →
      (∀ J : ↥(frameSobolevJets V₈ he),
        eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖) →
      (∃ S₆ : ℝ≥0, ∀ J : ↥(frameSobolevJets V₈ he),
        eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S₆ * ENNReal.ofReal ‖J‖) →
      (∀ x, ‖(c x).1‖ ≤ B) → (∀ x, ‖(f x).1‖ ≤ B) → ContMDiff I 𝓘(ℝ, C₇) ∞ f →
      (∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0) →
      (∀ i, MemLp (fun x => frameDeriv e i f x - frameDeriv e i c x) 2 (frameVolume e)) →
      eLpNorm (fun x => f x - c x) 2 (frameVolume e) ≤ ENNReal.ofReal δ →
      IsConjugate he (u, f) (u, c) := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_norm_pairPotentialAt_diag_le
  set C' := max C 0
  set B' := max B 0
  set a := ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖
  set K := max K₀ a
  set L₁ := C' * K * S * S * (1 + B' * (C' * a))
  set L₂ := 2 * (C' * K * B' * (1 + 2 * B') * S * S * (C' * a) * (1 + C' * a))
  set L₀ := C' * (3 * K * B' + K * B' * (4 * B' + 4) * (C' * a))
  have hK0 : 0 ≤ K := le_max_of_le_left hK₀
  set r := 1 / (2 * (L₁ + L₂) + 1)
  have hr : 0 < r := by positivity
  refine ⟨r / (L₀ + 1), by positivity,
    fun {e he u τ c f s η} hend hs hu hc hlim hcs hη heqc hinv hCb hsob hsob₆ hB hBf hf heqf hdf2
      hf2 => ?_⟩
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hinv' : ∀ J, ‖J‖ ≤ C' * ‖boundedLinearization he u c hc J‖ := fun J =>
    (hinv J).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hCb' : ∀ k, ‖k‖ ≤ C' * ‖gaugeImage he u c hc k‖ := fun k =>
    (hCb k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hB' : ∀ x, ‖(c x).1‖ ≤ B' := fun x => (hB x).trans (le_max_left _ _)
  have hKb : ∀ {x : M}, direction he u x ⬝ᵥ direction he u x = 1 → ∀ {B : ℝ}, ‖(c x).1‖ ≤ B →
      ∀ (p : C₇) (z : ℍ[ℝ]),
        ‖-((1 / 2 : ℝ) • pairPotentialAt (direction he u x) p (pairToTriple p)) +
          tripleEquiv (functionTriple (functionPart (tripleEquiv.symm
            (linearizationField he u c x ((z, 0, 0) : V₈)))))‖ ≤
          K * (‖p.1‖ * ‖p‖) + K * (B * ‖z‖) := fun {x} hn {B} hBx p z =>
    norm_equation_le hn hBx hK p z
  obtain ⟨δ, hδ, hsmall⟩ := exists_isConjugate_of_small hend hs hu hc hlim hcs hE hC0 hη heqc
    hinv' hCb' hsob hsob₆
  have hr' : (L₁ + L₂) * r ≤ 1 / 2 := by
    have h : r * (2 * (L₁ + L₂) + 1) = 1 := one_div_mul_cancel (by positivity)
    nlinarith
  obtain ⟨g, D, hg, hfg, heqg, hD, hDn⟩ := exists_conjugate_lt hend hs hu hc hlim hcs hC0
    (le_max_right B 0) heqc hinv' hCb' hsob hsob₆ hB' (fun x => (hBf x).trans (le_max_left _ _))
    hK0 hKb rfl hf heqf hdf2 (L₁ := L₁) (L₂ := L₂) (L₀ := L₀) rfl rfl rfl hr hr' hf2 hδ
  exact hfg.trans (hsmall g D hg heqg hD hDn)

end SeibergWitten.Cylinder

end
