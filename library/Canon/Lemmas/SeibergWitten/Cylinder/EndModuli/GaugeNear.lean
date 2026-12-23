/-
Gauge fixing of a solution near a monopole on a manifold with an end.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ExactSlice
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeFixedPoint
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.SliceMonopole

/-!
# Gauge fixing near a monopole

A smooth solution `f` of perturbed equations which is close in `L²_1` to a smooth configuration
`c` has a residual at `c` bounded by the distance: it is the operator and the part of degree two
at the difference.  If moreover `c` is a monopole and a small phase moves `f - c` orthogonal to
the gauge directions at `c`, the moved difference is an exact slice: it is the jet of a conjugate
solution, of `L²_1` norm as small as one likes, and the function of the operator at it vanishes.

## Main results

* `SeibergWitten.Cylinder.exists_residual`: the residual is square integrable and small.
* `SeibergWitten.Cylinder.exists_gauge_near_of_phase`: the conjugate solution in the slice.
* `SeibergWitten.Cylinder.exists_gauge_near`: the same with the phase of the fixed point.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

attribute [local instance] SeibergWitten.fact_one_le_four

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {c f : M → C₇}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The projection of Euclidean triples on those without function. -/
def pairProjection : TripleSpace →L[ℝ] TripleSpace :=
  pairToTripleSpace ∘L tripleToPair ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)

/-- Its value. -/
theorem pairProjection_tripleEquiv (v : V₈) :
    pairProjection (tripleEquiv v) = pairToTripleSpace (tripleToPair v) := by
  simp [pairProjection]

/-- **The residual at a configuration near a solution**: it is square integrable and bounded by
the distance. -/
theorem exists_residual (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c) (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (heq : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    {Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e)}
    (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)
    (D₀ : ↥(frameSobolevJets V₈ he))
    (hD₀ : ∀ᵐ x ∂frameVolume e, (D₀.1 x).1 = pairToTriple (f x - c x)) :
    ∃ A : Lp TripleSpace 2 (frameVolume e),
      A =ᵐ[frameVolume e] (fun x => pairToTripleSpace
        (seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x))) ∧
      ‖A‖ ≤ ‖pairProjection.compLpL 2 (frameVolume e) ∘L boundedLinearization he u c hc‖ * ‖D₀‖ +
        ‖Q‖ * ‖D₀‖ * ‖D₀‖ := by
  set L := pairProjection.compLpL 2 (frameVolume e) ∘L boundedLinearization he u c hc
  refine ⟨-(L D₀ + (1 / 2 : ℝ) • Q D₀ D₀), ?_, ?_⟩
  · set d : M → C₇ := fun x => f x - c x
    have hd : ContMDiff I 𝓘(ℝ, C₇) ∞ d := hf.sub hcs
    have hY : ContMDiff I 𝓘(ℝ, V₈) ∞ fun x => pairToTriple (d x) := pairToTriple.contMDiff.comp hd
    have hjet : ∀ᵐ x ∂frameVolume e,
        D₀.1 x = pairJetToTriple (d x, fun i => frameDeriv e i d x) := by
      filter_upwards [hD₀, ae_all_iff.2 fun i => ((D₀.2 i).congr hD₀ (ae_eq_refl _)).ae_eq
        (isWeakFrameDeriv_frameDeriv he i (hY.of_le (by simp)))] with x h1 h2
      refine Prod.ext h1 (funext fun i => (h2 i).trans ?_)
      exact frameDeriv_clm_apply e i pairToTriple (hd.mdifferentiableAt (by simp))
    filter_upwards [Lp.coeFn_neg (L D₀ + (1 / 2 : ℝ) • Q D₀ D₀),
      Lp.coeFn_add (L D₀) ((1 / 2 : ℝ) • Q D₀ D₀), Lp.coeFn_smul (1 / 2 : ℝ) (Q D₀ D₀),
      hQ D₀ D₀, pairProjection.coeFn_compLpL (boundedLinearization he u c hc D₀),
      coeFn_boundedLinearization hc D₀, hjet] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.neg_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4,
      show L D₀ x = pairProjection.compLpL 2 (frameVolume e) (boundedLinearization he u c hc D₀) x
        from rfl, h5, h6, pairProjection_tripleEquiv,
      half_smul_tripleCross_self he u x (by rw [h7]; rfl), endQuadratic_eq, h7, ← map_add,
      ← map_neg]
    refine congrArg _ (neg_eq_of_add_eq_zero_left ?_)
    have hx := seibergWittenAt_add_quadratic he u η x (c x, fun i => frameDeriv e i c x)
      (d x, fun i => frameDeriv e i d x)
    rw [show ((c x, fun i => frameDeriv e i c x) + (d x, fun i => frameDeriv e i d x) :
        C₇ × (Fin 3 → C₇)) = (f x, fun i => frameDeriv e i f x) from
      Prod.ext (add_sub_cancel (c x) (f x)) (funext fun i => by
        show frameDeriv e i c x + frameDeriv e i d x = frameDeriv e i f x
        rw [← frameDeriv_fun_add e i (hcs.mdifferentiableAt (by simp))
          (hd.mdifferentiableAt (by simp))]
        simp only [d, add_sub_cancel]), heq x] at hx
    exact (add_assoc _ _ _).symm.trans hx.symm
  · rw [norm_neg]
    refine (norm_add_le _ _).trans (add_le_add (L.le_opNorm D₀) ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (Q.le_opNorm₂ D₀ D₀)

/-- A threshold below which the three terms of the estimate of a slice solution are small. -/
theorem exists_threshold_quadratic (ε : ℝ) (hε : 0 < ε) {C A N : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hN : 0 ≤ N) : ∃ η₁ d : ℝ, 0 < η₁ ∧ 0 < d ∧
      ∀ a r y, a ≤ 2 * η₁ → 0 ≤ a → r ≤ N * d → y ≤ N * d →
        C * (A * a * a + r + y) < ε := by
  refine ⟨min 1 (ε / (16 * (C * A) + 1)), ε / (8 * (C * N) + 1), by positivity, by positivity,
    fun a r y ha ha0 hr hy => ?_⟩
  set η₁ := min 1 (ε / (16 * (C * A) + 1))
  have h0 : 0 < η₁ := by positivity
  have h1 : η₁ * η₁ ≤ η₁ := by nlinarith [min_le_left 1 (ε / (16 * (C * A) + 1))]
  have h2 : η₁ * (16 * (C * A) + 1) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h3 : ε / (8 * (C * N) + 1) * (8 * (C * N) + 1) = ε :=
    div_mul_cancel₀ ε (by positivity)
  have h4 : C * A * (a * a) ≤ C * A * (4 * η₁) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left (add_le_add hr hy) hC
  have h6 : 0 < ε / (8 * (C * N) + 1) := by positivity
  nlinarith

omit [T2Space M] [SigmaCompactSpace M] in
/-- Where values of jets are in `L⁴` by a bounded map, their norms there are bounded. -/
private theorem eLpNorm_four_le_of_valueFour
    (T₄ : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp V₈ 4 (frameVolume e))
    (hT₄ : ∀ J, T₄ J =ᵐ[frameVolume e] fun x => (J.1 x).1) (J : ↥(frameSobolevJets V₈ he)) :
    eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ ‖T₄‖₊ * ENNReal.ofReal ‖J‖ := by
  rw [← eLpNorm_congr_ae (hT₄ J), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (T₄ J)),
    ← Lp.norm_def, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (T₄.le_opNorm J)

variable {τ : M → ℝ} {s : ℝ} {η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
  (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
  (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)

omit [T2Space M] [SigmaCompactSpace M] in
include hc in
/-- The expanded equations, pointwise. -/
private theorem ae_expandedEquation {Q : ↥(frameSobolevJets V₈ he) →L[ℝ]
      ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)
    {D : ↥(frameSobolevJets V₈ he)} {A : Lp TripleSpace 2 (frameVolume e)} {p : M → C₇}
    (hA : A =ᵐ[frameVolume e] fun x => pairToTripleSpace (p x))
    (heq : boundedLinearization he u c hc D + (1 / 2 : ℝ) • Q D D + A = 0) :
    ∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc D x +
      tripleCross he u x ((0 : ↥(frameSobolevJets V₈ he)).1 x).1 (D.1 x).1 +
        (1 / 2 : ℝ) • tripleCross he u x (D.1 x).1 (D.1 x).1 + pairToTripleSpace (p x) = 0 := by
  have h0 : (boundedLinearization he u c hc D + (1 / 2 : ℝ) • Q D D + A :
      Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun _ => (0 : TripleSpace) := by
    rw [heq]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [h0, hA, Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e), hQ D D,
    Lp.coeFn_add (boundedLinearization he u c hc D + (1 / 2 : ℝ) • Q D D) A,
    Lp.coeFn_add (boundedLinearization he u c hc D) ((1 / 2 : ℝ) • Q D D),
    Lp.coeFn_smul (1 / 2 : ℝ) (Q D D)] with x h h1 h2 h4 h5 h6 h7
  rw [h5, Pi.add_apply, h6, Pi.add_apply, h7, Pi.smul_apply, h4, h1] at h
  rw [ZeroMemClass.coe_zero, h2, Pi.zero_apply, Prod.fst_zero, map_zero, _root_.zero_apply,
    add_zero]
  exact h

omit [T2Space M] [SigmaCompactSpace M] in
include hc in
/-- A solution of the expanded equations without function has no function in its image. -/
private theorem ae_function_eq_zero {D : ↥(frameSobolevJets V₈ he)} {p : M → C₇}
    (hD : ∀ᵐ x ∂frameVolume e, (D.1 x).1.2.2 = 0)
    (heq : ∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc D x +
      tripleCross he u x ((0 : ↥(frameSobolevJets V₈ he)).1 x).1 (D.1 x).1 +
        (1 / 2 : ℝ) • tripleCross he u x (D.1 x).1 (D.1 x).1 + pairToTripleSpace (p x) = 0) :
    ∀ᵐ x ∂frameVolume e, (linearizationSymbol he u x (c x).1 (c x).2 (D.1 x)).2.2 = 0 := by
  filter_upwards [heq, hD, coeFn_boundedLinearization hc D,
    Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)] with x h h2 h3 h4
  rw [h3, ZeroMemClass.coe_zero, h4, Pi.zero_apply, Prod.fst_zero, map_zero, _root_.zero_apply,
    add_zero, half_smul_tripleCross_self he u x h2, endQuadratic_eq, add_assoc, ← map_add] at h
  simpa [pairToTripleSpace] using congrArg (fun v : TripleSpace => (tripleEquiv.symm v).2.2) h

set_option maxHeartbeats 600000 in
-- the statement quantifies over jets of two bundles
include hend hs hu hlim hcs in
/-- **Gauge fixing near a monopole, from a small phase.**  If small phases move differences from
`c` orthogonal to the gauge directions, then a solution of any perturbed equations close to `c` is
conjugate to one whose difference from `c` is as small as one likes, with no function in its
image under the operator. -/
theorem exists_gauge_near_of_phase (hE : finrank ℝ E = 3) {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    (heqc : ∀ x, seibergWittenAt he u η₀ x (c x, fun i => frameDeriv e i c x) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hCb : ∀ h, ‖h‖ ≤ C * ‖gaugeImage he u c hc h‖)
    (hphase : ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ (f : M → C₇) (D₀ : ↥(frameSobolevJets V₈ he)),
      ContMDiff I 𝓘(ℝ, C₇) ∞ f →
      (∀ᵐ x ∂frameVolume e, (D₀.1 x).1 = pairToTriple (f x - c x)) → ‖D₀‖ < δ →
      ∃ (k : ↥(frameSobolevJets ℝ he)) (Y : Lp TripleSpace 2 (frameVolume e)),
        ‖k‖ ≤ L * ‖D₀‖ ∧ ‖Y‖ ≤ L * ‖D₀‖ ∧
        (Y =ᵐ[frameVolume e] fun x => tripleEquiv (phaseShift he u f c x (k.1 x))) ∧
        ∀ h, ⟪Y, gaugeImage he u c hc h⟫ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (f : M → C₇)
      (D₀ : ↥(frameSobolevJets V₈ he)),
      (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) →
      ContMDiff I 𝓘(ℝ, C₇) ∞ f →
      (∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0) →
      (∀ᵐ x ∂frameVolume e, (D₀.1 x).1 = pairToTriple (f x - c x)) → ‖D₀‖ < δ →
      ∃ (f' : M → C₇) (J : ↥(frameSobolevJets V₈ he)),
        ContMDiff I 𝓘(ℝ, C₇) ∞ f' ∧ IsConjugate he (u, f) (u, f') ∧
        (∀ x, seibergWittenAt he u η x (f' x, fun i => frameDeriv e i f' x) = 0) ∧ ‖J‖ < ε ∧
        (∀ᵐ x ∂frameVolume e, J.1 x = (pairToTriple (f' x - c x),
          fun i => frameDeriv e i (fun y => pairToTriple (f' y - c y)) x)) ∧
        ∀ᵐ x ∂frameVolume e, (linearizationSymbol he u x (c x).1 (c x).2 (J.1 x)).2.2 = 0 := by
  have : ProperSpace (V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) := FiniteDimensional.proper ℝ _
  have hqm : AEStronglyMeasurable (tripleCross he u) (frameVolume e) :=
    (contMDiff_tripleCross hu).continuous.aestronglyMeasurable
  obtain ⟨δ₀, L₀, hδ₀, hL₀, hph⟩ := hphase
  obtain ⟨T₄, hT₄, hT₄ε⟩ := exists_valueFour hsob
  have hsob4 : ∀ J : ↥(frameSobolevJets V₈ he), eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤
      ‖T₄‖₊ * ENNReal.ofReal ‖J‖ := eLpNorm_four_le_of_valueFour T₄ hT₄
  obtain ⟨A₀, hA₀, hA₀b⟩ := exists_norm_tripleCross_le he u
  obtain ⟨Q, hQ⟩ := exists_endBilin (he := he) hqm hA₀b hsob4
  have hQn : ∀ J K, ‖Q J K‖ ≤ A₀ * ‖T₄ J‖ * ‖T₄ K‖ :=
    norm_endBilinLp_le T₄ hA₀ hA₀b fun a b => (hQ a b).trans (by
      filter_upwards [hT₄ a, hT₄ b] with x h1 h2
      rw [h1, h2])
  obtain ⟨L₁, hL₁, hexact⟩ := exists_exactSlice hend hs hu hc hlim hcs
    hqm hQ heqc hsob hC hCb 1
  obtain ⟨C₂, hC₂, hest⟩ := exists_norm_le_perturbed hc hend hs hlim hT₄ε hA₀ hQn (le_refl 0)
  set K := ‖pairProjection.compLpL 2 (frameVolume e) ∘L boundedLinearization he u c hc‖ + ‖Q‖
  have hK : 0 ≤ K := by positivity
  obtain ⟨η₁, d₁, hη₁, hd₁, hsmall⟩ := exists_threshold_quadratic ε hε hC₂ hA₀
    (N := K + L₀) (by positivity)
  obtain ⟨C₄, hC₄, hfour⟩ := hT₄ε (η₁ / (L₁ * (1 + K) + 1)) (by positivity)
  refine ⟨min (min δ₀ 1) (min (1 / (L₀ + 1)) (min d₁ (η₁ / (C₄ * L₀ + 1)))), by positivity,
    fun η f D₀ hη hf heqf hD₀ hsm => ?_⟩
  simp only [lt_min_iff] at hsm
  obtain ⟨⟨hδ, hone⟩, hLd, hd, hfd⟩ := hsm
  obtain ⟨k, Y, hk, hYn, hY, horth⟩ := hph f D₀ hf hD₀ hδ
  have hD₀j : ∀ᵐ x ∂frameVolume e, D₀.1 x = (pairToTriple (f x - c x),
      fun i => frameDeriv e i (fun y => pairToTriple (f y - c y)) x) := by
    filter_upwards [hD₀, ae_all_iff.2 fun i => ((D₀.2 i).congr hD₀ (ae_eq_refl _)).ae_eq
      (isWeakFrameDeriv_frameDeriv he i ((pairToTriple.contMDiff.comp (hf.sub hcs)).of_le
        (by simp)))] with x h1 h2
    exact Prod.ext h1 (funext h2)
  have h0 : ∀ᵐ x ∂frameVolume e, (0 : ↥(frameSobolevJets V₈ he)).1 x = (pairToTriple (c x - c x),
      fun i => frameDeriv e i (fun y => pairToTriple (c y - c y)) x) := by
    filter_upwards [Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)] with x hx
    rw [ZeroMemClass.coe_zero, hx]
    simp only [sub_self, map_zero, frameDeriv_fun_const]
    rfl
  obtain ⟨A, hA, hAn⟩ := exists_residual hc hcs hf heqf hQ D₀ hD₀
  have hL1 : L₀ * ‖D₀‖ ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hLd
    nlinarith [norm_nonneg D₀]
  obtain ⟨D, hDY, hDeq, hDn⟩ := hexact η f c hf hcs heqf 0 D₀ k Y A h0 hD₀j hY
    (fun h => by simpa using horth h) hA (by simp) hone.le (hk.trans hL1) (hYn.trans hL1)
  rw [map_zero, _root_.zero_apply, add_zero] at hDeq
  have hAK : ‖A‖ ≤ K * ‖D₀‖ := hAn.trans (by
    rw [add_mul]
    refine add_le_add le_rfl ?_
    exact mul_le_of_le_one_right (by positivity) hone.le)
  have hDM : ‖D‖ ≤ L₁ * (1 + K) := hDn.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hAK.trans (mul_le_of_le_one_right hK hone.le))) hL₁)
  have hT4D : ‖T₄ D‖ ≤ 2 * η₁ := by
    refine (hfour D).trans ?_
    rw [hDY, two_mul]
    refine add_le_add ((mul_le_mul_of_nonneg_left hDM (by positivity)).trans ?_)
      ((mul_le_mul_of_nonneg_left hYn hC₄).trans ?_)
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · rw [lt_div_iff₀ (by positivity)] at hfd
      nlinarith [norm_nonneg D₀]
  have hJε : ‖D‖ < ε := by
    refine lt_of_le_of_lt ((hest 0 (by simp) D).trans (mul_le_mul_of_nonneg_left ?_ hC₂))
      (hsmall ‖T₄ D‖ ‖A‖ ‖Y‖ hT4D (norm_nonneg _) (hAK.trans (mul_le_mul (by linarith) hd.le
        (norm_nonneg _) (by positivity))) (hYn.trans (mul_le_mul (by linarith) hd.le
          (norm_nonneg _) (by positivity))))
    rw [map_zero, _root_.zero_apply, add_zero, hDY,
      show boundedLinearization he u c hc D = -((1 / 2 : ℝ) • Q D D + A) from
        eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans hDeq), norm_neg]
    refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) le_rfl
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hQn D D)
  have hDv : ∀ᵐ x ∂frameVolume e, (D.1 x).1 = phaseShift he u f c x (k.1 x) := by
    have h := coeFn_tripleIncl he D
    rw [hDY] at h
    filter_upwards [h, hY] with x h1 h2
    exact tripleEquiv.injective (h1.symm.trans h2)
  have hDpt := ae_expandedEquation hc hQ hA hDeq
  have h0v : ∀ᵐ x ∂frameVolume e,
      ((0 : ↥(frameSobolevJets V₈ he)).1 x).1 = pairToTriple (c x - c x) :=
    h0.mono fun x hx => congrArg Prod.fst hx
  obtain ⟨φ, f', -, -, hs', hconj, heq', hDjet⟩ := exists_sliceMonopole_of_equation hu hE hend hs hc
    hlim hsob4 hcs hf heqf hcs 0 h0v k D hDv
    (a := fun x => pairToTripleSpace
      (seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)))
    (pairToTripleSpace.contMDiff.comp (contMDiff_seibergWittenAt_jet hu hη hcs)) hDpt
  refine ⟨f', D, hs', hconj, heq', hJε, hDjet, ae_function_eq_zero hc ?_ hDpt⟩
  filter_upwards [hDv] with x hx
  rw [hx]
  rfl

set_option maxHeartbeats 600000 in
-- the statement quantifies over jets of two bundles
include hend hs hu hlim hcs in
/-- **Gauge fixing near a monopole.**  Where gauge directions are bounded below, a solution of any
perturbed equations close to `c` is conjugate to one close to `c` in its slice. -/
theorem exists_gauge_near (hE : finrank ℝ E = 3) {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    (heqc : ∀ x, seibergWittenAt he u η₀ x (c x, fun i => frameDeriv e i c x) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hCb : ∀ h, ‖h‖ ≤ C * ‖gaugeImage he u c hc h‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (f : M → C₇)
      (D₀ : ↥(frameSobolevJets V₈ he)),
      (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) →
      ContMDiff I 𝓘(ℝ, C₇) ∞ f →
      (∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0) →
      (∀ᵐ x ∂frameVolume e, (D₀.1 x).1 = pairToTriple (f x - c x)) → ‖D₀‖ < δ →
      ∃ (f' : M → C₇) (J : ↥(frameSobolevJets V₈ he)),
        ContMDiff I 𝓘(ℝ, C₇) ∞ f' ∧ IsConjugate he (u, f) (u, f') ∧
        (∀ x, seibergWittenAt he u η x (f' x, fun i => frameDeriv e i f' x) = 0) ∧ ‖J‖ < ε ∧
        (∀ᵐ x ∂frameVolume e, J.1 x = (pairToTriple (f' x - c x),
          fun i => frameDeriv e i (fun y => pairToTriple (f' y - c y)) x)) ∧
        ∀ᵐ x ∂frameVolume e, (linearizationSymbol he u x (c x).1 (c x).2 (J.1 x)).2.2 = 0 := by
  refine exists_gauge_near_of_phase hend hs hu hc hlim hcs hE hsob heqc hC hCb ?_ hε
  have : ProperSpace (V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) := FiniteDimensional.proper ℝ _
  obtain ⟨T₄, hT₄, -⟩ := exists_valueFour hsob
  obtain ⟨A₀, -, hA₀b⟩ := exists_norm_tripleCross_le he u
  obtain ⟨Q, hQ⟩ := exists_endBilin (he := he)
    (contMDiff_tripleCross hu).continuous.aestronglyMeasurable hA₀b (S := ‖T₄‖₊)
    fun J => eLpNorm_four_le_of_valueFour T₄ hT₄ J
  obtain ⟨K, -, hK⟩ := exists_norm_le_of_tendsto_end hend.isCompact_le hcs.continuous hlim
  obtain ⟨δ, L, ρ, hδ, hL, -, hph⟩ := exists_gaugePhase hu hc hQ hcs.continuous
    (fun x => (norm_fst_le _).trans (hK x)) hsob hC le_rfl
  refine ⟨δ, L, hδ, hL.le, fun f D₀ _ hD₀ hn => ?_⟩
  have h0 : gaugeImage he u c hc +
      Q (0 : ↥(frameSobolevJets V₈ he)) ∘L jetCompL he functionTriple =
        gaugeImage he u c hc := by simp
  obtain ⟨k, Y, -, hk, hY, hYv, horth⟩ := (hph 0 norm_zero.le (by rw [h0]; exact hCb)).1 D₀ hn
  refine ⟨k, Y, hk, hY, hYv.trans ?_, fun h => by simpa only [h0] using horth h⟩
  filter_upwards [hD₀, Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)] with x h1 h2
  rw [ZeroMemClass.coe_zero, h2, h1]
  simp [gaugeIncrement, phaseShift, add_sub_cancel]

end SeibergWitten.Cylinder

end
