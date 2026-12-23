/-
A converging sequence of monopoles contains conjugate monopoles when the monopoles are regular.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Discrete.Slices
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge.Screen

/-!
# Discreteness of regular monopoles

Let all monopoles near `c` in the sense of jets be regular and let `f n` be monopoles whose
differences from `c` converge as jets.  Their slices at one of them converge, so their limit is
the jet of a smooth monopole `c'`.  The slices at `c'` tend to zero and solve a quadratic equation
with invertible linear part, so they vanish from some index on: the monopoles are conjugate to
`c'`.

## Main results

* `SeibergWitten.Cylinder.exists_ne_isConjugate`: two members of the sequence are conjugate.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter Manifold.SobolevEmbedding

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
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → C₇} {s : ℝ}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
    Lp TripleSpace 2 (frameVolume e)}
  (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
  (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
  (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
  (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {S : ℝ≥0}
  (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
    eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
  (hE : finrank ℝ E = 3)
  (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)
  (hreg : ∀ g : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ g →
    (∀ x, seibergWittenAt he u η x (g x, fun i => frameDeriv e i g x) = 0) →
    ∀ G : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e, G.1 x =
      (pairToTriple (g x - c x), fun i => frameDeriv e i (fun y => pairToTriple (g y - c y)) x)) →
    ∀ J : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e,
      linearizationSymbol he u x (g x).1 (g x).2 (J.1 x) = 0) → J = 0)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- At a point the slice equation is the monopole equation of the moved configuration. -/
private theorem seibergWittenAt_eq_zero_of_slice {b g : M → C₇}
    (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b) (hg : ContMDiff I 𝓘(ℝ, C₇) ∞ g) {x : M}
    (hbx : seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x) = 0)
    {J B : V₈ × (Fin 3 → V₈)} (hJ : J = (pairToTriple (g x - b x),
      fun i => frameDeriv e i (fun y => pairToTriple (g y - b y)) x))
    (hB : B = (pairToTriple (b x - c x),
      fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x)) {T : TripleSpace}
    (hT : T = tripleEquiv (linearizationSymbol he u x (c x).1 (c x).2 J))
    (h : T + tripleCross he u x B.1 J.1 + (1 / 2 : ℝ) • tripleCross he u x J.1 J.1 +
      (0 : TripleSpace) = 0) :
    seibergWittenAt he u η x (g x, fun i => frameDeriv e i g x) = 0 := by
  have hd : ∀ i, frameDeriv e i b x + frameDeriv e i (fun y => g y - b y) x =
      frameDeriv e i g x := fun i => by
    rw [← frameDeriv_fun_add e i (hb.mdifferentiableAt (by simp))
      ((hg.sub hb).mdifferentiableAt (by simp))]
    exact congrArg (fun F => frameDeriv e i F x) (funext fun y => add_sub_cancel _ _)
  have hK : J = pairJetToTriple (g x - b x, fun i => frameDeriv e i (fun y => g y - b y) x) :=
    hJ.trans (Prod.ext rfl (funext fun i =>
      frameDeriv_clm_apply e i pairToTriple ((hg.sub hb).mdifferentiableAt (by simp))))
  have hx := seibergWittenAt_add he u η x (b x, fun i => frameDeriv e i b x)
    (g x - b x, fun i => frameDeriv e i (fun y => g y - b y) x)
  rw [show ((b x, fun i => frameDeriv e i b x) +
      (g x - b x, fun i => frameDeriv e i (fun y => g y - b y) x) : C₇ × (Fin 3 → C₇)) =
        (g x, fun i => frameDeriv e i g x) from Prod.ext (add_sub_cancel _ _) (funext hd),
    hbx, zero_add, ← hK] at hx
  rw [add_zero, hT, tripleCross_apply, tripleCross_apply, ← map_smul, ← map_add, ← map_add,
    map_eq_zero_iff _ tripleEquiv.injective, hB] at h
  have hsym := linearizationSymbol_add_cross (he := he) (u := u) x (c x) (b x - c x) J
  rw [add_sub_cancel] at hsym
  rw [hx, ← map_smul, ← map_add, hsym]
  refine (congrArg tripleToPair ?_).trans (map_zero _)
  rw [hJ] at h ⊢
  simp only [show ∀ v : C₇, tripleToPair (pairToTriple v) = v from fun _ => rfl] at h ⊢
  exact h

include hend hs hu hc hlim hcs hsob hE hQ in
/-- A solution of the slice equation with no function has a smooth value. -/
private theorem exists_contMDiff_of_slice {b : M → C₇} (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b)
    {B D : ↥(frameSobolevJets V₈ he)}
    (hB : ∀ᵐ x ∂frameVolume e, B.1 x = (pairToTriple (b x - c x),
      fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x))
    (hfun : ∀ᵐ x ∂frameVolume e, (D.1 x).1.2.2 = 0)
    (hDeq : boundedLinearization he u c hc D + Q B D + (1 / 2 : ℝ) • Q D D = 0) :
    ∃ w : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ w ∧ ∀ᵐ x ∂frameVolume e, (D.1 x).1 = w x := by
  obtain ⟨T₄, hT₄, -⟩ := exists_valueFour hsob
  obtain ⟨Br, -, hBr⟩ := exists_norm_tripleCross_le he u
  obtain ⟨Bq, hBq⟩ := exists_norm_endQuadratic_le
  obtain ⟨w, hw, hDw⟩ := exists_contMDiff_of_endEquation hend hs hu hc hlim
    (eLpNorm_four_le_opNorm hT₄) (r := tripleCross he u)
    (fun x h p p' => inner_potentialAt he hu x (tripleToPair h) p p') hBr
    (q := fun x => endQuadratic (direction he u x)) (fun x => endQuadratic_comm _)
    (fun x h p p' => by
      rw [endQuadratic_apply, endQuadratic_apply, real_inner_smul_left, real_inner_smul_right,
        inner_pairPotentialAt he hu])
    (fun x v w => hBq _ (norm_direction_le_one he u x) v w)
    hE hcs (contMDiff_tripleCross hu) (contMDiff_endQuadratic hu) B D
    (b₀ := fun x => pairToTriple (b x - c x)) (pairToTriple.contMDiff.comp (hb.sub hcs))
    (hB.mono fun x hx => congrArg Prod.fst hx) (a := fun _ => (0 : TripleSpace)) contMDiff_const
    (by
      filter_upwards [ae_equation_of_eq_zero hc hQ hDeq, hfun] with x h1 h2
      rw [← half_smul_tripleCross_self he u x h2]
      rwa [add_zero] at h1)
  exact ⟨w, hw, hDw.mono fun x hx => congrArg Prod.fst hx⟩

include hend hs hu hc hlim hcs hη hsob hE hQ in
/-- **A limit of slices is a monopole.** -/
private theorem exists_monopole_of_slice {b : M → C₇} (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b)
    (heqb : ∀ x, seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x) = 0)
    {B D : ↥(frameSobolevJets V₈ he)}
    (hB : ∀ᵐ x ∂frameVolume e, B.1 x = (pairToTriple (b x - c x),
      fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x))
    (hfun : ∀ᵐ x ∂frameVolume e, (D.1 x).1.2.2 = 0)
    (hDeq : boundedLinearization he u c hc D + Q B D + (1 / 2 : ℝ) • Q D D = 0) :
    ∃ g : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ g ∧
      (∀ x, seibergWittenAt he u η x (g x, fun i => frameDeriv e i g x) = 0) ∧
      (∀ᵐ x ∂frameVolume e, D.1 x =
        (pairToTriple (g x - b x), fun i => frameDeriv e i (fun y => pairToTriple (g y - b y)) x)) ∧
      ∀ᵐ x ∂frameVolume e, (B + D).1 x =
        (pairToTriple (g x - c x), fun i => frameDeriv e i (fun y => pairToTriple (g y - c y)) x) := by
  obtain ⟨w, hw, hDw⟩ := exists_contMDiff_of_slice hend hs hu hc hlim hcs hsob hE hQ hb hB hfun hDeq
  set g : M → C₇ := fun x => b x + tripleToPair (w x) with hg
  have hgs : ContMDiff I 𝓘(ℝ, C₇) ∞ g := hb.add (tripleToPair.contMDiff.comp hw)
  have hd : ContMDiff I 𝓘(ℝ, V₈) ∞ fun y => pairToTriple (g y - b y) :=
    pairToTriple.contMDiff.comp (hgs.sub hb)
  have hD : ∀ᵐ x ∂frameVolume e, D.1 x =
      (pairToTriple (g x - b x), fun i => frameDeriv e i (fun y => pairToTriple (g y - b y)) x) := by
    refine jet_ae_eq_of_value D hd ?_
    filter_upwards [hfun, hDw] with x h1 h2
    rw [hg, add_sub_cancel_left, ← h2]
    exact Prod.ext rfl (Prod.ext rfl h1)
  refine ⟨g, hgs, fun x => ?_, hD, ?_⟩
  · have := isOpenPosMeasure_frameVolume he
    refine congrFun (Measure.eq_of_ae_eq (μ := frameVolume e) ?_
      (contMDiff_seibergWittenAt_jet hu hη hgs).continuous (continuous_const (y := (0 : C₇)))) x
    filter_upwards [hD, hB, coeFn_boundedLinearization hc D, ae_equation_of_eq_zero hc hQ hDeq]
      with x hx hBx hT h
    exact seibergWittenAt_eq_zero_of_slice hb hgs (heqb x) hx hBx hT h
  · filter_upwards [Lp.coeFn_add B.1 D.1, hB, hD] with x h1 h2 h3
    rw [Submodule.coe_add, h1, Pi.add_apply, h2, h3]
    refine Prod.ext ?_ (funext fun i => ?_)
    · show pairToTriple (b x - c x) + pairToTriple (g x - b x) = pairToTriple (g x - c x)
      rw [← map_add, sub_add_sub_cancel']
    · show frameDeriv e i (fun y => pairToTriple (b y - c y)) x +
        frameDeriv e i (fun y => pairToTriple (g y - b y)) x = _
      have hbc : ContMDiff I 𝓘(ℝ, V₈) ∞ fun y => pairToTriple (b y - c y) :=
        pairToTriple.contMDiff.comp (hb.sub hcs)
      rw [← frameDeriv_fun_add e i (hbc.mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))]
      exact congrArg (fun F => frameDeriv e i F x) (funext fun y => by
        rw [← map_add, sub_add_sub_cancel'])

include hend hs hu hc hlim hE hQ hreg in
/-- At a regular monopole the linearised operator is bounded below. -/
private theorem exists_norm_le_of_regular {g : M → C₇} (hg : ContMDiff I 𝓘(ℝ, C₇) ∞ g)
    (heqg : ∀ x, seibergWittenAt he u η x (g x, fun i => frameDeriv e i g x) = 0)
    {G : ↥(frameSobolevJets V₈ he)} (hG : ∀ᵐ x ∂frameVolume e, G.1 x =
      (pairToTriple (g x - c x), fun i => frameDeriv e i (fun y => pairToTriple (g y - c y)) x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J, ‖J‖ ≤ C * ‖boundedLinearization he u c hc J + Q G J‖ := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨B, -, hqB⟩ := exists_norm_tripleCross_le he u
  obtain ⟨φ, _, -, hφ, hφb, hφs, hφ1⟩ := hend.exists_exhaustion
  have hcpt : IsCompactOperator (Q G ∘L ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he)) :=
    IsCompactOperator.comp_clm (isCompactOperator_of_tendsto
      ((Q.continuous.tendsto G).comp (tendsto_jetSmul hφ hφb hφ1 G))
      (Eventually.of_forall fun n => (isCompactOperator_endBilin_cut hQ hE
        (aestronglyMeasurable_tripleCross hu) hqB (hφ n)
        ((hend.isCompact_le _).of_isClosed_subset (isClosed_tsupport _) (hφs n)) G).1)) _
  obtain ⟨θ, hθ, C₀, hθc, hC₀⟩ := exists_norm_le_boundedLinearization hend hs hc hlim
  have hinj : ∀ J, (boundedLinearization he u c hc +
      Q G ∘L ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he)) J = 0 → J = 0 := fun J hJ => by
    rw [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hJ
    refine hreg g hg heqg G hG J ?_
    filter_upwards [hG, coeFn_boundedLinearization hc J, hQ G J,
      Lp.coeFn_add (boundedLinearization he u c hc J) (Q G J),
      Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x e1 e2 e3 e4 e5
    rw [hJ, e5, Pi.add_apply, e2, e3, e1, tripleCross_apply, ← map_add] at e4
    have h1 := tripleEquiv.map_eq_zero_iff.1 e4.symm
    have h2 := linearizationSymbol_add_cross (he := he) (u := u) x (c x) (g x - c x) (J.1 x)
    rw [add_sub_cancel] at h2
    rw [h2]
    exact h1
  obtain ⟨ε, C, hε, hC, h⟩ := exists_norm_le_near (T := boundedLinearization he u c hc)
    (K := tripleIncl he ∘L jetSmul he hθ) (isCompactOperator_tripleIncl_jetSmul hθ hθc)
    (Q := Q) (F := ContinuousLinearMap.id ℝ _) (z₀ := G) hcpt hC₀ hinj
  exact ⟨C, hC, fun J => by simpa using h G (by simpa using hε) J⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- A limit of jets of differences of configurations has no function. -/
private theorem ae_function_eq_zero_of_tendsto {b : M → C₇} {g : ℕ → M → C₇}
    {D : ℕ → ↥(frameSobolevJets V₈ he)} (hD : ∀ n, ∀ᵐ x ∂frameVolume e, (D n).1 x =
      (pairToTriple (g n x - b x), fun i => frameDeriv e i (fun y => pairToTriple (g n y - b y)) x))
    {D₁ : ↥(frameSobolevJets V₈ he)} (hlim₁ : Tendsto D atTop (𝓝 D₁)) :
    ∀ᵐ x ∂frameVolume e, (D₁.1 x).1.2.2 = 0 := by
  have h0 : ∀ n, tripleIncl he (D n) =
      tripleIncl he (jetCompL he (pairToTriple ∘L tripleToPair) (D n)) := fun n => Lp.ext (by
    filter_upwards [hD n, coeFn_tripleIncl he (D n),
      coeFn_tripleIncl he (jetCompL he (pairToTriple ∘L tripleToPair) (D n)),
      coeFn_jetCompL he (pairToTriple ∘L tripleToPair) (D n)] with x h1 h2 h3 h4
    rw [h2, h3, h4, h1]
    rfl)
  have h1 : tripleIncl he D₁ =
      tripleIncl he (jetCompL he (pairToTriple ∘L tripleToPair) D₁) := tendsto_nhds_unique
    (((tripleIncl he).continuous.tendsto _).comp hlim₁)
    ((((tripleIncl he ∘L jetCompL he (pairToTriple ∘L tripleToPair))).continuous.tendsto _).comp
      hlim₁ |>.congr fun n => (h0 n).symm)
  filter_upwards [coeFn_tripleIncl he D₁,
    coeFn_tripleIncl he (jetCompL he (pairToTriple ∘L tripleToPair) D₁),
    coeFn_jetCompL he (pairToTriple ∘L tripleToPair) D₁] with x e1 e2 e3
  rw [← h1, e1, e3] at e2
  have := congrArg (fun v : V₈ => v.2.2) (tripleEquiv.injective e2)
  exact this.trans rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- A small solution of a quadratic equation with injective linear part vanishes. -/
private theorem eq_zero_of_quadratic {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : X → Y} {R : X →L[ℝ] X →L[ℝ] Y} {C : ℝ}
    (hC : 0 ≤ C) (hT : ∀ x, ‖x‖ ≤ C * ‖T x‖) {x : X} (h : T x + (1 / 2 : ℝ) • R x x = 0)
    (hx : C * ‖R‖ * ‖x‖ < 1) : x = 0 := by
  by_contra hne
  have h1 : ‖T x‖ ≤ ‖R‖ * ‖x‖ * ‖x‖ := by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (R.le_opNorm₂ x x)
  have h2 := (hT x).trans (mul_le_mul_of_nonneg_left h1 hC)
  have h3 : C * ‖R‖ * ‖x‖ * ‖x‖ < 1 * ‖x‖ :=
    mul_lt_mul_of_pos_right hx (norm_pos_iff.2 hne)
  linarith

set_option maxHeartbeats 1000000 in
-- two rounds of slices of sequences of jets
include hend hs hu hc hlim hcs hη hsob hE hQ hreg in
/-- **Regular monopoles are discrete.**  Of monopoles whose differences from `c` converge as jets
two are conjugate. -/
theorem exists_ne_isConjugate [PreconnectedSpace M] (hvol : frameVolume e univ = ⊤)
    (heqc : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
    {f : ℕ → M → C₇} (hf : ∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (f n))
    (heqf : ∀ n x, seibergWittenAt he u η x (f n x, fun i => frameDeriv e i (f n) x) = 0)
    {D : ℕ → ↥(frameSobolevJets V₈ he)} (hD : ∀ n, ∀ᵐ x ∂frameVolume e, (D n).1 x =
      (pairToTriple (f n x - c x), fun i => frameDeriv e i (fun y => pairToTriple (f n y - c y)) x))
    {D₁ : ↥(frameSobolevJets V₈ he)} (hD₁ : Tendsto D atTop (𝓝 D₁)) :
    ∃ m n, m ≠ n ∧ IsConjugate he (u, f m) (u, f n) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := isOpenPosMeasure_frameVolume he
  have hqm := aestronglyMeasurable_tripleCross (he := he) hu
  obtain ⟨ε₀, Cp, hε₀, hCp, hnear⟩ :=
    exists_norm_le_gaugeImage_near hc hend hs hlim hE hqm hvol hQ D₁
  obtain ⟨ε, L, hε, hL, hslice⟩ := exists_sliceSequence hend hs hu hc hlim hcs heqc hsob hQ hE
    hvol hCp (m := ‖D₁‖ + 1) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hD₁ (min (min ε₀ 1) (ε / 2))
    (lt_min (lt_min hε₀ one_pos) (half_pos hε))
  have hN' : ∀ n, N ≤ n → ‖D n - D₁‖ < ε₀ ∧ ‖D n - D₁‖ < 1 ∧ ‖D n - D₁‖ < ε / 2 := fun n hn => by
    have h := hN n hn
    rw [dist_eq_norm, lt_min_iff, lt_min_iff] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨g, D', hg, heqg, hconj, hjet, hDeq, -, hlip⟩ := hslice (f N) (hf N) (heqf N) (D N) (hD N)
    (by linarith [norm_le_norm_add_norm_sub' (D N) D₁, (hN' N le_rfl).2.1])
    (hnear (D N) (hN' N le_rfl).1) (fun n => f (N + n)) (fun n => hf _) (fun n => heqf _)
    (fun n => D (N + n) - D N) (fun n => jet_sub_of_sub hcs (hf _) (hf N) (hD _) (hD N))
    (fun n => by
      linarith [norm_sub_le_norm_sub_add_norm_sub (D (N + n)) D₁ (D N),
        norm_sub_rev D₁ (D N), (hN' (N + n) le_self_add).2.2, (hN' N le_rfl).2.2])
  have hcau : CauchySeq D' := by
    refine Metric.cauchySeq_iff.2 fun δ hδ => ?_
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hD₁.cauchySeq (δ / (L + 1)) (by positivity)
    refine ⟨K, fun i hi j hj => ?_⟩
    have h := hK (N + i) (hi.trans le_add_self) (N + j) (hj.trans le_add_self)
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h
    rw [dist_eq_norm]
    have h' := hlip i j
    simp only [sub_sub_sub_cancel_right] at h'
    linarith [norm_nonneg (D (N + i) - D (N + j))]
  obtain ⟨D₂, hD₂⟩ := cauchySeq_tendsto_of_complete hcau
  have hDeq₂ : boundedLinearization he u c hc D₂ + Q (D N) D₂ + (1 / 2 : ℝ) • Q D₂ D₂ = 0 := by
    have hcont : Continuous fun J => boundedLinearization he u c hc J + Q (D N) J +
        (1 / 2 : ℝ) • Q J J := by
      fun_prop
    exact tendsto_nhds_unique (((hcont.tendsto D₂).comp hD₂).congr fun n => hDeq n)
      tendsto_const_nhds
  obtain ⟨c', hc's, heqc', hjet₂, hG⟩ := exists_monopole_of_slice hend hs hu hc hlim hcs hη hsob
    hE hQ (hf N) (heqf N) (hD N) (ae_function_eq_zero_of_tendsto hjet hD₂) hDeq₂
  set G := D N + D₂ with hGdef
  obtain ⟨Cr, hCr, hCrb⟩ := exists_norm_le_of_regular hend hs hu hc hlim hE hQ hreg hc's
    heqc' hG
  obtain ⟨ε₁, Cp', hε₁, hCp', hnear'⟩ :=
    exists_norm_le_gaugeImage_near hc hend hs hlim hE hqm hvol hQ G
  obtain ⟨ε', L', hε', hL', hslice'⟩ := exists_sliceSequence hend hs hu hc hlim hcs heqc hsob hQ hE
    hvol hCp' (norm_nonneg G)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hD₂ (min ε' (1 / (Cr * ‖Q‖ * L' + 1)))
    (lt_min hε' (by positivity))
  have hK' : ∀ n, ‖D' (K + n) - D₂‖ < ε' ∧ ‖D' (K + n) - D₂‖ * (Cr * ‖Q‖ * L' + 1) < 1 :=
    fun n => by
    have h := hK (K + n) le_self_add
    rw [dist_eq_norm, lt_min_iff] at h
    exact ⟨h.1, (lt_div_iff₀ (by positivity)).1 h.2⟩
  obtain ⟨g', D'', hg', -, hconj', hjet', hDeq', hDle, -⟩ := hslice' c' hc's heqc' G hG le_rfl
    (hnear' G (by simpa using hε₁)) (fun n => g (K + n)) (fun n => hg _) (fun n => heqg _)
    (fun n => D' (K + n) - D₂) (fun n => jet_sub_of_sub (hf N) (hg _) hc's (hjet _) hjet₂)
    (fun n => (hK' n).1)
  have hzero : ∀ n, D'' n = 0 := fun n =>
    eq_zero_of_quadratic (T := fun J => boundedLinearization he u c hc J + Q G J) hCr hCrb
      (hDeq' n) (lt_of_le_of_lt (by
        calc Cr * ‖Q‖ * ‖D'' n‖ ≤ Cr * ‖Q‖ * (L' * ‖D' (K + n) - D₂‖) :=
              mul_le_mul_of_nonneg_left (hDle n) (by positivity)
          _ ≤ ‖D' (K + n) - D₂‖ * (Cr * ‖Q‖ * L' + 1) := by
              linarith [norm_nonneg (D' (K + n) - D₂)]) (hK' n).2)
  have hval : ∀ n, g' n = c' := fun n => by
    refine Measure.eq_of_ae_eq (μ := frameVolume e) ?_ (hg' n).continuous hc's.continuous
    filter_upwards [hjet' n, Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)] with x h1 h2
    rw [hzero n, ZeroMemClass.coe_zero, h2, Pi.zero_apply] at h1
    have h3 := congrArg (fun v : V₈ × (Fin 3 → V₈) => tripleToPair v.1) h1
    simp only [Prod.fst_zero, map_zero] at h3
    exact sub_eq_zero.1 h3.symm
  have hto : ∀ n, IsConjugate he (u, f (N + (K + n))) (u, c') := fun n => by
    have h := (hconj (K + n)).trans (hconj' n)
    rwa [hval n] at h
  exact ⟨N + (K + 0), N + (K + 1), by omega, (hto 0).trans (hto 1).symm⟩

end SeibergWitten.Cylinder
