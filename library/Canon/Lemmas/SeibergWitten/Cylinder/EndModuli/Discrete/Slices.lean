/-
Slices of a sequence of monopoles at a fixed monopole.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ExactSlice
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeInjective
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeFixedPoint
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.SliceMonopole

/-!
# Slices of sequences

Let the gauge part at a monopole `b` be bounded below.  Monopoles near `b` are conjugate to
monopoles whose differences from `b` solve exactly the equation expanded at `b` with the gauge
condition.  Bounded solutions of this equation are bounded by their square means, linearly in
their differences, so the differences of the slices depend Lipschitz on those of the monopoles.

## Main results

* `SeibergWitten.Cylinder.exists_norm_sub_le_of_equation`: bounded solutions, linearly.
* `SeibergWitten.Cylinder.exists_sliceSequence`: the slices of a sequence.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

attribute [local instance] SeibergWitten.fact_one_le_four

section Abstract

variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **Bounded solutions of a quadratic equation, linearly**: with the estimate at the base and an
interpolating norm, two bounded solutions differ no more than in the weak norm. -/
theorem exists_norm_sub_le_of_equation {T : X →L[ℝ] Y} {ι : X →L[ℝ] Z} {T₄ : X →L[ℝ] W}
    {Q : X →L[ℝ] X →L[ℝ] Y} {A C m : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hQ : ∀ b x, ‖Q b x‖ ≤ A * ‖T₄ b‖ * ‖T₄ x‖)
    (hT₄ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T₄ x‖ ≤ ε * ‖x‖ + C * ‖ι x‖)
    (hest : ∀ b, ‖T₄ b‖ ≤ m → ∀ x, ‖x‖ ≤ C * (‖T x + Q b x‖ + ‖ι x‖)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ b, ‖T₄ b‖ ≤ m → ∀ D D', ‖D‖ ≤ R → ‖D'‖ ≤ R →
      T D + Q b D + (1 / 2 : ℝ) • Q D D = 0 → T D' + Q b D' + (1 / 2 : ℝ) • Q D' D' = 0 →
        ‖D - D'‖ ≤ C' * ‖ι (D - D')‖ := by
  set r := A * (‖T₄‖ * R) with hr
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨Cε, hCε, hε⟩ := hT₄ (1 / (2 * (C * r + 1))) (by positivity)
  refine ⟨2 * C * (r * Cε + 1), by positivity, fun b hb D D' hD hD' h h' => ?_⟩
  have hsplit : T (D - D') + Q b (D - D') =
      (-(1 / 2 : ℝ)) • (Q D (D - D') + Q (D - D') D') := by
    have e1 : T D + Q b D = (-(1 / 2 : ℝ)) • Q D D := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
    have e2 : T D' + Q b D' = (-(1 / 2 : ℝ)) • Q D' D' := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h'
    calc T (D - D') + Q b (D - D') = (T D + Q b D) - (T D' + Q b D') := by
          simp only [map_sub]; abel
      _ = (-(1 / 2 : ℝ)) • (Q D D - Q D' D') := by rw [e1, e2, smul_sub]
      _ = _ := by simp only [map_sub, _root_.sub_apply, sub_add_sub_cancel]
  have hn : ‖T (D - D') + Q b (D - D')‖ ≤ r * ‖T₄ (D - D')‖ := by
    rw [hsplit, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 : ‖Q D (D - D')‖ ≤ r * ‖T₄ (D - D')‖ := (hQ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T₄.le_opNorm_of_le hD) hA) (norm_nonneg _))
    have h2 : ‖Q (D - D') D'‖ ≤ r * ‖T₄ (D - D')‖ := (hQ _ _).trans (by
      rw [hr, mul_right_comm A]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (T₄.le_opNorm_of_le hD') hA)
        (norm_nonneg _))
    linarith [norm_add_le (Q D (D - D')) (Q (D - D') D')]
  have h0 := (hest b hb (D - D')).trans
    (mul_le_mul_of_nonneg_left (add_le_add hn le_rfl) hC)
  have h3 : C * r * (1 / (2 * (C * r + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left (hε (D - D')) (mul_nonneg hC hr0),
    mul_le_mul_of_nonneg_right h3 (norm_nonneg (D - D')), norm_nonneg (ι (D - D'))]

/-- A bounded solution is bounded by its weak norm, and two differ no more than in it. -/
theorem exists_norm_le_of_equation {T : X →L[ℝ] Y} {ι : X →L[ℝ] Z} {T₄ : X →L[ℝ] W}
    {Q : X →L[ℝ] X →L[ℝ] Y} {A C m : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hQ : ∀ b x, ‖Q b x‖ ≤ A * ‖T₄ b‖ * ‖T₄ x‖)
    (hT₄ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T₄ x‖ ≤ ε * ‖x‖ + C * ‖ι x‖)
    (hest : ∀ b, ‖T₄ b‖ ≤ m → ∀ x, ‖x‖ ≤ C * (‖T x + Q b x‖ + ‖ι x‖)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ b, ‖T₄ b‖ ≤ m → ∀ D, ‖D‖ ≤ R →
      T D + Q b D + (1 / 2 : ℝ) • Q D D = 0 → ‖D‖ ≤ C' * ‖ι D‖ ∧ ∀ D', ‖D'‖ ≤ R →
        T D' + Q b D' + (1 / 2 : ℝ) • Q D' D' = 0 → ‖D - D'‖ ≤ C' * ‖ι D - ι D'‖ := by
  obtain ⟨C', hC', h⟩ := exists_norm_sub_le_of_equation hA hC hQ hT₄ hest hR
  refine ⟨C', hC', fun b hb D hD e => ⟨?_, fun D' hD' e' => ?_⟩⟩
  · simpa using h b hb D 0 hD (by simpa using hR) e (by simp)
  · rw [← map_sub]
    exact h b hb D D' hD hD' e e'

end Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {c : M → C₇}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The jets of two differences from one configuration differ by the jet of the difference. -/
theorem jet_sub_of_sub (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c) {g g' : M → C₇}
    (hg : ContMDiff I 𝓘(ℝ, C₇) ∞ g) (hg' : ContMDiff I 𝓘(ℝ, C₇) ∞ g')
    {J J' : ↥(frameSobolevJets V₈ he)}
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x =
      (pairToTriple (g x - c x), fun i => frameDeriv e i (fun y => pairToTriple (g y - c y)) x))
    (hJ' : ∀ᵐ x ∂frameVolume e, J'.1 x =
      (pairToTriple (g' x - c x), fun i => frameDeriv e i (fun y => pairToTriple (g' y - c y)) x)) :
    ∀ᵐ x ∂frameVolume e, (J - J').1 x =
      (pairToTriple (g x - g' x), fun i => frameDeriv e i (fun y => pairToTriple (g y - g' y)) x) := by
  filter_upwards [Lp.coeFn_sub J.1 J'.1, hJ, hJ'] with x h1 h2 h3
  rw [Submodule.coe_sub, h1, Pi.sub_apply, h2, h3]
  refine Prod.ext ?_ (funext fun i => ?_)
  · show pairToTriple (g x - c x) - pairToTriple (g' x - c x) = pairToTriple (g x - g' x)
    rw [← map_sub, sub_sub_sub_cancel_right]
  · show frameDeriv e i (fun y => pairToTriple (g y - c y)) x -
      frameDeriv e i (fun y => pairToTriple (g' y - c y)) x =
        frameDeriv e i (fun y => pairToTriple (g y - g' y)) x
    have hd : frameDeriv e i (fun y => g y - g' y) x + frameDeriv e i (fun y => g' y - c y) x =
        frameDeriv e i (fun y => g y - c y) x := by
      rw [← frameDeriv_fun_add e i ((hg.sub hg').mdifferentiableAt (by simp))
        ((hg'.sub hcs).mdifferentiableAt (by simp))]
      exact congrArg (fun F => frameDeriv e i F x) (funext fun y => sub_add_sub_cancel _ _ _)
    rw [frameDeriv_clm_apply e i pairToTriple ((hg.sub hcs).mdifferentiableAt (by simp)),
      frameDeriv_clm_apply e i pairToTriple ((hg'.sub hcs).mdifferentiableAt (by simp)),
      frameDeriv_clm_apply e i pairToTriple ((hg.sub hg').mdifferentiableAt (by simp)),
      ← map_sub, ← hd, add_sub_cancel_right]

/-- The bound of the values of jets in `L⁴` by a map to `L⁴`. -/
theorem eLpNorm_four_le_opNorm {T₄ : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp V₈ 4 (frameVolume e)}
    (hT₄ : ∀ J, T₄ J =ᵐ[frameVolume e] fun x => (J.1 x).1) (J : ↥(frameSobolevJets V₈ he)) :
    eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤
      ‖T₄‖₊ * ENNReal.ofReal ‖J‖ := by
  rw [← eLpNorm_congr_ae (hT₄ J), ← Lp.enorm_def, ← ofReal_norm (T₄ J),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (T₄.le_opNorm J)

variable [T2Space M] [SigmaCompactSpace M] {τ : M → ℝ} {s : ℝ}
  {Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
    Lp TripleSpace 2 (frameVolume e)}
  (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
  (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
  (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
  (heqc : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0) {S : ℝ≥0}
  (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
    eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
  (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)

omit [T2Space M] [SigmaCompactSpace M] in
include hQ in
/-- The slice equation in `L²` as an equation almost everywhere. -/
theorem ae_equation_of_eq_zero {B D : ↥(frameSobolevJets V₈ he)}
    (h : boundedLinearization he u c hc D + Q B D + (1 / 2 : ℝ) • Q D D = 0) :
    ∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc D x +
      tripleCross he u x (B.1 x).1 (D.1 x).1 +
        (1 / 2 : ℝ) • tripleCross he u x (D.1 x).1 (D.1 x).1 + (0 : TripleSpace) = 0 := by
  filter_upwards [Lp.coeFn_add (boundedLinearization he u c hc D + Q B D) ((1 / 2 : ℝ) • Q D D),
    Lp.coeFn_add (boundedLinearization he u c hc D) (Q B D), Lp.coeFn_smul (1 / 2 : ℝ) (Q D D),
    hQ B D, hQ D D, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x e1 e2 e3 e4 e5 e6
  rw [h, e6] at e1
  simp only [Pi.add_apply, e2, e3, Pi.smul_apply, e4, e5, Pi.zero_apply] at e1
  rw [add_zero]
  exact e1.symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- The increment of a phase at `c + B` is the difference from `b` after moving `f`. -/
theorem ae_eq_phaseShift {f b : M → C₇} {B D₀ : ↥(frameSobolevJets V₈ he)}
    {k : ↥(frameSobolevJets ℝ he)} {Y : Lp TripleSpace 2 (frameVolume e)}
    (hB : ∀ᵐ x ∂frameVolume e, B.1 x = (pairToTriple (b x - c x),
      fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x))
    (hD₀ : ∀ᵐ x ∂frameVolume e, D₀.1 x = (pairToTriple (f x - b x),
      fun i => frameDeriv e i (fun y => pairToTriple (f y - b y)) x))
    (hY : Y =ᵐ[frameVolume e] fun x => tripleEquiv (pairToTriple (gaugeIncrement (direction he u x)
      (c x + tripleToPair (B.1 x).1) (tripleToPair (D₀.1 x).1) (k.1 x).1 (k.1 x).2))) :
    Y =ᵐ[frameVolume e] fun x => tripleEquiv (phaseShift he u f b x (k.1 x)) := by
  filter_upwards [hY, hB, hD₀] with x h1 h2 h3
  rw [h1, h2, h3]
  simp only [phaseShift, gaugeIncrement, pairToTriple_apply, tripleToPair_apply, Prod.fst_sub,
    Prod.snd_sub, Prod.fst_add, add_sub_cancel]

include hend hs hu hc hlim hcs hQ in
/-- An exact slice with a phase is the difference of a conjugate monopole. -/
theorem exists_slice_of_jet (hE : finrank ℝ E = 3)
    {T₄ : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp V₈ 4 (frameVolume e)}
    (hT₄ : ∀ J, T₄ J =ᵐ[frameVolume e] fun x => (J.1 x).1) {b f : M → C₇}
    (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b) {B D : ↥(frameSobolevJets V₈ he)}
    (hB : ∀ᵐ x ∂frameVolume e, B.1 x = (pairToTriple (b x - c x),
      fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x))
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (heqf : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    {k : ↥(frameSobolevJets ℝ he)} {Y : Lp TripleSpace 2 (frameVolume e)}
    (hY : Y =ᵐ[frameVolume e] fun x => tripleEquiv (phaseShift he u f b x (k.1 x)))
    (hDY : tripleIncl he D = Y)
    (hDeq : boundedLinearization he u c hc D + Q B D + (1 / 2 : ℝ) • Q D D = 0) :
    ∃ g : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ g ∧ IsConjugate he (u, f) (u, g) ∧
      (∀ x, seibergWittenAt he u η x (g x, fun i => frameDeriv e i g x) = 0) ∧
      ∀ᵐ x ∂frameVolume e, D.1 x =
        (pairToTriple (g x - b x), fun i => frameDeriv e i (fun y => pairToTriple (g y - b y)) x) := by
  have hD : ∀ᵐ x ∂frameVolume e, (D.1 x).1 = phaseShift he u f b x (k.1 x) := by
    filter_upwards [coeFn_tripleIncl he D, hY] with x e1 e2
    rw [hDY] at e1
    exact tripleEquiv.injective (e1.symm.trans e2)
  obtain ⟨-, g, -, -, hg, hconj, heqg, hjet⟩ := exists_sliceMonopole_of_equation hu hE hend hs
    hc hlim (eLpNorm_four_le_opNorm hT₄) hcs hf heqf hb B
    (hB.mono fun x hx => congrArg Prod.fst hx) k D hD (contMDiff_const (c := (0 : TripleSpace)))
    (ae_equation_of_eq_zero hc hQ hDeq)
  exact ⟨g, hg, hconj, heqg, hjet⟩

-- the statement quantifies over sequences of jets: elaborating it is expensive
set_option maxHeartbeats 1000000 in
include hend hs hu hc hlim hcs heqc hsob hQ in
/-- **Slices of a sequence.**  Monopoles near `b`, where the gauge part is bounded below, are
conjugate to monopoles whose differences from `b` solve the slice equation there; these depend
Lipschitz on the differences given, with one constant. -/
theorem exists_sliceSequence (hE : finrank ℝ E = 3) [PreconnectedSpace M]
    (hvol : frameVolume e univ = ⊤) {Cp : ℝ} (hCp : 0 ≤ Cp) {m : ℝ} (hm : 0 ≤ m) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 ≤ L ∧ ∀ (b : M → C₇), ContMDiff I 𝓘(ℝ, C₇) ∞ b →
      (∀ x, seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x) = 0) →
      ∀ B : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e, B.1 x = (pairToTriple (b x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x)) → ‖B‖ ≤ m →
      (∀ h, ‖h‖ ≤ Cp * ‖(gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) h‖) →
      ∀ f : ℕ → M → C₇, (∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (f n)) →
      (∀ n x, seibergWittenAt he u η x (f n x, fun i => frameDeriv e i (f n) x) = 0) →
      ∀ D₀ : ℕ → ↥(frameSobolevJets V₈ he), (∀ n, ∀ᵐ x ∂frameVolume e, (D₀ n).1 x =
        (pairToTriple (f n x - b x), fun i => frameDeriv e i (fun y => pairToTriple (f n y - b y)) x)) →
      (∀ n, ‖D₀ n‖ < ε) →
      ∃ (g : ℕ → M → C₇) (D : ℕ → ↥(frameSobolevJets V₈ he)),
        (∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (g n)) ∧
        (∀ n x, seibergWittenAt he u η x (g n x, fun i => frameDeriv e i (g n) x) = 0) ∧
        (∀ n, IsConjugate he (u, f n) (u, g n)) ∧
        (∀ n, ∀ᵐ x ∂frameVolume e, (D n).1 x =
          (pairToTriple (g n x - b x), fun i => frameDeriv e i (fun y => pairToTriple (g n y - b y)) x)) ∧
        (∀ n, boundedLinearization he u c hc (D n) + Q B (D n) +
          (1 / 2 : ℝ) • Q (D n) (D n) = 0) ∧
        (∀ n, ‖D n‖ ≤ L * ‖D₀ n‖) ∧ ∀ i j, ‖D i - D j‖ ≤ L * ‖D₀ i - D₀ j‖ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hqm := aestronglyMeasurable_tripleCross (he := he) hu
  obtain ⟨C, hC, hCb⟩ := exists_norm_le_gaugeImage hc hend hs hlim
    fun k hk => eq_zero_of_gaugeImage_eq_zero hvol hk
  obtain ⟨K₀, -, hK₀⟩ := hend.exists_norm_le_of_tendsto (g := fun x => (c x).1)
    (continuous_fst.comp hcs.continuous) ((continuous_fst.tendsto _).comp hlim)
  obtain ⟨ε, L₁, ρ, hε, hL₁, hρ, hphase⟩ :=
    exists_gaugePhase hu hc hQ hcs.continuous hK₀ hsob hCp hm
  obtain ⟨L₂, hL₂, hslice⟩ := exists_exactSlice hend hs hu hc hlim hcs hqm hQ heqc
    hsob hC hCb (max (max m ε) (max ρ (L₁ * ε)))
  obtain ⟨T₄, hT₄, hT₄ε⟩ := exists_valueFour hsob
  obtain ⟨A₀, hA₀, hA₀b⟩ := exists_norm_tripleCross_le he u
  have hQn : ∀ J K, ‖Q J K‖ ≤ A₀ * ‖T₄ J‖ * ‖T₄ K‖ :=
    norm_endBilinLp_le T₄ hA₀ hA₀b fun J K => (hQ J K).trans (by
      filter_upwards [hT₄ J, hT₄ K] with x h1 h2
      rw [h1, h2])
  obtain ⟨C₂, hC₂, hest⟩ := exists_norm_le_perturbed hc hend hs hlim hT₄ε hA₀ hQn
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg T₄) hm)
  obtain ⟨C₃, hC₃, hdiff⟩ := exists_norm_le_of_equation (T := boundedLinearization he u c hc)
    (ι := tripleIncl he) hA₀ hC₂ hQn hT₄ε hest hL₂
  refine ⟨ε, C₃ * L₁, hε, mul_nonneg hC₃ hL₁.le,
    fun b hb heqb B hB hBm hgauge f hf heqf D₀ hD₀ hsmall => ?_⟩
  obtain ⟨hex₁, hlip⟩ := hphase B hBm hgauge
  choose K Y hKρ hKn hYn hKY horth using fun n => hex₁ (D₀ n) (hsmall n)
  have hY : ∀ n, Y n =ᵐ[frameVolume e]
      fun x => tripleEquiv (phaseShift he u (f n) b x ((K n).1 x)) := fun n =>
    ae_eq_phaseShift hB (hD₀ n) (hKY n)
  have hA : ((0 : Lp TripleSpace 2 (frameVolume e)) : M → TripleSpace) =ᵐ[frameVolume e]
      fun x => tripleEquiv (pairToTriple
        (seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x))) := by
    filter_upwards [Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x hx
    rw [hx, heqb x, map_zero, map_zero]
    rfl
  have hex : ∀ n, ∃ D : ↥(frameSobolevJets V₈ he), tripleIncl he D = Y n ∧
      boundedLinearization he u c hc D + Q B D + (1 / 2 : ℝ) • Q D D = 0 ∧ ‖D‖ ≤ L₂ := fun n => by
    obtain ⟨D, e1, e2, e3⟩ := hslice η (f n) b (hf n) hb (heqf n) B (D₀ n) (K n) (Y n) 0
      hB (hD₀ n) (hY n) (horth n) hA (hBm.trans (le_trans (le_max_left _ _) (le_max_left _ _)))
      ((hsmall n).le.trans (le_trans (le_max_right _ _) (le_max_left _ _)))
      ((hKρ n).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
      ((hYn n).trans (le_trans (mul_le_mul_of_nonneg_left (hsmall n).le hL₁.le)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    exact ⟨D, e1, by rwa [add_zero] at e2, by simpa using e3⟩
  choose D hDY hDeq hDn using hex
  have hmono := fun n => exists_slice_of_jet hend hs hu hc hlim hcs hQ hE hT₄ hb hB (hf n)
    (heqf n) (hY n) (hDY n) (hDeq n)
  choose g hg hconj heqg hjet using hmono
  have hbT : ‖T₄ B‖ ≤ ‖T₄‖ * m := T₄.le_opNorm_of_le hBm
  refine ⟨g, D, hg, heqg, hconj, hjet, hDeq, fun n => ?_, fun i j => ?_⟩
  · refine (hdiff B hbT (D n) (hDn n) (hDeq n)).1.trans ?_
    rw [hDY n, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hYn n) hC₃
  · refine ((hdiff B hbT (D i) (hDn i) (hDeq i)).2 (D j) (hDn j) (hDeq j)).trans ?_
    rw [hDY i, hDY j, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip _ _ _ _ _ _ (hsmall i) (hsmall j) (hKρ i) (hKρ j)
      (hKY i) (hKY j) (horth i) (horth j)).2 hC₃

end SeibergWitten.Cylinder
