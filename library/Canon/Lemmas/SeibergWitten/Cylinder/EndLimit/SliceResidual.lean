/-
An increment in the slice, cut off to the manifold with ends, almost solves the limiting equation.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.SliceWindow
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Regularity

/-!
# Increments in slices seen from the end

Let configurations on an identified part of a closed manifold and of a manifold with an end
correspond, and let a monopole differ from the one on the closed manifold by an increment in the
slice.  The increment cut off to the manifold with the end solves there the gauge fixed equations
with the residual of the configuration as right-hand side, up to the derivative of the cut-off and
what lies where the cut-off is not one.  For growing parts and uniformly small tails the cut-off
increments are therefore bounded in `L²_1` and solve equations with converging right-hand sides.

## Main results

* `SeibergWitten.Cylinder.ae_norm_residual_cut_le`: the pointwise bound.
* `SeibergWitten.Cylinder.exists_tendsto_residual_cut`: the right-hand sides and the bound.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module Manifold.FrameHodge

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A square integrable function bounded by multiples of two others. -/
theorem norm_le_of_ae_le_add {X W W₁ W₂ : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] [NormedAddCommGroup W₁] [NormedAddCommGroup W₂] {z : Lp W 2 μ}
    {F : X → W₁} {G : X → W₂} {α β A A' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ)
    (hpt : ∀ᵐ x ∂μ, ‖z x‖ ≤ α * ‖F x‖ + β * ‖G x‖) (hFA : eLpNorm F 2 μ ≤ ENNReal.ofReal A)
    (hGA : eLpNorm G 2 μ ≤ ENNReal.ofReal A') : ‖z‖ ≤ α * A + β * A' := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (eLpNorm_mono_ae_real hpt).trans
    ((eLpNorm_add_le (hF.norm.const_mul _) (hG.norm.const_mul _) one_le_two).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ((eLpNorm_const_smul_le (c := α) (f := fun x => ‖F x‖)).trans ?_)
    ((eLpNorm_const_smul_le (c := β) (f := fun x => ‖G x‖)).trans ?_)
  · rw [Real.enorm_eq_ofReal hα, eLpNorm_norm, ENNReal.ofReal_mul hα]
    exact mul_le_mul' le_rfl hFA
  · rw [Real.enorm_eq_ofReal hβ, eLpNorm_norm, ENNReal.ofReal_mul hβ]
    exact mul_le_mul' le_rfl hGA

/-- Where the residual vanishes off the part on which the cut-off is one, what is left lives in
the tail. -/
private theorem norm_residual_sub_le {X W W₁ W₂ : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] [NormedAddCommGroup W₁] [NormedAddCommGroup W₂] {z : Lp W 2 μ}
    {g : X → W₁} {g₁ : X → W₂} {r : X → ℝ} {φ : X → ℝ} {a β t ε : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hgm : AEStronglyMeasurable g μ) (hg1m : AEStronglyMeasurable g₁ μ)
    (hpt : ∀ᵐ x ∂μ, ‖z x‖ ≤ |φ x| * (r x + a * ‖g x‖) + β * ‖g x‖)
    (hsplit : ∀ᵐ x ∂μ, φ x = 0 ∨ (|φ x| ≤ 2 ∧ r x = 0 ∧ ‖g x‖ ≤ ‖g₁ x‖))
    (hg1 : eLpNorm g₁ 2 μ ≤ ENNReal.ofReal √t) (hg : eLpNorm g 2 μ ≤ ENNReal.ofReal ε) :
    ‖z‖ ≤ 2 * a * √t + β * ε := by
  refine norm_le_of_ae_le_add (F := g₁) (G := g) (by positivity) hβ (Real.sqrt_nonneg _) hε hg1m
    hgm ?_ hg1 hg
  filter_upwards [hpt, hsplit] with x h1 h2
  refine h1.trans (add_le_add ?_ le_rfl)
  rcases h2 with h2 | ⟨h2, h3, h4⟩
  · rw [h2, abs_zero, zero_mul]
    positivity
  · rw [h3, zero_add]
    calc |φ x| * (a * ‖g x‖) ≤ 2 * (a * ‖g₁ x‖) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left h4 ha) (by positivity) zero_le_two
      _ = _ := (mul_assoc _ _ _).symm

/-- A field of bilinear maps at a function twice, dominated by a square integrable one. -/
theorem memLp_bilinField_self {X V W W₁ : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W₁] {q : X → V →L[ℝ] V →L[ℝ] W} {v : X → V} {g : X → W₁} {a : ℝ}
    (hq : AEStronglyMeasurable q μ) (hv : AEStronglyMeasurable v μ) (hg : MemLp g 2 μ)
    (h : ∀ᵐ x ∂μ, ‖q x (v x) (v x)‖ ≤ a * ‖g x‖) : MemLp (fun x => q x (v x) (v x)) 2 μ := by
  have hcont : Continuous fun p : (V →L[ℝ] V →L[ℝ] W) × V => p.1 p.2 p.2 :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  exact hg.of_le_mul (c := a) (hcont.comp_aestronglyMeasurable (hq.prodMk hv)) h

/-- The square mean over a set as a norm. -/
theorem eLpNorm_indicator_le_sqrt {X W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] (f : Lp W 2 μ) {T : Set X} (hT : MeasurableSet T) {a : ℝ}
    (h : ∫ x in T, ‖f x‖ ^ 2 ∂μ ≤ a) : eLpNorm (T.indicator f) 2 μ ≤ ENNReal.ofReal √a := by
  have hm : MemLp (T.indicator f) 2 μ := (Lp.memLp f).indicator hT
  rw [← eLpNorm_congr_ae hm.coeFn_toLp, ← Lp.enorm_def, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  rw [norm_sq_lp]
  refine le_of_eq_of_le ?_ h
  rw [← integral_indicator hT]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]
  by_cases hxT : x ∈ T
  · rw [indicator_of_mem hxT, indicator_of_mem hxT]
  · rw [indicator_of_notMem hxT, indicator_of_notMem hxT, norm_zero, zero_pow two_ne_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {e' : Fin 3 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {u' : (x : N) → TangentSpace I x} {η' : (x : N) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {c' : N → C₇}

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [T2Space N] in
/-- The square mean over a set, carried along an identification. -/
theorem memLp_indicator_comp_of_setIntegral_le {e : Fin 3 → (x : M) → TangentSpace I x}
    {j : OpenPartialHomeomorph N M}
    (hj : IsFrameIdentification e' e j) {W : Type*} [NormedAddCommGroup W]
    (f : Lp W 2 (frameVolume e)) {T : Set M} (hT : MeasurableSet T) {a : ℝ}
    (h : ∫ y in T, ‖f y‖ ^ 2 ∂frameVolume e ≤ a) :
    MemLp (j.source.indicator (T.indicator f ∘ j)) 2 (frameVolume e') ∧
      eLpNorm (j.source.indicator (T.indicator f ∘ j)) 2 (frameVolume e') ≤
        ENNReal.ofReal √a := by
  have hf : MemLp (T.indicator (f : M → W)) 2 (frameVolume e) := (Lp.memLp f).indicator hT
  obtain ⟨h1, h2⟩ := hj.memLp_indicator_comp (F := T.indicator (f : M → W)) hf
  exact ⟨h1, h2.trans (eLpNorm_indicator_le_sqrt f hT h)⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [BorelSpace N] [BoundarylessManifold I N]
  [T2Space N] [SigmaCompactSpace N] in
/-- The bound at a point of the source, for an increment `W` in the slice at `J₀` which makes it a
solution. -/
private theorem residual_at {e : Fin 3 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {j : OpenPartialHomeomorph N M} {δ : ℝ}
    {χ : N → ℝ} {χ' : M → ℝ} {S : Set N}
    (hG : IsGlueing he he' u u' η η' j δ χ χ' S) {x : N} (hx : x ∈ j.source)
    (J₀ W : C₇ × (Fin 3 → C₇))
    (hslice : (linearizationSymbol he u (j x) J₀.1.1 J₀.1.2 (pairJetToTriple W)).2.2 = 0)
    (hsol : seibergWittenAt he u η (j x) (J₀ + W) = 0) {K : ℝ} (hK : ‖W.1.1‖ ≤ K) :
    ‖endQuadratic (direction he' u' x) (pairToTriple (χ x • W.1)) (pairToTriple (χ x • W.1))‖ ≤
        2 * residualConstant * ‖pairToTripleSpace‖ * K * ‖W.1‖ ∧
      ‖tripleEquiv (linearizationSymbol he' u' x J₀.1.1 J₀.1.2 (pairJetToTriple
            (χ x • W.1, fun i => χ x • W.2 i + frameDeriv e' i χ x • W.1))) +
          endQuadratic (direction he' u' x) (pairToTriple (χ x • W.1)) (pairToTriple (χ x • W.1)) +
          pairToTripleSpace (seibergWittenAt he' u' η' x J₀)‖ ≤
        |1 - χ x| * (‖pairToTripleSpace (seibergWittenAt he' u' η' x J₀)‖ +
          2 * residualConstant * ‖pairToTripleSpace‖ * K * ‖W.1‖) +
        cutConstant * δ * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖W.1‖ := by
  have hj := hG.identification
  have hcut := hG.cutoff
  have ha : 0 ≤ 2 * residualConstant * ‖pairToTripleSpace‖ :=
    mul_nonneg (mul_nonneg zero_le_two residualConstant_nonneg)
      (ContinuousLinearMap.opNorm_nonneg _)
  rw [seibergWittenAt_add_quadratic, ← seibergWittenAt_of_identification hj hG.field
    hG.direction_eq hx (hG.perturbation_eq x hx) J₀, ← hG.direction_eq x hx] at hsol
  rw [← linearizationSymbol_of_identification (he' := he') hj hG.field hG.direction_eq hx]
    at hsol hslice
  generalize hR : seibergWittenAt he' u' η' x J₀ = R at hsol ⊢
  generalize hn : direction he' u' x = n at hsol ⊢
  have hn1 : ‖n‖ ≤ 1 := hn ▸ norm_direction_le_one he' u' x
  have hΛ : tripleEquiv (linearizationSymbol he' u' x J₀.1.1 J₀.1.2 (pairJetToTriple W)) =
      -pairToTripleSpace R - pairToTripleSpace (monopoleQuadratic n W.1 W.1) := by
    generalize linearizationSymbol he' u' x J₀.1.1 J₀.1.2 (pairJetToTriple W) = Λ at hsol hslice ⊢
    have h0 : tripleEquiv Λ = pairToTripleSpace (tripleToPair Λ) := by
      show tripleEquiv Λ = tripleEquiv (pairToTriple (tripleToPair Λ))
      congr 1
      exact Prod.ext (by simp) (Prod.ext (by simp) (by simpa using hslice))
    rw [h0, show tripleToPair Λ = -R - monopoleQuadratic n W.1 W.1 by
      linear_combination (norm := module) hsol, map_sub, map_neg]
  have hq : endQuadratic n (pairToTriple (χ x • W.1)) (pairToTriple (χ x • W.1)) =
      (χ x * χ x) • pairToTripleSpace (monopoleQuadratic n W.1 W.1) := by
    rw [endQuadratic_eq, show tripleToPair (pairToTriple (χ x • W.1)) = χ x • W.1 from
      Prod.ext (by simp) (by simp)]
    simp only [map_smul, _root_.smul_apply, smul_smul]
  have hqn : ‖pairToTripleSpace (monopoleQuadratic n W.1 W.1)‖ ≤
      2 * residualConstant * ‖pairToTripleSpace‖ * K * ‖W.1‖ := by
    refine (pairToTripleSpace.le_opNorm_of_le (norm_monopoleQuadratic_self_le hn1 W.1)).trans ?_
    calc ‖pairToTripleSpace‖ * (2 * residualConstant * (‖W.1.1‖ * ‖W.1‖))
        = 2 * residualConstant * ‖pairToTripleSpace‖ * ‖W.1.1‖ * ‖W.1‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK ha) (norm_nonneg _)
  have hχ : |χ x| ≤ 1 := hcut.abs_le_left x
  refine ⟨?_, ?_⟩
  · rw [hq, norm_smul, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hχ (abs_nonneg _) hχ)).trans hqn
  have hcomm := norm_symbol_cut_le (he := he) (he' := he') hj hG.field hG.direction_eq hx J₀.1 J₀.1
    (χ x) (fun i => frameDeriv e' i χ x) (pairJetToTriple W)
  rw [← linearizationSymbol_of_identification (he' := he') hj hG.field hG.direction_eq hx,
    sub_self, norm_zero, mul_zero, add_zero, hΛ] at hcomm
  have hJ : (pairJetToTriple (χ x • W.1, fun i => χ x • W.2 i + frameDeriv e' i χ x • W.1)) =
      ((χ x • (pairJetToTriple W).1, fun i => χ x • (pairJetToTriple W).2 i +
        frameDeriv e' i χ x • (pairJetToTriple W).1) : V₈ × (Fin 3 → V₈)) := by
    refine Prod.ext (map_smul pairToTriple _ _) (funext fun i => ?_)
    show pairToTriple (χ x • W.2 i + frameDeriv e' i χ x • W.1) = _
    rw [map_add, map_smul, map_smul]
    rfl
  rw [hq, hJ]
  generalize tripleEquiv (linearizationSymbol he' u' x J₀.1.1 J₀.1.2
    (χ x • (pairJetToTriple W).1, fun i => χ x • (pairJetToTriple W).2 i +
      frameDeriv e' i χ x • (pairJetToTriple W).1)) = A at hcomm ⊢
  generalize pairToTripleSpace (monopoleQuadratic n W.1 W.1) = q at hcomm hqn ⊢
  generalize pairToTripleSpace R = r at hcomm ⊢
  have hC : ‖A - χ x • (-r - q)‖ ≤
      cutConstant * δ * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖W.1‖ := by
    refine hcomm.trans ?_
    rw [mul_assoc (cutConstant * δ)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hcut.nonneg).2
      fun i => hcut.abs_frameDeriv_left_le hj i x) cutConstant_nonneg) ?_ (norm_nonneg _)
      (mul_nonneg cutConstant_nonneg hcut.nonneg)
    exact ((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans (le_of_eq (by
      rw [show (pairJetToTriple W).1 = pairToTriple W.1 from rfl, norm_pairToTriple]))
  have hχ2 : |χ x * χ x - χ x| ≤ |1 - χ x| := by
    rw [show χ x * χ x - χ x = -(χ x * (1 - χ x)) by ring, abs_neg, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hχ
  calc ‖A + (χ x * χ x) • q + r‖
      = ‖((1 - χ x) • r + (χ x * χ x - χ x) • q) + (A - χ x • (-r - q))‖ :=
        congrArg norm (by module)
    _ ≤ _ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hC)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
        exact add_le_add le_rfl (mul_le_mul hχ2 hqn (norm_nonneg _) (abs_nonneg _))

omit [T2Space N] in
/-- **The cut-off increment almost solves the equation of the end.** -/
theorem ae_norm_residual_cut_le {e : Fin 3 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {j : OpenPartialHomeomorph N M} {δ : ℝ}
    {χ : N → ℝ} {χ' : M → ℝ} {S : Set N}
    (hG : IsGlueing he he' u u' η η' j δ χ χ' S) {c : M → C₇} (hc : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hcc : ∀ x ∈ j.source, c (j x) = c' x) {h : Configuration he}
    (hslice : IsInSlice he u (smoothJet he hc) h)
    (hmon : IsMonopole he u η (smoothJet he hc + h)) {B b : ℝ}
    (hB : ∀ᵐ x ∂frameVolume e, ‖((smoothJet he hc + h).1 x).1.1‖ ≤ B) (hb : ∀ x, ‖c' x‖ ≤ b)
    (hcm : MemLp (linearizationField he' u' c') ∞ (frameVolume e'))
    {J : ↥(frameSobolevJets V₈ he')}
    (hJ : (J.1 : N → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e'] fun x => pairJetToTriple
      (χ x • (h.1 (j x)).1, fun i => χ x • (h.1 (j x)).2 i + frameDeriv e' i χ x • (h.1 (j x)).1)) :
    ∀ᵐ x ∂frameVolume e',
      ‖endQuadratic (direction he' u' x) (J.1 x).1 (J.1 x).1‖ ≤
          2 * residualConstant * ‖pairToTripleSpace‖ * (B + b) *
            ‖j.source.indicator ((jetValue he C₇ h : M → C₇) ∘ j) x‖ ∧
      ‖(J.1 x).1‖ ≤ ‖j.source.indicator ((jetValue he C₇ h : M → C₇) ∘ j) x‖ ∧
      ‖boundedLinearization he' u' c' hcm J x +
          endQuadratic (direction he' u' x) (J.1 x).1 (J.1 x).1 +
          pairToTripleSpace (seibergWittenAt he' u' η' x (c' x, fun i => frameDeriv e' i c' x))‖ ≤
        |1 - χ x| * (‖pairToTripleSpace (seibergWittenAt he' u' η' x
            (c' x, fun i => frameDeriv e' i c' x))‖ +
          2 * residualConstant * ‖pairToTripleSpace‖ * (B + b) *
            ‖j.source.indicator ((jetValue he C₇ h : M → C₇) ∘ j) x‖) +
        cutConstant * δ * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ *
            ‖j.source.indicator ((jetValue he C₇ h : M → C₇) ∘ j) x‖ := by
  have hj := hG.identification
  have hpts : ∀ᵐ y ∂frameVolume e,
      ((linearizationSymbol he u y (c y).1 (c y).2 (pairJetToTriple (h.1 y))).2.2 = 0 ∧
        seibergWittenAt he u η y ((c y, fun i => frameDeriv e i c y) + h.1 y) = 0) ∧
      (‖(h.1 y).1.1‖ ≤ B + ‖c y‖ ∧ jetValue he C₇ h y = (h.1 y).1) := by
    filter_upwards [coeFn_jetValue he h, coeFn_smoothJet he hc, hslice, hmon, hB,
      Lp.coeFn_add (smoothJet he hc).1 h.1] with y h1 h2 h3 h4 h5 h6
    rw [h2] at h3
    rw [Submodule.coe_add, h6, Pi.add_apply, h2] at h4 h5
    refine ⟨⟨h3, h4⟩, ?_, h1⟩
    calc ‖(h.1 y).1.1‖ = ‖((c y).1 + (h.1 y).1.1) - (c y).1‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖(c y).1 + (h.1 y).1.1‖ + ‖(c y).1‖ := norm_sub_le _ _
      _ ≤ B + ‖c y‖ := add_le_add h5 (norm_fst_le _)
  have hpts' := ae_restrict_of_ae (s := j.target) hpts
  rw [← hj.map_restrict] at hpts'
  filter_upwards [coeFn_boundedLinearization hcm J, hJ,
    (ae_restrict_iff' j.open_source.measurableSet).1 (ae_of_ae_map (hj.aemeasurable _) hpts')]
    with x h1 h2 h3
  rw [h1, h2]
  by_cases hx : x ∈ j.source
  · obtain ⟨⟨hsl, hsol⟩, hψ, hv⟩ := h3 hx
    have hJ₀ : ((c (j x), fun i => frameDeriv e i c (j x)) : C₇ × (Fin 3 → C₇)) =
        (c' x, fun i => frameDeriv e' i c' x) := by
      refine Prod.ext (hcc x hx) (funext fun i => ?_)
      show frameDeriv e i c (j x) = frameDeriv e' i c' x
      rw [← hj.frameDeriv_comp hx i (hc.mdifferentiableAt (by simp))]
      have hev : c ∘ j =ᶠ[𝓝 x] c' :=
        eventually_of_mem (j.open_source.mem_nhds hx) fun z hz => hcc z hz
      exact congrArg (fun L : TangentSpace I x →L[ℝ] C₇ => L (e' i x))
        (hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, C₇)))
    rw [hJ₀] at hsol
    rw [hcc x hx] at hsl hψ
    obtain ⟨r1, r2⟩ := residual_at hG hx (c' x, fun i => frameDeriv e' i c' x) (h.1 (j x)) hsl hsol
      (hψ.trans (add_le_add le_rfl (hb x)))
    rw [indicator_of_mem hx, Function.comp_apply, hv]
    refine ⟨r1, ?_, r2⟩
    show ‖pairToTriple (χ x • (h.1 (j x)).1)‖ ≤ _
    rw [norm_pairToTriple, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hG.cutoff.abs_le_left x)
  · have hd : ∀ i, frameDeriv e' i χ x = 0 := fun i =>
      frameDeriv_eq_zero_of_notMem_tsupport e' i fun h' => hx (hG.cutoff.tsupport_subset h')
    have hz : linearizationSymbol he' u' x (c' x).1 (c' x).2
        ((0 : V₈), fun _ => (0 : V₈)) = 0 := by
      have := linearizationSymbol_smul he' u' x (c' x).1 (c' x).2 0 ((0 : V₈), fun _ => (0 : V₈))
      rwa [zero_smul, zero_smul] at this
    simp only [indicator_of_notMem hx, hG.cutoff.eq_zero hx, hd, zero_smul, add_zero, sub_zero,
      abs_one, one_mul, norm_zero, mul_zero]
    rw [show ((0 : C₇), fun _ : Fin 3 => (0 : C₇)) = 0 from rfl, map_zero]
    simp only [Prod.fst_zero, map_zero, norm_zero, le_refl, true_and]
    rw [show linearizationSymbol he' u' x (c' x).1 (c' x).2 (0 : V₈ × (Fin 3 → V₈)) = 0 from hz,
      map_zero, zero_add, zero_add]

section Family

variable {e : ℕ → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ k, IsLocalFrameOn I E ∞ (e k) univ}
  {u : ℕ → (x : M) → TangentSpace I x}
  {η : ℕ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {j : ℕ → OpenPartialHomeomorph N M} {δ : ℕ → ℝ} {χ : ℕ → N → ℝ} {χ' : ℕ → M → ℝ}
  {S : ℕ → Set N} {τ : N → ℝ}

omit [T2Space N] [SigmaCompactSpace N] in
/-- The part of degree two of jets dominated by a square integrable function is square
integrable. -/
private theorem memLp_endQuadratic_of_le
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I N)) ∧ ∀ x, u' x ≠ 0)
    (K : ↥(frameSobolevJets V₈ he')) {g : N → C₇} {a : ℝ} (hg : MemLp g 2 (frameVolume e'))
    (h : ∀ᵐ x ∂frameVolume e',
      ‖endQuadratic (direction he' u' x) (K.1 x).1 (K.1 x).1‖ ≤ a * ‖g x‖) :
    MemLp (fun x => endQuadratic (direction he' u' x) (K.1 x).1 (K.1 x).1) 2 (frameVolume e') := by
  exact memLp_bilinField_self (q := fun x => endQuadratic (direction he' u' x))
    (v := fun x => (K.1 x).1) (contMDiff_endQuadratic hu').continuous.aestronglyMeasurable
    (continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable K.1)) hg h

/-- **Bounded jets with converging right-hand sides**: the increments cut off to the end. -/
theorem exists_tendsto_residual_cut
    (hG : ∀ k, IsGlueing (he k) he' (u k) u' (η k) η' (j k) (δ k) (χ k) (χ' k) (S k))
    (hδ : Tendsto δ atTop (𝓝 0)) (hend : IsCylindricalEnd he' u' τ)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I N)) ∧ ∀ x, u' x ≠ 0)
    (hη' : ∀ i l, ContMDiff I 𝓘(ℝ) ∞ fun x => η' x ![e' i x, e' l x])
    (hexh : ∀ m : ℝ, ∀ᶠ k in atTop, ∀ x, τ x ≤ m →
      x ∈ (j k).source ∧ χ k x = 1 ∧ ∀ i, frameDeriv e' i (χ k) x = 0)
    {c : ℕ → M → C₇} (hc : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (c k))
    (hcc : ∀ k, ∀ x ∈ (j k).source, c k (j k x) = c' x) (hc' : ContMDiff I 𝓘(ℝ, C₇) ∞ c')
    {R₁ s : ℝ} (hs : s ≠ 0)
    (hflat : ∀ x, R₁ < τ x → c' x = ((s : ℍ[ℝ]), 0) ∧
      seibergWittenAt he' u' η' x (c' x, fun i => frameDeriv e' i c' x) = 0)
    {h : ∀ k, Configuration (he k)}
    (hslice : ∀ k, IsInSlice (he k) (u k) (smoothJet (he k) (hc k)) (h k))
    (hmon : ∀ k, IsMonopole (he k) (u k) (η k) (smoothJet (he k) (hc k) + h k)) {B ε : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ k, ∀ᵐ x ∂frameVolume (e k), ‖((smoothJet (he k) (hc k) + h k).1 x).1.1‖ ≤ B)
    (hε : ∀ k, ‖jetValue (he k) C₇ (h k)‖ ≤ ε)
    (htail : ∀ δ' > 0, ∃ m : ℝ, ∀ᶠ k in atTop,
      ∫ y in tailSet (j k) τ m, ‖(h k).1 y‖ ^ 2 ∂frameVolume (e k) ≤ δ')
    (hcm : MemLp (linearizationField he' u' c') ∞ (frameVolume e'))
    {J : ℕ → ↥(frameSobolevJets V₈ he')}
    (hJ : ∀ k, ((J k).1 : N → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e'] fun x => pairJetToTriple
      (χ k x • ((h k).1 (j k x)).1, fun i => χ k x • ((h k).1 (j k x)).2 i +
        frameDeriv e' i (χ k) x • ((h k).1 (j k x)).1)) :
    ∃ (Y : ℕ → Lp TripleSpace 2 (frameVolume e')) (Y₀ : Lp TripleSpace 2 (frameVolume e')) (R : ℝ),
      Tendsto Y atTop (𝓝 Y₀) ∧ (∀ k, ‖J k‖ ≤ R) ∧ ∀ k, ∀ᵐ x ∂frameVolume e',
        boundedLinearization he' u' c' hcm (J k) x +
          endQuadratic (direction he' u' x) ((J k).1 x).1 ((J k).1 x).1 = Y k x := by
  have := isLocallyFiniteMeasure_frameVolume he'
  have hτ := hend.contMDiff.continuous
  have hlim : Tendsto c' (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop R₁)] with x hx using (hflat x hx).1.symm
  obtain ⟨b, hb0, hb⟩ : ∃ b, 0 ≤ b ∧ ∀ x, ‖c' x‖ ≤ b := by
    obtain ⟨b, hb⟩ := ((hend.isCompact_le R₁).image hc'.continuous.norm).bddAbove
    refine ⟨max b ‖(((s : ℍ[ℝ]), 0) : C₇)‖, le_max_of_le_right (norm_nonneg _), fun x => ?_⟩
    rcases le_or_gt (τ x) R₁ with hx | hx
    · exact (hb (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [(hflat x hx).1]
      exact le_max_right _ _
  have hresm : MemLp (fun x => -pairToTripleSpace
      (seibergWittenAt he' u' η' x (c' x, fun i => frameDeriv e' i c' x))) 2 (frameVolume e') :=
    (pairToTripleSpace.continuous.comp
      (contMDiff_seibergWittenAt_jet hu' hη' hc').continuous).neg.memLp_of_hasCompactSupport
      (HasCompactSupport.intro (hend.isCompact_le R₁) fun x hx => by
        show -pairToTripleSpace (seibergWittenAt he' u' η' x
          (c' x, fun i => frameDeriv e' i c' x)) = 0
        rw [(hflat x (not_le.1 hx)).2, map_zero, neg_zero])
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  obtain ⟨a, ha, hadef⟩ : ∃ a, 0 ≤ a ∧ a = 2 * residualConstant * ‖pairToTripleSpace‖ * (B + b) :=
    ⟨_, mul_nonneg (mul_nonneg (mul_nonneg zero_le_two residualConstant_nonneg)
      (ContinuousLinearMap.opNorm_nonneg _)) (add_nonneg hB0 hb0), rfl⟩
  have hgm : ∀ k,
      MemLp ((j k).source.indicator ((jetValue (he k) C₇ (h k) : M → C₇) ∘ j k)) 2
        (frameVolume e') ∧
      eLpNorm ((j k).source.indicator ((jetValue (he k) C₇ (h k) : M → C₇) ∘ j k)) 2
        (frameVolume e') ≤ ENNReal.ofReal ε := fun k => by
    obtain ⟨h1, h2⟩ := (hG k).identification.memLp_indicator_comp
      (Lp.memLp (jetValue (he k) C₇ (h k)))
    refine ⟨h1, h2.trans ?_⟩
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hε k)
  have hpt := fun k => ae_norm_residual_cut_le (hG k) (hc k) (hcc k) (hslice k) (hmon k)
    (hB k) hb hcm (hJ k)
  simp only [← hadef] at hpt
  have hqm : ∀ k, MemLp (fun x => endQuadratic (direction he' u' x) ((J k).1 x).1 ((J k).1 x).1)
      2 (frameVolume e') := fun k =>
    memLp_endQuadratic_of_le hu' (J k) (hgm k).1 ((hpt k).mono fun x hx => hx.1)
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ → Lp TripleSpace 2 (frameVolume e'), ∀ k,
      Y k = boundedLinearization he' u' c' hcm (J k) + (hqm k).toLp _ := ⟨_, fun _ => rfl⟩
  have hYae : ∀ k, ∀ᵐ x ∂frameVolume e', boundedLinearization he' u' c' hcm (J k) x +
      endQuadratic (direction he' u' x) ((J k).1 x).1 ((J k).1 x).1 = Y k x := fun k => by
    rw [hYdef]
    filter_upwards [Lp.coeFn_add (boundedLinearization he' u' c' hcm (J k)) ((hqm k).toLp _),
      (hqm k).coeFn_toLp] with x h1 h2
    rw [h1, Pi.add_apply, h2]
  have hY : Tendsto Y atTop (𝓝 (hresm.toLp _)) := by
    refine Metric.tendsto_nhds.2 fun γ hγ => ?_
    obtain ⟨m, hm⟩ := htail ((γ / (4 * (a + 1))) ^ 2) (by positivity)
    have hd : Tendsto (fun k => cutConstant * δ k * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ε)
        atTop (𝓝 0) := by
      simpa using ((hδ.const_mul cutConstant).mul_const _).mul_const ε
    filter_upwards [hm, hexh (max m R₁), hd.eventually (gt_mem_nhds (half_pos hγ))]
      with k hk hex hdk
    obtain ⟨hg1, hg1n⟩ := memLp_indicator_comp_of_setIntegral_le
      (hG k).identification (W := C₇ × (Fin 3 → C₇)) (h k).1 (measurableSet_tailSet (j k) hτ m) hk
    have hp : ∀ᵐ x ∂frameVolume e', ‖(Y k - hresm.toLp _ : Lp TripleSpace 2 (frameVolume e')) x‖ ≤
        |1 - χ k x| * (‖pairToTripleSpace (seibergWittenAt he' u' η' x
            (c' x, fun i => frameDeriv e' i c' x))‖ +
          a * ‖(j k).source.indicator ((jetValue (he k) C₇ (h k) : M → C₇) ∘ j k) x‖) +
        cutConstant * δ k * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ *
          ‖(j k).source.indicator ((jetValue (he k) C₇ (h k) : M → C₇) ∘ j k) x‖ := by
      filter_upwards [hpt k, Lp.coeFn_sub (Y k) (hresm.toLp _), hresm.coeFn_toLp, hYae k]
        with x hx h1 h2 h3
      rw [h1, Pi.sub_apply, ← h3, h2, sub_neg_eq_add]
      exact hx.2.2
    have hs' : ∀ᵐ x ∂frameVolume e', 1 - χ k x = 0 ∨ (|1 - χ k x| ≤ 2 ∧
        ‖pairToTripleSpace (seibergWittenAt he' u' η' x
          (c' x, fun i => frameDeriv e' i c' x))‖ = 0 ∧
        ‖(j k).source.indicator ((jetValue (he k) C₇ (h k) : M → C₇) ∘ j k) x‖ ≤
          ‖(j k).source.indicator ((tailSet (j k) τ m).indicator
            ((h k).1 : M → C₇ × (Fin 3 → C₇)) ∘ j k) x‖) := by
      filter_upwards [(hG k).identification.ae_eq_comp (coeFn_jetValue (he k) (h k))] with x h5
      by_cases hlow : τ x ≤ max m R₁
      · exact Or.inl (by rw [(hex x hlow).2.1, sub_self])
      rw [not_le, max_lt_iff] at hlow
      refine Or.inr ⟨(abs_sub _ _).trans (by
        rw [abs_one]; linarith [(hG k).cutoff.abs_le_left x]), by
          rw [(hflat x hlow.2).2, map_zero, norm_zero], ?_⟩
      by_cases hxs : x ∈ (j k).source
      · have hT : j k x ∈ tailSet (j k) τ m := Or.inr ⟨(j k).map_source hxs, by
          simpa [(j k).left_inv hxs] using hlow.1⟩
        rw [indicator_of_mem hxs, indicator_of_mem hxs, Function.comp_apply, Function.comp_apply,
          indicator_of_mem hT, h5 hxs]
        exact norm_fst_le _
      · rw [indicator_of_notMem hxs, indicator_of_notMem hxs, norm_zero]
        exact norm_nonneg _
    have hn := norm_residual_sub_le ha (mul_nonneg (mul_nonneg cutConstant_nonneg
      (hG k).cutoff.nonneg) (ContinuousLinearMap.opNorm_nonneg _)) hε0 (hgm k).1.1 hg1.1 hp hs'
      hg1n (hgm k).2
    rw [Real.sqrt_sq (by positivity)] at hn
    rw [dist_eq_norm]
    have h2a : 2 * a * (γ / (4 * (a + 1))) ≤ γ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨θ, hθ, C, -, hC⟩ := exists_norm_le_boundedLinearization hend hs hcm hlim
  obtain ⟨b₁, hb₁⟩ := hY.isCompact_insert_range.isBounded.exists_norm_le
  refine ⟨Y, _, |C| * ((b₁ + a * ε) +
    ‖fieldMulL (frameVolume e') (scalarField θ) (memLp_scalarField hθ)‖ *
      (‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ε)), hY, fun k => ?_, hYae⟩
  have hq : ‖(hqm k).toLp _‖ ≤ a * ε := by
    refine (norm_le_of_ae_le_add (A' := ε) ha le_rfl hε0 hε0 (hgm k).1.1 (hgm k).1.1 ?_ (hgm k).2
      (hgm k).2).trans (by simp)
    filter_upwards [hpt k, (hqm k).coeFn_toLp] with x hx h1
    rw [h1, zero_mul, add_zero]
    exact hx.1
  have hv : ‖tripleIncl he' (J k)‖ ≤ ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ε := by
    refine (norm_le_of_ae_le_add (A' := ε) (norm_nonneg (tripleEquiv : V₈ →L[ℝ] TripleSpace)) le_rfl
      hε0 hε0
      (hgm k).1.1 (hgm k).1.1 ?_ (hgm k).2 (hgm k).2).trans (by simp)
    filter_upwards [hpt k, coeFn_tripleIncl he' (J k)] with x hx h1
    rw [h1, zero_mul, add_zero]
    exact ((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hx.2.1 (ContinuousLinearMap.opNorm_nonneg _))
  refine (hC (J k)).trans (mul_le_mul (le_abs_self C) (add_le_add ?_ ?_)
    (by positivity) (abs_nonneg _))
  · rw [show boundedLinearization he' u' c' hcm (J k) = Y k - (hqm k).toLp _ by
      rw [hYdef, add_sub_cancel_right]]
    exact (norm_sub_le _ _).trans (add_le_add
      (hb₁ _ (mem_insert_of_mem _ (mem_range_self k))) hq)
  · rw [ContinuousLinearMap.comp_apply, tripleIncl_jetSmul_eq_fieldMulL]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hv (ContinuousLinearMap.opNorm_nonneg _))

end Family

end SeibergWitten.Cylinder

end
