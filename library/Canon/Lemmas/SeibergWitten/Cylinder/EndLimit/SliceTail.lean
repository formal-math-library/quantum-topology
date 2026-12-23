/-
The part of an increment in the slice which lives on a neck near the constant solution.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing
import Canon.Lemmas.SeibergWitten.Cylinder.GluedInverse.Neck

/-!
# The tail of an increment in the slice

Let a monopole differ from a configuration `c` by an increment in the slice at `c`, small in
square mean.  Where the direction is parallel and `c` is the constant solution `(s, 0)`, the
increment cut off is bounded by the linearised operator, which only sees the derivative of the
cut-off and the part of degree two.  The spinor being bounded, that part is a small multiple of
the increment cut off and is absorbed.  No constant depends on the manifold or the cut-off.

## Main definitions

* `SeibergWitten.Cylinder.sliceTailFactor`: the factor of the part of degree two.

## Main results

* `SeibergWitten.Cylinder.norm_jetSmul_le_of_slice`: the bound.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module Manifold.SobolevEmbedding
  Manifold.FrameHodge

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The factor by which the part of degree two is smaller than the increment cut off, for a neck
near `(s, 0)` with structure functions at most `N` and the constant `S` of the embedding in
`L⁴`. -/
def sliceTailFactor (s N S : ℝ) : ℝ :=
  2 * residualConstant * ‖pairToTripleSpace‖ * neckConstant s N * S

/-- A function whose square is bounded by a multiple of a square integrable one is in `L⁴`. -/
theorem eLpNorm_four_le_of_sq_le {X W W' : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] [NormedAddCommGroup W'] {f : X → W} {g : X → W'} {A a : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (h : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ A * ‖g x‖)
    (hg : eLpNorm g 2 μ ≤ ENNReal.ofReal a) :
    eLpNorm f 4 μ ≤ ENNReal.ofReal √(A * a) := by
  have h2 : eLpNorm (fun x => ‖f x‖ ^ (2 : ℝ)) 2 μ ≤ ENNReal.ofReal (A * a) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := g) (c := A) ?_ 2).trans ?_
    · filter_upwards [h] with x hx
      rw [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hx
    · rw [ENNReal.ofReal_mul hA]
      exact mul_le_mul' le_rfl hg
  rw [eLpNorm_norm_rpow f two_pos, show (2 : ℝ≥0∞) * ENNReal.ofReal (2 : ℝ) = 4 by
    rw [ENNReal.ofReal_ofNat]; norm_num] at h2
  refine (ENNReal.rpow_le_rpow_iff two_pos).1 (h2.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two, Real.rpow_two,
    Real.sq_sqrt (mul_nonneg hA ha)]

/-- A square integrable function bounded by a product of two functions in `L⁴` and a square
integrable one. -/
theorem norm_le_of_ae_le_mul_add {X W W₁ W₂ W₃ : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] [NormedAddCommGroup W₁] [NormedAddCommGroup W₂] [NormedAddCommGroup W₃]
    {z : Lp W 2 μ} {f : X → W₁} {g : X → W₂} {v : Lp W₃ 2 μ} {a p F G ε : ℝ} (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hF : 0 ≤ F) (hG : 0 ≤ G) (hfm : AEStronglyMeasurable f μ)
    (hgm : AEStronglyMeasurable g μ) (hpt : ∀ᵐ x ∂μ, ‖z x‖ ≤ a * (‖f x‖ * ‖g x‖) + p * ‖v x‖)
    (hf : eLpNorm f 4 μ ≤ ENNReal.ofReal F) (hg : eLpNorm g 4 μ ≤ ENNReal.ofReal G)
    (hv : ‖v‖ ≤ ε) : ‖z‖ ≤ a * (F * G) + p * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hv
  have h4 : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := holderTriple_four
  have hfg : eLpNorm (fun x => ‖f x‖ * ‖g x‖) 2 μ ≤ ENNReal.ofReal (F * G) := by
    refine (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 4) (q := 4) hfm hgm
      (fun a b => ‖a‖ * ‖b‖) 1 (ae_of_all _ fun y => by simp)).trans ?_
    rw [ENNReal.coe_one, one_mul, ENNReal.ofReal_mul hF]
    exact mul_le_mul' hf hg
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (eLpNorm_mono_ae_real hpt).trans ((eLpNorm_add_le
    ((hfm.norm.mul hgm.norm).const_mul _) ((Lp.aestronglyMeasurable v).norm.const_mul _)
      one_le_two).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ((eLpNorm_const_smul_le (c := a) (f := fun x => ‖f x‖ * ‖g x‖)).trans ?_)
    ((eLpNorm_const_smul_le (c := p) (f := fun x => ‖v x‖)).trans ?_)
  · rw [Real.enorm_eq_ofReal ha, ENNReal.ofReal_mul ha]
    exact mul_le_mul' le_rfl hfg
  · rw [Real.enorm_eq_ofReal hp, eLpNorm_norm, ← Lp.enorm_def, ← ofReal_norm,
      ← ENNReal.ofReal_mul hp]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv hp)

/-- Pairs have the norm of their triples. -/
theorem norm_pairToTriple (p : C₇) : ‖pairToTriple p‖ = ‖p‖ := by
  simp [Prod.norm_def]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- Where the configuration is the constant solution the spinor of the increment is bounded, so
it is in `L⁴` by the square mean of the increment. -/
private theorem eLpNorm_four_spinor_le {c : M → C₇} (hc : ContMDiff I 𝓘(ℝ, C₇) ∞ c) {A : Set M}
    {s : ℝ} (hconst : ∀ y ∈ A, c y = ((s : ℍ[ℝ]), 0)) {h : Configuration he} {B ε : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ᵐ x ∂frameVolume e, ‖((smoothJet he hc + h).1 x).1.1‖ ≤ B)
    (hε : ‖jetValue he C₇ h‖ ≤ ε) :
    eLpNorm (A.indicator fun x => (h.1 x).1.1) 4 (frameVolume e) ≤
      ENNReal.ofReal √((B + |s|) * ε) := by
  have hn : 0 ≤ B + |s| := add_nonneg hB0 (abs_nonneg s)
  refine eLpNorm_four_le_of_sq_le (g := jetValue he C₇ h) hn ((norm_nonneg _).trans hε) ?_ ?_
  · filter_upwards [coeFn_jetValue he h, coeFn_smoothJet he hc, hB,
      Lp.coeFn_add (smoothJet he hc).1 h.1] with x h5 h6 h8 h7
    rw [h5]
    by_cases hx : x ∈ A
    · rw [Submodule.coe_add, h7, Pi.add_apply, h6] at h8
      simp only [Prod.fst_add, hconst x hx] at h8
      have hbd : ‖(h.1 x).1.1‖ ≤ B + |s| := by
        refine (le_of_eq (congrArg norm (add_sub_cancel_left (s : ℍ[ℝ]) (h.1 x).1.1).symm)).trans ?_
        exact (norm_sub_le _ _).trans (add_le_add h8 (norm_coe s).le)
      rw [indicator_of_mem hx, pow_two]
      exact mul_le_mul hbd (norm_fst_le _) (norm_nonneg _) hn
    · rw [indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hn (norm_nonneg _)
  · rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hε

/-- **The increment cut off on the neck** is bounded by the derivative of the cut-off and the
square mean of the increment, once the latter is small. -/
theorem norm_jetSmul_le_of_slice
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c : M → C₇} (hc : ContMDiff I 𝓘(ℝ, C₇) ∞ c) {V : Set M} (hV : IsParallelRegion he u V)
    {s N : ℝ} (hN : ∀ x ∈ V, ∀ i j k, |structureFunction he i j k x| ≤ N) (hs : s ≠ 0)
    {ζ : M → ℝ} (hζ : IsBoundedCutoff e ζ) {d : ℝ} (hd : 0 ≤ d)
    (hdζ : ∀ i x, |frameDeriv e i ζ x| ≤ d) (hζV : tsupport ζ ⊆ V)
    (hconst : ∀ y ∈ tsupport ζ, c y = ((s : ℍ[ℝ]), 0) ∧ ∀ i, frameDeriv e i c y = 0)
    (hsol : ∀ y ∈ tsupport ζ, seibergWittenAt he u η y (((s : ℍ[ℝ]), 0), fun _ => 0) = 0)
    {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ ENNReal.ofReal (S * ‖J‖))
    {h : Configuration he} (hslice : IsInSlice he u (smoothJet he hc) h)
    (hmon : IsMonopole he u η (smoothJet he hc + h)) {B ε : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂frameVolume e, ‖((smoothJet he hc + h).1 x).1.1‖ ≤ B)
    (hε : ‖jetValue he C₇ h‖ ≤ ε)
    (hsmall : sliceTailFactor s N S * √((B + |s|) * ε) ≤ 1 / 2)
    {K : ↥(frameSobolevJets V₈ he)}
    (hK : (K.1 : M → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e] fun x => pairJetToTriple (h.1 x)) :
    ‖jetSmul he hζ K‖ ≤ 2 * neckConstant s N * ‖principalCLM‖ * d * ε := by
  have := isFiniteMeasure_frameVolume he
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hF := continuous_linearizationField (he := he) hu hc.continuous
  obtain ⟨b, hb⟩ := (isCompact_range
    ((continuous_norm (E := V₈ →L[ℝ] TripleSpace)).comp hF)).bddAbove
  have hcm : MemLp (linearizationField he u c) ∞ (frameVolume e) :=
    memLp_top_of_bound (f := linearizationField he u c) hF.aestronglyMeasurable b
      (ae_of_all _ fun x => hb ⟨x, rfl⟩)
  set T := boundedLinearization he u c hcm
  set Z := jetSmul he hζ K
  have hZ : Z ∈ supportedJets he (tsupport ζ) := by
    filter_upwards [coeFn_jetSmul he hζ K] with x hx hxK
    rw [hx]
    simp [image_eq_zero_of_notMem_tsupport hxK, frameDeriv_eq_zero_of_notMem_tsupport e _ hxK]
    rfl
  have hbound : ‖Z‖ ≤ neckConstant s N * ‖T Z‖ :=
    norm_le_of_parallel hu (fun J => coeFn_boundedLinearization hcm J) hV
      (isClosed_tsupport ζ).isCompact hζV hN hs zero_le_one (by rw [mul_zero]; positivity) (ae_of_all _ fun x hx => by
        rw [(hconst x hx).1, sub_self, norm_zero]) hZ
  set f : M → ℍ[ℝ] := (tsupport ζ).indicator fun x => (h.1 x).1.1
  set g : M → V₈ := fun x => (Z.1 x).1
  set v := jetValue he C₇ h
  have hfm : AEStronglyMeasurable f (frameVolume e) :=
    (((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.fst ℝ C₇ (Fin 3 → C₇))).comp_memLp' (Lp.memLp h.1)).1.indicator
      (isClosed_tsupport ζ).measurableSet
  have hgm : AEStronglyMeasurable g (frameVolume e) :=
    continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Z.1)
  set a := 2 * residualConstant * ‖pairToTripleSpace‖
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg zero_le_two residualConstant_nonneg)
    (ContinuousLinearMap.opNorm_nonneg _)
  set p := ‖principalCLM‖ * d
  have hp : 0 ≤ p := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hd
  have hpt : ∀ᵐ x ∂frameVolume e, ‖T Z x‖ ≤ a * (‖f x‖ * ‖g x‖) + p * ‖v x‖ := by
    filter_upwards [coeFn_boundedLinearization_jetSmul hcm hζ K,
      coeFn_boundedLinearization hcm K, hK, coeFn_jetSmul he hζ K, coeFn_jetValue he h,
      coeFn_smoothJet he hc, hslice, hmon, Lp.coeFn_add (smoothJet he hc).1 h.1]
      with x h1 h2 h3 h4 h5 h6 hsl hm h7
    by_cases hx : x ∈ tsupport ζ
    swap
    · rw [h1, image_eq_zero_of_notMem_tsupport hx]
      simp only [zero_smul, zero_add, frameDeriv_eq_zero_of_notMem_tsupport e _ hx]
      rw [show ((0 : V₈), fun _ : Fin 3 => (0 : V₈)) = 0 from rfl, map_zero, norm_zero]
      positivity
    rw [h6] at hsl
    rw [Submodule.coe_add, h7, Pi.add_apply, h6, seibergWittenAt_add_quadratic] at hm
    simp only [(hconst x hx).1, (hconst x hx).2] at hsl hm
    rw [hsol x hx, zero_add] at hm
    rw [h1, h2, h3, (hconst x hx).1]
    set Λ := linearizationSymbol he u x ((s : ℍ[ℝ]), (0 : Fin 3 → ℝ)).1
      ((s : ℍ[ℝ]), (0 : Fin 3 → ℝ)).2 (pairJetToTriple (h.1 x))
    have hΛ : tripleEquiv Λ = pairToTripleSpace (tripleToPair Λ) := by
      show tripleEquiv Λ = tripleEquiv (pairToTriple (tripleToPair Λ))
      congr 1
      exact Prod.ext (by simp) (Prod.ext (by simp) (by simpa using hsl))
    have hfx : f x = (h.1 x).1.1 := indicator_of_mem hx _
    have hgx : ‖g x‖ = |ζ x| * ‖(h.1 x).1‖ := by
      show ‖(Z.1 x).1‖ = _
      rw [h4, h3, norm_smul, Real.norm_eq_abs]
      exact congrArg _ (norm_pairToTriple _)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hΛ, eq_neg_of_add_eq_zero_left hm, map_neg, smul_neg, norm_neg, norm_smul,
        Real.norm_eq_abs, hfx, hgx]
      calc |ζ x| * ‖pairToTripleSpace
            (monopoleQuadratic (direction he u x) (h.1 x).1 (h.1 x).1)‖
          ≤ |ζ x| * (‖pairToTripleSpace‖ *
              (2 * residualConstant * (‖(h.1 x).1.1‖ * ‖(h.1 x).1‖))) :=
            mul_le_mul_of_nonneg_left (pairToTripleSpace.le_opNorm_of_le
              (norm_monopoleQuadratic_self_le (norm_direction_le_one he u x) _)) (abs_nonneg _)
        _ = a * (‖(h.1 x).1.1‖ * (|ζ x| * ‖(h.1 x).1‖)) := by simp only [a]; ring
    · refine (principalCLM.le_opNorm _).trans ?_
      rw [h5, mul_assoc]
      refine mul_le_mul_of_nonneg_left (norm_prod_le_iff.2 ⟨by simp; positivity,
        (pi_norm_le_iff_of_nonneg (mul_nonneg hd (norm_nonneg _))).2 fun i => ?_⟩)
        (ContinuousLinearMap.opNorm_nonneg _)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hdζ i x) (norm_pairToTriple _).le (norm_nonneg _) hd
  have hf4 : eLpNorm f 4 (frameVolume e) ≤ ENNReal.ofReal √((B + |s|) * ε) :=
    eLpNorm_four_spinor_le hc (fun y hy => (hconst y hy).1) hB0 hB hε
  have hT : ‖T Z‖ ≤ a * (√((B + |s|) * ε) * (S * ‖Z‖)) + p * ε :=
    norm_le_of_ae_le_mul_add ha hp (Real.sqrt_nonneg _) (mul_nonneg hS0 (norm_nonneg Z)) hfm hgm
      hpt hf4 (hS Z) hε
  have hmul := hbound.trans (mul_le_mul_of_nonneg_left hT (neckConstant_nonneg s N))
  have habs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg Z)
  simp only [sliceTailFactor] at habs
  simp only [a, p] at hmul
  linarith

end SeibergWitten.Cylinder

end
