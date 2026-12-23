/-
Perturbations for which a monopole near a given one is degenerate.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.Quadratic
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.ChartEquation
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Transfer

/-!
# Degenerate monopoles near a given one

Fix a monopole `c` of a manifold with a cylindrical end for one of linearly parametrised exact
perturbations supported in a compact set, which together meet every obstruction.  If monopoles
near `c` can be moved into its slice, the parameters near the given one for which a monopole near
`c` has a non-zero kernel lie in a closed set without interior.

## Main results

* `SeibergWitten.Cylinder.exists_rotated_kernel`: a kernel element, rotated to a conjugate
  monopole.
* `SeibergWitten.Cylinder.exists_degenerate_parameters_near`: the closed set.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory Module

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

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Two-forms with given components are additive in the components. -/
theorem frameTwoForm_sub (a b : M → Fin 3 → ℝ) :
    frameTwoForm he (fun x k => a x k - b x k) = frameTwoForm he a - frameTwoForm he b := by
  funext x
  simp [frameTwoForm, sub_smul, Finset.sum_sub_distrib]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- A perturbation by a form is one by another and by their difference. -/
theorem eq_add_frameTwoForm_sub (a b : M → Fin 3 → ℝ) :
    η + frameTwoForm he a =
      η + frameTwoForm he b + frameTwoForm he (fun x k => a x k - b x k) := by
  rw [frameTwoForm_sub, add_assoc, add_sub_cancel]

/-- A kernel element of a monopole has no function. -/
theorem function_eq_zero_of_kernel [PreconnectedSpace M] (hend : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hfeq : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    (hfc : MemLp (linearizationField he u f) ∞ (frameVolume e)) {x₀ : M} (hx₀ : (f x₀).1 ≠ 0)
    (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e, linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = 0) :
    ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hJ0 : boundedLinearization he u f hfc J = 0 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_boundedLinearization hfc J, hJ,
      Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2 h3
    rw [h1, h2, h3, map_zero, Pi.zero_apply]
  obtain ⟨v, hv, hv2, hvw, hTv⟩ := linearizedValue_eq_zero_of_orthogonal_range he hu hf hfc
    (tripleIncl he J) fun q => by
      rw [← inner_boundedLinearization hend hu hfc, hJ0, inner_zero_left]
  obtain ⟨B, hB⟩ := hend.exists_bound_frameDeriv
  have hfun := function_eq_zero_of_linearizedValue_eq_zero he hu hf hfeq hend.contMDiff
    hend.isCompact_le hB hx₀ hv hv2 hTv
  filter_upwards [hvw, coeFn_tripleIncl he J] with x h1 h2
  rw [tripleEquiv.injective (h2.symm.trans h1)]
  exact hfun x

/-- **A kernel element, rotated to a conjugate monopole**, is square integrable, is not zero,
has no function and is orthogonal to the values of the operator there. -/
theorem exists_rotated_kernel [PreconnectedSpace M] (hend : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hfeq : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    (hfc : MemLp (linearizationField he u f) ∞ (frameVolume e)) {x₀ : M} (hx₀ : (f x₀).1 ≠ 0)
    {f' : M → C₇} (hconj : IsConjugate he (u, f) (u, f'))
    (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e, linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = 0)
    (hJne : J ≠ 0) :
    ∃ w : Lp TripleSpace 2 (frameVolume e), w ≠ 0 ∧
      (∀ᵐ x ∂frameVolume e, (tripleEquiv.symm (w x) : V₈).2.2 = 0) ∧
      ∀ q : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ q → HasCompactSupport q →
        ∫ x, ⟪w x, tripleEquiv (linearizedValue he u f' q x)⟫ ∂frameVolume e = 0 := by
  obtain ⟨g, hg, hg1, hgc, hf'⟩ := hconj
  set W : M → TripleSpace := fun x =>
    tripleEquiv ((J.1 x).1.1 * g x, (J.1 x).1.2.1, (J.1 x).1.2.2)
  have hJ1 : MemLp (fun x => tripleEquiv (J.1 x).1) 2 (frameVolume e) :=
    ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L
      ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp J.1)
  have hnorm : ∀ x, ‖W x‖ = ‖tripleEquiv (J.1 x).1‖ := fun x => by
    have hq : ‖g x‖ = 1 := by
      have h1 := hg1 x
      rw [normSq_eq_norm_mul_self] at h1
      nlinarith [norm_nonneg (g x)]
    rw [norm_eq_sqrt_real_inner (W x), norm_eq_sqrt_real_inner (tripleEquiv (J.1 x).1),
      inner_tripleEquiv_eq_add, inner_tripleEquiv_eq_add]
    simp [norm_mul, hq]
  have hWm : MemLp W 2 (frameVolume e) := by
    have hm := (Lp.aestronglyMeasurable J.1).fst
    refine hJ1.of_le ?_ (ae_of_all _ fun x => (hnorm x).le)
    exact tripleEquiv.continuous.comp_aestronglyMeasurable
      ((hm.fst.mul hg.continuous.aestronglyMeasurable).prodMk (hm.snd.fst.prodMk hm.snd.snd))
  set w := hWm.toLp W
  have hw : ∀ᵐ x ∂frameVolume e, (tripleEquiv.symm (w x) : V₈).2.2 = 0 := by
    filter_upwards [hWm.coeFn_toLp, function_eq_zero_of_kernel hend hu hf hfeq hfc hx₀ J hJ]
      with x h1 h2
    exact (congrArg (fun z : TripleSpace => (tripleEquiv.symm z : V₈).2.2) h1).trans
      ((congrArg (fun z : V₈ => z.2.2) (tripleEquiv.symm_apply_apply _)).trans h2)
  refine ⟨w, fun hw0 => ?_, hw, fun q hq hqc => ?_⟩
  · refine hJne (frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J ?_)
    filter_upwards [hWm.coeFn_toLp, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2
    have hW0 : W x = 0 := by rw [← h1, show hWm.toLp W = 0 from hw0, h2, Pi.zero_apply]
    have h3 : ‖tripleEquiv (J.1 x).1‖ = 0 := by rw [← hnorm, hW0, norm_zero]
    exact tripleEquiv.map_eq_zero_iff.1 (norm_eq_zero.1 h3)
  · refine Eq.trans (integral_congr_ae ?_)
      (integral_inner_conjugated_kernel_eq_zero hu hg hg1 hgc hf' J hJ hq hqc)
    filter_upwards [hWm.coeFn_toLp] with x h1
    rw [h1]

variable (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {cf : P → M → Fin 3 → ℝ} {bf : P →L[ℝ] Lp TripleSpace 2 (frameVolume e)}

include hc in
/-- **Degenerate monopoles near a given one come from a small set of parameters.** -/
theorem exists_degenerate_parameters_near [SecondCountableTopology M] [PreconnectedSpace M]
    (hE : finrank ℝ E = 3) (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c) {p₀ : P}
    (heq : ∀ x, seibergWittenAt he u (η + frameTwoForm he fun x k =>
        frameCurl he (fun i y => cf p₀ y i) k x) x
      (c x, fun i => frameDeriv e i c x) = 0) {x₀ : M} (hx₀ : (c x₀).1 ≠ 0)
    (hbf : ∀ p, ⇑(bf p) =ᵐ[frameVolume e]
      fun x => tripleEquiv ((0, fun k => -frameCurl he (fun i y => cf p y i) k x, 0) : V₈))
    {U : Set M} (hU : IsOpen U) (hUne : U.Nonempty)
    (hexact : ∀ β : M → Fin 3 → ℝ, MemLp β 2 (frameVolume e) →
      (∀ p, ∫ x, ∑ k, β x k * frameCurl he (fun i y => cf p y i) k x ∂frameVolume e = 0) →
      ∀ d : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d → HasCompactSupport d →
        tsupport d ⊆ U →
        ∫ x, ∑ k, β x k * frameCurl he (fun i y => d y i) k x ∂frameVolume e = 0)
    (hnear : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (p : P) (f : M → C₇)
      (D : ↥(frameSobolevJets V₈ he)), ContMDiff I 𝓘(ℝ, C₇) ∞ f →
      (∀ x, seibergWittenAt he u (η + frameTwoForm he fun x k =>
          frameCurl he (fun i y => cf p y i) k x) x
        (f x, fun i => frameDeriv e i f x) = 0) →
      (∀ᵐ x ∂frameVolume e, (D.1 x).1 = pairToTriple (f x - c x)) → ‖D‖ < δ →
      ∃ (f' : M → C₇) (h : ↥(frameSobolevJets V₈ he)), ContMDiff I 𝓘(ℝ, C₇) ∞ f' ∧
        IsConjugate he (u, f) (u, f') ∧
        (∀ x, seibergWittenAt he u (η + frameTwoForm he fun x k =>
          frameCurl he (fun i y => cf p y i) k x) x
          (f' x, fun i => frameDeriv e i f' x) = 0) ∧ ‖h‖ < ε ∧
        (∀ᵐ x ∂frameVolume e, (h.1 x).1 = pairToTriple (f' x - c x)) ∧
        ∀ᵐ x ∂frameVolume e,
          (linearizationSymbol he u x (c x).1 (c x).2 (h.1 x)).2.2 = 0) :
    ∃ ε > (0 : ℝ), ∃ C : Set P, IsClosed C ∧ interior C = ∅ ∧ ∀ p, ‖p - p₀‖ < ε →
      ∀ (f : M → C₇) (D : ↥(frameSobolevJets V₈ he)), ContMDiff I 𝓘(ℝ, C₇) ∞ f →
      (∀ x, seibergWittenAt he u (η + frameTwoForm he fun x k =>
          frameCurl he (fun i y => cf p y i) k x) x
        (f x, fun i => frameDeriv e i f x) = 0) →
      MemLp (linearizationField he u f) ∞ (frameVolume e) → (∃ x, (f x).1 ≠ 0) →
      (∀ᵐ x ∂frameVolume e, (D.1 x).1 = pairToTriple (f x - c x)) → ‖D‖ < ε →
      (∃ J : ↥(frameSobolevJets V₈ he), J ≠ 0 ∧ ∀ᵐ x ∂frameVolume e,
        linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = 0) → p ∈ C := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨Q, hQ⟩ := exists_chartBilin (he := he) hu hsob
  set T := boundedLinearization he u c hc
  have hT : T.IsFredholm := by
    simpa using (isFredholm_boundedLinearization_add hend hs hu hc hlim
      (K := 0) isCompactOperator_zero).1
  have hdual : ∀ w : Lp TripleSpace 2 (frameVolume e),
      (∀ J, ⟪w, T J⟫ = 0) → (∀ p, ⟪w, bf p⟫ = 0) → w = 0 := fun w hw hwb => by
    refine eq_zero_of_orthogonal_range_of_orthogonal_exact hend hs hu hc hlim hcs heq hx₀ hE hU
      hUne w hw fun d hd hdc hdU => hexact _ ?_ (fun p => ?_) d hd hdc hdU
    · exact ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ ∘L
        ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)) ∘L
        (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).comp_memLp' (Lp.memLp w)
    · have h := hwb p
      rw [L2.inner_def] at h
      refine neg_eq_zero.1 ((integral_neg _).symm.trans (Eq.trans (integral_congr_ae ?_) h))
      filter_upwards [hbf p] with x hx
      obtain ⟨v, hv⟩ := tripleEquiv.surjective (w x)
      rw [hx, ← hv, ContinuousLinearEquiv.symm_apply_apply, inner_tripleEquiv 0]
      simp [spinorInner, dotProduct]
  obtain ⟨ε₁, hε₁, C₁, hC₁, hC₁int, hgood⟩ :=
    ParametrisedTransversality.exists_singular_parameters_quadratic hT Q bf hdual
  obtain ⟨δ, hδ, hslice⟩ := hnear ε₁ hε₁
  refine ⟨min ε₁ δ, lt_min hε₁ hδ, Homeomorph.addRight (-p₀) ⁻¹' C₁,
    hC₁.preimage (Homeomorph.continuous _), ?_, ?_⟩
  · rw [← Homeomorph.preimage_interior, hC₁int, preimage_empty]
  rintro p hp f D hf hfeq hfc ⟨x₁, hx₁⟩ hD hDn ⟨J, hJne, hJ⟩
  obtain ⟨f', h, hf's, hconj, hf'eq, hhn, hval, hgauge⟩ :=
    hslice p f D hf hfeq hD (hDn.trans_le (min_le_right _ _))
  have hzero := chartEquation_eq_zero hc hQ hcs heq (μ := fun x k =>
      frameCurl he (fun i y => cf p y i) k x - frameCurl he (fun i y => cf p₀ y i) k x)
    (κ := bf (p - p₀)) ?_ hf's
    (ae_of_all _ fun x => by rw [← eq_add_frameTwoForm_sub]; exact hf'eq x) hval hgauge
  · show p + -p₀ ∈ C₁
    rw [← sub_eq_add_neg]
    refine hgood h (p - p₀) hhn (hp.trans_le (min_le_left _ _)) hzero fun hsurj => ?_
    obtain ⟨w, hwne, hw, horth⟩ := exists_rotated_kernel hend hu hf hfeq hfc hx₁ hconj J hJ hJne
    obtain ⟨a, ha⟩ := hsurj w
    exact hwne (inner_self_eq_zero.1 ((congrArg (fun z => ⟪w, z⟫) ha).symm.trans
      (inner_chartDerivative_eq_zero hc hQ hend hval hw horth a)))
  · rw [map_sub]
    filter_upwards [Lp.coeFn_sub (bf p) (bf p₀), hbf p, hbf p₀] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, ← map_sub tripleEquiv]
    refine congrArg tripleEquiv (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp
    · funext k
      simp
      ring
    · simp

end SeibergWitten.Cylinder

end
