/-
The range of the linearised operator at a monopole of a manifold with a cylindrical end.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.Cokernel
import Canon.Lemmas.SeibergWitten.Cylinder.EndIndex
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeProjection

/-!
# The range at a monopole of a cylindrical end

Let `c` be a smooth monopole tending along a cylindrical end to a constant spinor `s ≠ 0` with
zero gauge field.  The range of its linearised operator and the exact perturbations supported in
one open set span a dense space; compact perturbations of the operator are Fredholm and injective
when they are onto; and the gauge direction of a function of class `L²_1` vanishes only for the
function zero.

## Main results

* `SeibergWitten.Cylinder.eq_zero_of_orthogonal_range_of_orthogonal_exact`: the dense span.
* `SeibergWitten.Cylinder.isFredholm_boundedLinearization_add`: compact perturbations.
* `SeibergWitten.Cylinder.gaugeImage_eq_zero_imp`: gauge directions of functions.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace Topology
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace H] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace M] in
/-- Along the end the spinor stays away from zero. -/
theorem exists_le_norm_spinor (hs : s ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0))) :
    ∃ δ T : ℝ, 0 < δ ∧ ∀ x, T ≤ τ x → δ ≤ ‖(c x).1‖ := by
  have hlt : |s| / 2 < ‖((s : ℍ[ℝ]), (0 : Fin 3 → ℝ)).1‖ := by
    rw [Quaternion.norm_coe, Real.norm_eq_abs]
    linarith [abs_pos.2 hs]
  have h : ∀ᶠ x in comap τ atTop, |s| / 2 ≤ ‖(c x).1‖ :=
    ((continuous_fst.tendsto _).comp hlim).norm.eventually (eventually_ge_nhds hlt)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_comap.1 h)
  exact ⟨|s| / 2, T, by positivity, fun x hx => hT _ hx x rfl⟩

variable (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
  (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))

section Monopole

variable (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
  (heq : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
  [PreconnectedSpace M] {x₀ : M} (hx₀ : (c x₀).1 ≠ 0)

include hend hs hu hlim hcs heq hx₀ in
/-- **The range and the exact perturbations supported in one open set span a dense space.** -/
theorem eq_zero_of_orthogonal_range_of_orthogonal_exact (hE : finrank ℝ E = 3) {U : Set M}
    (hU : IsOpen U) (hUne : U.Nonempty) (w : Lp TripleSpace 2 (frameVolume e))
    (hw : ∀ q, ⟪w, boundedLinearization he u c hc q⟫ = 0)
    (horth : ∀ d : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d → HasCompactSupport d →
      tsupport d ⊆ U → ∫ x, ∑ k, (tripleEquiv.symm (w x) : V₈).2.1 k *
        frameCurl he (fun i y => d y i) k x ∂frameVolume e = 0) :
    w = 0 := by
  obtain ⟨δ, T, hδ, hT⟩ := exists_le_norm_spinor hs hlim
  obtain ⟨B, hB⟩ := hend.exists_bound_frameDeriv
  refine eq_zero_of_orthogonal_range_and_exact he hu hcs hc heq hend.contMDiff hend.isCompact_le hB
    hE hx₀ hδ hT hU hUne w hw fun d hd hdc hdU => ?_
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (horth d hd hdc hdU)
  obtain ⟨v, hv⟩ := tripleEquiv.surjective (w x)
  simp only [← hv, ContinuousLinearEquiv.symm_apply_apply, inner_tripleEquiv 0]
  simp [spinorInner, dotProduct]

include hend hu hcs heq hx₀ in
/-- **The gauge direction of a function of class `L²_1` vanishes only for zero.** -/
theorem gaugeImage_eq_zero_imp (k : ↥(frameSobolevJets ℝ he))
    (hk : gaugeImage he u c hc k = 0) : k = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  set J := jetCompL he functionTriple k
  have hJ0 : boundedLinearization he u c hc J = 0 := hk
  obtain ⟨v, hv, hv2, hvw, hTv⟩ := linearizedValue_eq_zero_of_orthogonal_range he hu hcs hc
    (tripleIncl he J) fun q => by
      rw [← inner_boundedLinearization hend hu hc, hJ0, inner_zero_left]
  obtain ⟨B, hB⟩ := hend.exists_bound_frameDeriv
  have hfun := function_eq_zero_of_linearizedValue_eq_zero he hu hcs heq hend.contMDiff
    hend.isCompact_le hB hx₀ hv hv2 hTv
  have hJ : J = 0 := by
    refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ ?_
    filter_upwards [hvw, coeFn_tripleIncl he J, coeFn_jetCompL he functionTriple k]
      with x h1 h2 h3
    rw [h3] at h2 ⊢
    have h := congrArg (fun z : V₈ => z.2.2) (tripleEquiv.injective (h2.symm.trans h1))
    simp only [hfun x, functionTriple_apply] at h ⊢
    simp [h]
  rw [← jetCompL_jetCompL he (L := functionTriple) (L' := functionPart) (fun v => by simp) k]
  exact (congrArg (jetCompL he functionPart) hJ).trans (map_zero _)

end Monopole

include hend hs hu hlim in
/-- **Compact perturbations of the operator are Fredholm, and injective when they are onto.** -/
theorem isFredholm_boundedLinearization_add
    {K : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hK : IsCompactOperator K) :
    (boundedLinearization he u c hc + K).IsFredholm ∧
      (Function.Surjective (boundedLinearization he u c hc + K) →
        Function.Injective (boundedLinearization he u c hc + K)) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨hF, hi⟩ := isFredholm_boundedLinearization hend hs hu hc hlim
  obtain ⟨hFK, hiK⟩ := FloerAnalysis.isFredholm_add_compact hF hK
  refine ⟨hFK, fun hsurj => ?_⟩
  set L := boundedLinearization he u c hc + K
  have : FiniteDimensional ℝ L.toLinearMap.ker := hFK.finite_ker
  have h0 : L.toLinearMap.index = 0 := hiK.trans hi
  rw [LinearMap.index_of_surjective (f := L.toLinearMap) hsurj, Int.natCast_eq_zero,
    Submodule.finrank_eq_zero] at h0
  exact LinearMap.ker_eq_bot.1 h0

end SeibergWitten.Cylinder

end
