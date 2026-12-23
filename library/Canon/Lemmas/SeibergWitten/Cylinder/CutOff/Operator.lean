/-
The linearised monopole operator commutes with cutting off up to the derivative of the cut-off.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator
import Canon.Lemmas.Manifold.FrameIdentification.SharedCutoff

/-!
# Cutting off and the linearised operator

Along an identification of framed three-manifolds, cutting triples of class `L²_1` off by a shared
cut-off intertwines the inclusions in `L²` and intertwines the linearised operators up to a
constant times the bound of the derivatives of the cut-off and the distance of the configurations
where it is supported, times the `L²` norm of the triple.  The operators are any ones given by the
pointwise formula.  For glueing apply the results to the inverse identification.

## Main results

* `SeibergWitten.Cylinder.tripleIncl_cut`: cutting off commutes with the inclusions.
* `SeibergWitten.Cylinder.norm_linearization_cut_sub_le`: the commutator.
* `SeibergWitten.Cylinder.norm_tripleIncl_le`: a bound of the inclusion for all frames.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion RealInnerProductSpace
open Set Filter Manifold Quaternion MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I x}
  {j : OpenPartialHomeomorph N M}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}

/-- **The inclusion of `L²_1` in `L²` has one bound for all frames.** -/
theorem norm_tripleIncl_le (J : ↥(frameSobolevJets V₈ he)) :
    ‖tripleIncl he J‖ ≤ ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ‖J‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_tripleIncl he J] with x hx
  rw [hx]
  exact ((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le _) (ContinuousLinearMap.opNorm_nonneg _))

variable [SigmaCompactSpace N]

/-- **Cutting off commutes with the inclusions.** -/
theorem tripleIncl_cut (h : IsSharedCutoff e j δ χ χ') (hj : IsFrameIdentification e' e j)
    (J : ↥(frameSobolevJets V₈ he)) {J' : ↥(frameSobolevJets V₈ he')}
    (hJ' : (J'.1 : N → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e'] fun x =>
      (χ x • (J.1 (j x)).1, fun i => χ x • (J.1 (j x)).2 i + frameDeriv e' i χ x • (J.1 (j x)).1))
    {f : Lp TripleSpace 2 (frameVolume e')}
    (hf : f =ᵐ[frameVolume e'] fun x => χ x • tripleIncl he J (j x)) :
    tripleIncl he' J' = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tripleIncl he' J', hJ', hf, hj.ae_eq_comp (coeFn_tripleIncl he J)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3]
  by_cases hx : x ∈ j.source
  · rw [h4 hx, map_smul]
  · rw [h.eq_zero hx, zero_smul, zero_smul, map_zero]

variable {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I x}

/-- **The linearised operators commute with cutting off** up to the derivative of the cut-off and
the distance of the configurations on its support. -/
theorem norm_linearization_cut_sub_le (h : IsSharedCutoff e j δ χ χ')
    (hj : IsFrameIdentification e' e j)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ∀ x ∈ j.source, direction he' u' x = direction he u (j x)) {c' : N → C₇} {c : M → C₇}
    {η : ℝ} (hη : 0 ≤ η) (hc : ∀ᵐ x ∂frameVolume e', χ x ≠ 0 → ‖c' x - c (j x)‖ ≤ η)
    (J : ↥(frameSobolevJets V₈ he)) {J' : ↥(frameSobolevJets V₈ he')}
    (hJ' : (J'.1 : N → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e'] fun x =>
      (χ x • (J.1 (j x)).1, fun i => χ x • (J.1 (j x)).2 i + frameDeriv e' i χ x • (J.1 (j x)).1))
    {A f : Lp TripleSpace 2 (frameVolume e')} {B : Lp TripleSpace 2 (frameVolume e)}
    (hA : A =ᵐ[frameVolume e']
      fun x => tripleEquiv (linearizationSymbol he' u' x (c' x).1 (c' x).2 (J'.1 x)))
    (hB : B =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c y).1 (c y).2 (J.1 y)))
    (hf : f =ᵐ[frameVolume e'] fun x => χ x • B (j x)) :
    ‖A - f‖ ≤ cutConstant * (δ + η) * ‖tripleIncl he J‖ := by
  set K := cutConstant * (δ + η)
  have hK : 0 ≤ K := mul_nonneg cutConstant_nonneg (add_nonneg h.nonneg hη)
  set P := j.source.indicator (tripleIncl he J ∘ j)
  obtain ⟨hP, hPn⟩ := hj.memLp_indicator_comp (Lp.memLp (tripleIncl he J))
  have hpt : ∀ᵐ x ∂frameVolume e', ‖(A - f : Lp TripleSpace 2 (frameVolume e')) x‖ ≤ K * ‖P x‖ := by
    filter_upwards [Lp.coeFn_sub A f, hA, hf, hJ', hc, hj.ae_eq_comp hB,
      hj.ae_eq_comp (coeFn_tripleIncl he J)] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, h3, h4]
    by_cases hx : x ∈ j.source
    · simp only [P, indicator_of_mem hx, Function.comp_apply, h7 hx]
      rw [h6 hx]
      refine (norm_symbol_cut_le hj hu hdir hx (c' x) (c (j x)) (χ x)
        (fun i => frameDeriv e' i χ x) (J.1 (j x))).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
        cutConstant_nonneg) (norm_nonneg _)
      · exact (pi_norm_le_iff_of_nonneg h.nonneg).2 fun i => h.abs_frameDeriv_left_le hj i x
      · by_cases h0 : χ x = 0
        · simp [h0, hη]
        · exact (mul_le_mul (h.abs_le_left x) (h5 h0) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul η)
    · have h0 : ∀ i, frameDeriv e' i χ x = 0 := fun i =>
        frameDeriv_eq_zero_of_notMem_tsupport e' i fun h' => hx (h.tsupport_subset h')
      have hz : linearizationSymbol he' u' x (c' x).1 (c' x).2
          ((0 : V₈), fun _ => (0 : V₈)) = 0 := by
        have := linearizationSymbol_smul he' u' x (c' x).1 (c' x).2 0
          ((0 : V₈), fun _ => (0 : V₈))
        rwa [zero_smul, zero_smul] at this
      simp only [h.eq_zero hx, h0, zero_smul, add_zero, hz, map_zero, sub_zero, norm_zero]
      positivity
  rw [Lp.norm_def (A - f), Lp.norm_def (tripleIncl he J), ← ENNReal.toReal_ofReal hK,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) ?_
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hpt 2).trans (mul_le_mul_right hPn _)

end SeibergWitten.Cylinder
