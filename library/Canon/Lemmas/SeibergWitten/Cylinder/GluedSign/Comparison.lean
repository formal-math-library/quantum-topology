/-
The linearised operators of a glued manifold compared with those of its pieces.
-/
import Canon.Lemmas.Analysis.LongNeck.GluedLimit
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Splitting
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator

/-!
# Cutting off and glueing as a comparison

Let open sets of a framed three-manifold, closed or with ends, be identified with open sets of
framed pieces, and let an open set of it be the middle of a neck.  Cut-offs whose squares sum to one cut triples off
to the pieces and to the neck, and cut-offs with disjoint supports glue triples of the pieces.
For configurations which are close where the cut-offs of the pieces live, these maps compare the
linearised operators up to the constant times the sum of the bound of the derivatives and the
distance of the configurations.  They commute with multiplications by fields of order zero which
agree where the cut-offs live.

## Main results

* `SeibergWitten.Cylinder.IsCutPair.cutH_fieldMulL`: cutting off commutes with fields.
* `SeibergWitten.Cylinder.exists_isNeckComparison`: the maps and the comparison.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion RealInnerProductSpace
open Set Filter Manifold Quaternion MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Square integrable functions which are multiples of disjointly supported functions are
orthogonal. -/
private theorem norm_sum_sq_of_disjoint {X W ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype ι] (g : ι → Lp W 2 μ)
    (φ : ι → X → ℝ) (F : ι → X → W) (hg : ∀ i, g i =ᵐ[μ] fun x => φ i x • F i x)
    (hdisj : ∀ i k, i ≠ k → ∀ x, φ i x * φ k x = 0) :
    ‖∑ i, g i‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := by
  have horth : ∀ i k, i ≠ k → ⟪g i, g k⟫ = 0 := fun i k hik => by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hg i, hg k] with x h1 h2
    rw [h1, h2, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hdisj i k hik x, zero_mul,
      Pi.zero_apply]
  simp only [← real_inner_self_eq_norm_sq]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i (fun k _ hk => horth i k hk.symm)
    fun hn => absurd (Finset.mem_univ i) hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- **Cutting off commutes with fields of order zero** which agree where the cut-off lives. -/
theorem IsCutPair.cutH_fieldMulL {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N]
    [SigmaCompactSpace N]
    {e' : Fin 3 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
    {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
    {cut : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he')}
    {glue : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he)}
    {cutH : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {glueH : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (P : IsCutPair he he' j δ χ χ' cut glue cutH glueH)
    {A : M → TripleSpace →L[ℝ] TripleSpace} (hA : MemLp A ∞ (frameVolume e))
    {A' : N → TripleSpace →L[ℝ] TripleSpace} (hA' : MemLp A' ∞ (frameVolume e'))
    (h : ∀ᵐ x ∂frameVolume e', χ x ≠ 0 → A' x = A (j x)) (F : Lp TripleSpace 2 (frameVolume e)) :
    cutH (fieldMulL (frameVolume e) A hA F) = fieldMulL (frameVolume e') A' hA' (cutH F) := by
  refine Lp.ext ?_
  filter_upwards [P.coeFn_cutH (fieldMulL (frameVolume e) A hA F), coeFn_fieldMulL hA' (cutH F),
    P.coeFn_cutH F, P.identification.ae_eq_comp (coeFn_fieldMulL hA F), h] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, map_smul]
  by_cases h0 : χ x = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [h4 (not_not.1 fun hx => h0 (P.cutoff.eq_zero hx)), h5 h0]

variable [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, TopologicalSpace (N i)]
  [∀ i, ChartedSpace H (N i)] [∀ i, IsManifold I ∞ (N i)] [∀ i, MeasurableSpace (N i)]
  [∀ i, BorelSpace (N i)] [∀ i, BoundarylessManifold I (N i)] [∀ i, SigmaCompactSpace (N i)]
  [∀ i, T2Space (N i)]
  {e' : ∀ i, Fin 3 → (x : N i) → TangentSpace I x}
  {he' : ∀ i, IsLocalFrameOn I E ∞ (e' i) univ} {u' : ∀ i, (x : N i) → TangentSpace I x}
  {j : ∀ i, OpenPartialHomeomorph (N i) M} {d : ℝ}
  {χ φ : ∀ i, N i → ℝ} {χ' φ' : ι → M → ℝ} {U : Set M} {ψ : M → ℝ}

/-- **Cutting off and glueing compare the linearised operators** and commute with fields which
agree where the cut-offs live.  The jets cut off to the neck vanish outside the support of its
cut-off. -/
theorem exists_isNeckComparison
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, u' i x⟩ : TangentBundle I (N i))) ∧
      ∀ x, u' i x ≠ 0)
    (hj : ∀ i, IsFrameIdentification (e' i) e (j i))
    (hdir : ∀ i, ∀ x ∈ (j i).source, direction (he' i) (u' i) x = direction he u (j i x))
    (hU : IsOpen U) (hψ : IsSharedCutoff e (OpenPartialHomeomorph.ofSet U hU) d ψ ψ)
    (hχ : ∀ i, IsSharedCutoff e (j i) d (χ i) (χ' i))
    (hsum : ∀ y, (∑ i, χ' i y ^ 2) + ψ y ^ 2 = 1)
    (hφ : ∀ i, IsSharedCutoff e (j i) d (φ i) (φ' i))
    (hdisj : ∀ i k, i ≠ k → ∀ y, φ' i y * φ' k y = 0) :
    ∃ (glue : ∀ i, ↥(frameSobolevJets V₈ (he' i)) →L[ℝ] ↥(frameSobolevJets V₈ he))
      (cutφ : ∀ i, ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ (he' i)))
      (glueH : ∀ i, Lp TripleSpace 2 (frameVolume (e' i)) →L[ℝ] Lp TripleSpace 2 (frameVolume e))
      (cutHφ : ∀ i, Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume (e' i)))
      (cut : ∀ i, ↥(frameSobolevJets V₈ he) →ₗ[ℝ] ↥(frameSobolevJets V₈ (he' i)))
      (cutH : ∀ i, Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume (e' i)))
      (neck : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] ↥(frameSobolevJets V₈ he))
      (neckH : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)),
      (∀ i, IsCutPair he (he' i) (j i) d (φ i) (φ' i) (cutφ i) (glue i) (cutHφ i) (glueH i)) ∧
      (∀ J, ∀ᵐ y ∂frameVolume e, y ∉ tsupport ψ → (neck J).1 y = 0) ∧
      (∀ (c : M → C₇) (c' : ∀ i, N i → C₇)
        (T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e))
        (t : ∀ i, ↥(frameSobolevJets V₈ (he' i)) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume (e' i)))
        (η : ℝ), 0 ≤ η →
        (∀ J, T J =ᵐ[frameVolume e] fun y =>
          tripleEquiv (linearizationSymbol he u y (c y).1 (c y).2 (J.1 y))) →
        (∀ i J, t i J =ᵐ[frameVolume (e' i)] fun x =>
          tripleEquiv (linearizationSymbol (he' i) (u' i) x (c' i x).1 (c' i x).2 (J.1 x))) →
        (∀ i, ∀ᵐ y ∂frameVolume e, y ∈ (j i).target → (χ' i y ≠ 0 ∨ φ' i y ≠ 0) →
          ‖c' i ((j i).symm y) - c y‖ ≤ η) →
        LongNeck.IsNeckComparison (tripleIncl he) T
          (fun i => (tripleIncl (he' i) : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume (e' i)))) t
          (fun i => (glue i : _ →ₗ[ℝ] ↥(frameSobolevJets V₈ he))) cut
          (fun i => (glueH i : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))) cutH neck neckH
          (cutConstant * (d + η))) ∧
      ∀ (A : M → TripleSpace →L[ℝ] TripleSpace) (hA : MemLp A ∞ (frameVolume e))
        (A' : ∀ i, N i → TripleSpace →L[ℝ] TripleSpace)
        (hA' : ∀ i, MemLp (A' i) ∞ (frameVolume (e' i))),
        (∀ i, ∀ᵐ y ∂frameVolume e, y ∈ (j i).target → (χ' i y ≠ 0 ∨ φ' i y ≠ 0) →
          A' i ((j i).symm y) = A y) →
        (∀ i f, glueH i (fieldMulL (frameVolume (e' i)) (A' i) (hA' i) f) =
          fieldMulL (frameVolume e) A hA (glueH i f)) ∧
        (∀ i F, cutH i (fieldMulL (frameVolume e) A hA F) =
          fieldMulL (frameVolume (e' i)) (A' i) (hA' i) (cutH i F)) ∧
        ∀ F, neckH (fieldMulL (frameVolume e) A hA F) =
          fieldMulL (frameVolume e) A hA (neckH F) := by
  choose cut gχ cutH gHχ hP using fun i => exists_isCutPair (he := he) (he' := he' i) (hj i) (hχ i)
  choose cutφ glue cutHφ glueH hQ using fun i =>
    exists_isCutPair (he := he) (he' := he' i) (hj i) (hφ i)
  obtain ⟨neck, g₀, neckH, gH₀, hR⟩ := exists_isCutPair (he := he) (he' := he)
    (IsFrameIdentification.ofSet (e := e) hU) hψ
  refine ⟨glue, cutφ, glueH, cutHφ, fun i => cut i, fun i => cutH i, neck, neckH, hQ, fun J => ?_,
    fun c c' T t η hη hT ht hcc => ?_, fun A hA A' hA' hAA => ?_⟩
  rotate_left 2
  · have hM : ∀ i, ∀ᵐ y ∂frameVolume e, φ' i y ≠ 0 → A y = A' i ((j i).symm y) := fun i => by
      filter_upwards [hAA i] with y hy h0
      exact (hy (not_not.1 fun hn => h0 ((hφ i).eq_zero' hn)) (Or.inr h0)).symm
    have hN : ∀ i, ∀ᵐ x ∂frameVolume (e' i), χ i x ≠ 0 → A' i x = A (j i x) := fun i => by
      filter_upwards [(hj i).ae_eq_comp (F := fun y => y ∈ (j i).target →
        (χ' i y ≠ 0 ∨ φ' i y ≠ 0) → A' i ((j i).symm y) = A y) (G := fun _ => True)
        ((hAA i).mono fun y hy => eq_true hy)] with x hx h0
      have hxs : x ∈ (j i).source := not_not.1 fun hn => h0 ((hχ i).eq_zero hn)
      have h1 := of_eq_true (hx hxs) ((j i).map_source hxs)
        (Or.inl (by rw [(hχ i).apply_eq x hxs]; exact h0))
      rwa [(j i).left_inv hxs] at h1
    exact ⟨fun i => (hQ i).symm.cutH_fieldMulL (hA' i) hA (hM i),
      fun i => (hP i).cutH_fieldMulL hA (hA' i) (hN i),
      hR.cutH_fieldMulL hA hA (ae_of_all _ fun y _ => rfl)⟩
  · filter_upwards [hR.coeFn_cut J] with y hy hn
    show (neck J).1 y = 0
    rw [hy]
    simp [image_eq_zero_of_notMem_tsupport hn, frameDeriv_eq_zero_of_notMem_tsupport e _ hn,
      Prod.ext_iff, funext_iff]
  have hcN : ∀ i, ∀ᵐ x ∂frameVolume (e' i), χ i x ≠ 0 → ‖c' i x - c (j i x)‖ ≤ η := fun i => by
    filter_upwards [(hj i).ae_eq_comp (F := fun y => y ∈ (j i).target →
      (χ' i y ≠ 0 ∨ φ' i y ≠ 0) → ‖c' i ((j i).symm y) - c y‖ ≤ η) (G := fun _ => True)
      ((hcc i).mono fun y hy => eq_true hy)] with x hx h0
    have hxs : x ∈ (j i).source := by
      by_contra hn
      exact h0 ((hχ i).eq_zero hn)
    have h1 := of_eq_true (hx hxs) ((j i).map_source hxs)
      (Or.inl (by rw [(hχ i).apply_eq x hxs]; exact h0))
    rwa [(j i).left_inv hxs] at h1
  have hcM : ∀ i, ∀ᵐ y ∂frameVolume e, φ' i y ≠ 0 → ‖c y - c' i ((j i).symm y)‖ ≤ η := fun i => by
    filter_upwards [hcc i] with y hy h0
    have hyt : y ∈ (j i).target := by
      by_contra hn
      exact h0 ((hφ i).eq_zero' hn)
    rw [norm_sub_rev]
    exact hy hyt (Or.inr h0)
  refine ⟨fun i z => (hQ i).symm.tripleIncl_cut z, fun i a => (hP i).tripleIncl_cut a,
    fun f => norm_sum_sq_of_disjoint _ φ' (fun i y => f i ((j i).symm y))
      (fun i => (hQ i).coeFn_glueH (f i)) hdisj,
    fun i f => ((glueH i).le_of_opNorm_le (hQ i).norm_glueH_le f).trans (one_mul _).le,
    hR.tripleIncl_cut, fun F => ?_, fun a => ?_, fun i z => ?_, fun i a => ?_⟩
  · have hint : ∀ {θ : M → ℝ}, Continuous θ → (∀ y, |θ y| ≤ 1) →
        Integrable (fun y => θ y * θ y * ⟪F y, F y⟫) (frameVolume e) := fun hc h1 =>
      (L2.integrable_inner (𝕜 := ℝ) F F).bdd_mul (c := 1) (hc.mul hc).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_one₀ (h1 y) (abs_nonneg _) (h1 y))
    have hi : ∀ i, Integrable (fun y => χ' i y * χ' i y * ⟪F y, F y⟫) (frameVolume e) := fun i =>
      hint (hχ i).contMDiff'.continuous (hχ i).abs_le
    simp only [ContinuousLinearMap.coe_coe, ← real_inner_self_eq_norm_sq,
      fun i => (hP i).inner_cutH, hR.inner_cutH]
    rw [← integral_finsetSum _ fun i _ => hi i,
      ← integral_add (integrable_finsetSum _ fun i _ => hi i) (hint hψ.contMDiff'.continuous hψ.abs_le),
      L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [← Finset.sum_mul, ← add_mul, ← Finset.sum_congr rfl fun i _ => sq (χ' i y), ← sq, hsum,
      one_mul]
  · refine (hR.norm_linearization_cut_le (c := c) (c' := c) hu (fun y _ => rfl) le_rfl
      (ae_of_all _ fun y _ => by simp) hT hT a).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) cutConstant_nonneg)
      (norm_nonneg _)
  · exact norm_linearization_cut_sub_le ((hφ i).symm (hj i)) (hj i).symm (hu' i)
      (fun y hy => by rw [hdir i _ ((j i).map_target hy), (j i).right_inv hy])
      hη (hcM i) z ((hQ i).coeFn_glue z) (hT (glue i z)) (ht i z)
      ((hQ i).coeFn_glueH (t i z))
  · exact norm_linearization_cut_sub_le (hχ i) (hj i) hu (hdir i) hη (hcN i) a
      ((hP i).coeFn_cut a) (ht i (cut i a)) (hT a)
      ((hP i).coeFn_cutH (T a))

end SeibergWitten.Cylinder
