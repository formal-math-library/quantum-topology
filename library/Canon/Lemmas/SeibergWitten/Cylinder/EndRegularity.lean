/-
Regularity of weak solutions of the linearised monopole operator on a manifold with a cylindrical
end.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndFredholm
import Canon.Lemmas.SeibergWitten.Cylinder.EndSymmetric
import Canon.Lemmas.Manifold.FrameDiracType.Regularity
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Regularity on a manifold with a cylindrical end

A square integrable weak solution `(h, k)` of the operator of a bounded configuration solves
weakly a system of Dirac type, so its cut-offs `θ h` are of class `L²_1`, and by symmetry their
images are `θ k` plus the symbol of the differential of `θ` at `h`.  Along an exhaustion the pairs
tend to `(h, k)` in `L²`, so by the global estimate `h` is of class `L²_1` and its image is `k`.

## Main results

* `SeibergWitten.Cylinder.exists_jet_smul_of_weakSolution`: cut-offs of weak solutions are jets.
* `SeibergWitten.Cylinder.exists_jet_of_weakSolution`: weak solutions are solutions.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → C₇} {s : ℝ}

/-- The symbol of the operator at the differential of a function. -/
private def symbolField (e : Fin 3 → (x : M) → TangentSpace I x) (θ : M → ℝ) (x : M) :
    TripleSpace →L[ℝ] TripleSpace :=
  principalCLM ∘L ContinuousLinearMap.inr ℝ V₈ (Fin 3 → V₈) ∘L
    ContinuousLinearMap.pi fun i =>
      frameDeriv e i θ x • (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- Its value. -/
private theorem symbolField_apply (θ : M → ℝ) (x : M) (p : TripleSpace) :
    symbolField e θ x p =
      principalCLM ((0 : V₈), fun i => frameDeriv e i θ x • tripleEquiv.symm p) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- It is skew. -/
private theorem inner_symbolField (θ : M → ℝ) (x : M) (p q : TripleSpace) :
    ⟪symbolField e θ x p, q⟫ = -⟪p, symbolField e θ x q⟫ := by
  simp only [symbolField_apply, principalCLM_apply, sum_inner, inner_sum, ← Finset.sum_neg_distrib,
    map_smul, ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left, real_inner_smul_right,
    inner_doubleFunction, inner_frameClifford, mul_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- It is bounded by the differential. -/
private theorem norm_symbolField_le {θ : M → ℝ} {x : M} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |frameDeriv e i θ x| ≤ C) :
    ‖symbolField e θ x‖ ≤
      ‖principalCLM‖ * (C * ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [symbolField_apply, mul_assoc]
  refine (principalCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine norm_prod_le_iff.2 ⟨by simp only [norm_zero]; positivity,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (h i) ((tripleEquiv.symm : TripleSpace →L[ℝ] V₈).le_opNorm p) (norm_nonneg _) hC

omit [BoundarylessManifold I M] in
/-- A bounded cut-off has a bounded symbol. -/
private theorem memLp_symbolField (he : IsLocalFrameOn I E ∞ e univ) {θ : M → ℝ}
    (hθ : IsBoundedCutoff e θ) : MemLp (symbolField e θ) ∞ (frameVolume e) := by
  obtain ⟨C, hC⟩ := hθ.exists_bound
  have hd : ∀ i, Continuous (frameDeriv e i θ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hθ.contMDiff
      (by simp)
  have hc : Continuous (symbolField e θ) := continuous_clm_apply.2 fun p => by
    simp only [symbolField_apply]
    exact principalCLM.continuous.comp
      (continuous_const.prodMk (continuous_pi fun i => (hd i).smul continuous_const))
  have hm : AEStronglyMeasurable (symbolField e θ) (frameVolume e) := hc.aestronglyMeasurable
  exact memLp_top_of_bound (f := symbolField e θ) hm _ (ae_of_all _ fun x =>
    norm_symbolField_le ((abs_nonneg _).trans (hC x).1) fun i => (hC x).2 i)

omit [BoundarylessManifold I M] in
/-- Adjoint fields give adjoint multiplications. -/
private theorem inner_fieldMulL {A B : M → TripleSpace →L[ℝ] TripleSpace}
    (hA : MemLp A ∞ (frameVolume e)) (hB : MemLp B ∞ (frameVolume e))
    (h : ∀ x p q, ⟪A x p, q⟫ = ⟪p, B x q⟫) (f g : Lp TripleSpace 2 (frameVolume e)) :
    ⟪fieldMulL (frameVolume e) A hA f, g⟫ = ⟪f, fieldMulL (frameVolume e) B hB g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fieldMulL hA f, coeFn_fieldMulL hB g] with x h1 h2
  rw [h1, h2, h]

omit [BoundarylessManifold I M] in
/-- Bounded fields which settle at almost every point converge on each function. -/
private theorem tendsto_fieldMulL {A : ℕ → M → TripleSpace →L[ℝ] TripleSpace}
    (hA : ∀ n, MemLp (A n) ∞ (frameVolume e)) {C : ℝ} (hb : ∀ n x, ‖A n x‖ ≤ C)
    {f g : Lp TripleSpace 2 (frameVolume e)}
    (h : ∀ᵐ x ∂frameVolume e, ∀ᶠ n in atTop, A n x (f x) = g x) :
    Tendsto (fun n => fieldMulL (frameVolume e) (A n) (hA n) f) atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ n, ‖fieldMulL (frameVolume e) (A n) (hA n) f - g‖ ^ 2 = ∫ x, ‖A n x (f x) - g x‖ ^ 2 ∂frameVolume e :=
    fun n => norm_sq_eq_integral _ <| by
      filter_upwards [Lp.coeFn_sub (fieldMulL (frameVolume e) (A n) (hA n) f) g, coeFn_fieldMulL (hA n) f]
        with x h1 h2
      rw [h1, Pi.sub_apply, h2]
  have hlim : Tendsto (fun n => ∫ x, ‖A n x (f x) - g x‖ ^ 2 ∂frameVolume e) atTop (𝓝 0) := by
    rw [← integral_zero M ℝ]
    refine tendsto_integral_of_dominated_convergence (fun x => (C * ‖f x‖ + ‖g x‖) ^ 2)
      (fun n => ?_) (((Lp.memLp f).norm.const_mul C).add (Lp.memLp g).norm).integrable_sq
      (fun n => ae_of_all _ fun x => ?_) ?_
    · exact ((((Lp.memLp (fieldMulL (frameVolume e) (A n) (hA n) f)).ae_eq (coeFn_fieldMulL (hA n) f)).1.sub
        (Lp.memLp g).1).norm.pow 2)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add ((A n x).le_of_opNorm_le (hb n x) _) le_rfl)) 2
    · filter_upwards [h] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      rw [hn, sub_self, norm_zero, zero_pow two_ne_zero]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at h2
  exact h2.congr fun n => by rw [Function.comp_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]

variable [T2Space M]

/-- A cut-off of a jet has the cut-off value. -/
private theorem tripleIncl_jetSmul {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (b : ↥(frameSobolevJets V₈ he)) :
    tripleIncl he (jetSmul he hθ b) =
      fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ) (tripleIncl he b) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tripleIncl he (jetSmul he hθ b), coeFn_jetSmul he hθ b,
    coeFn_tripleIncl he b,
    coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) (tripleIncl he b)]
    with x h1 h2 h3 h4
  rw [h1, h2, h4, h3]
  exact map_smul tripleEquiv _ _

/-- The operator on a cut-off jet, on classes. -/
private theorem boundedLinearization_jetSmul
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e)) {θ : M → ℝ}
    (hθ : IsBoundedCutoff e θ) (b : ↥(frameSobolevJets V₈ he)) :
    boundedLinearization he u c hc (jetSmul he hθ b) =
      fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
          (boundedLinearization he u c hc b) +
        fieldMulL (frameVolume e) (symbolField e θ) (memLp_symbolField he hθ)
          (tripleIncl he b) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_boundedLinearization_jetSmul hc hθ b,
    coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ)
      (boundedLinearization he u c hc b),
    coeFn_fieldMulL (memLp_symbolField he hθ) (tripleIncl he b), coeFn_tripleIncl he b,
    Lp.coeFn_add (fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
        (boundedLinearization he u c hc b))
      (fieldMulL (frameVolume e) (symbolField e θ) (memLp_symbolField he hθ)
        (tripleIncl he b))] with x h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h1, h2, h3, h4, symbolField_apply, tripleEquiv.symm_apply_apply]
  rfl

variable [SigmaCompactSpace M]

/-- A weak solution of the operator is a weak solution of the system of Dirac type. -/
private theorem exists_dirac_datum (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    {h k : Lp TripleSpace 2 (frameVolume e)}
    (hweak : ∀ b, ⟪h, boundedLinearization he u c hc b⟫ = ⟪k, tripleIncl he b⟫) :
    ∃ k₀ : M → TripleSpace, MemLp k₀ 2 (frameVolume e) ∧
      ∀ χ : M → TripleSpace, ContMDiff I 𝓘(ℝ, TripleSpace) ∞ χ → HasCompactSupport χ →
        ∫ x, ⟪doubleFunction (h x), ∑ i, frameClifford i (frameDeriv e i χ x)⟫ ∂frameVolume e =
          ∫ x, ⟪k₀ x, χ x⟫ ∂frameVolume e := by
  set S : TripleSpace →L[ℝ] V₈ := (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  set Z := fieldMulL (frameVolume e) (linearizationField he u c) hc ∘L
    S.compLpL 2 (frameVolume e)
  set k' := k - ContinuousLinearMap.adjoint Z h
  refine ⟨fun x => halveFunction (k' x), halveFunction.comp_memLp' (Lp.memLp k'), fun χ hχ hχc => ?_⟩
  obtain ⟨b, hb⟩ := exists_jet_of_hasCompactSupport he
    (F := fun x => (S ∘L halveFunction) (χ x)) ((S ∘L halveFunction).contMDiff.comp hχ)
    (hχc.comp_left (g := S ∘L halveFunction) (map_zero _))
  have hval : S.compLpL 2 (frameVolume e) (tripleIncl he b) = jetValue he V₈ b := by
    refine Lp.ext ?_
    filter_upwards [coeFn_jetValue he b, S.coeFn_compLpL (tripleIncl he b),
      coeFn_tripleIncl he b] with x h1 h2 h3
    rw [h1, h2, h3]
    simp [S]
  have hkey : ⟪h, jetPrincipal he b⟫ = ⟪k', tripleIncl he b⟫ := by
    have hT : boundedLinearization he u c hc b = jetPrincipal he b + Z (tripleIncl he b) := by
      show _ = _ + fieldMulL _ _ hc (S.compLpL 2 _ (tripleIncl he b))
      rw [hval]
      rfl
    have h2 := hweak b
    rw [hT, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left] at h2
    rw [inner_sub_left]
    linarith
  rw [L2.inner_def, L2.inner_def] at hkey
  refine Eq.trans (integral_congr_ae ?_) (hkey.trans (integral_congr_ae ?_))
  · filter_upwards [principalCLM.coeFn_compLp (p := 2) b.1, hb] with x hx hbx
    change _ = ⟪h x, principalCLM.compLp b.1 x⟫
    rw [hx, hbx, principalCLM_apply, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [show frameDeriv e i (fun x => (S ∘L halveFunction) (χ x)) x =
        (S ∘L halveFunction) (frameDeriv e i χ x) from
      frameDeriv_clm_apply e i (S ∘L halveFunction) (hχ.mdifferentiableAt (by simp))]
    simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, doubleFunction_halveFunction]
    exact inner_doubleFunction _ _
  · filter_upwards [coeFn_tripleIncl he b, hb] with x hx hbx
    rw [hx, hbx]
    simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact (inner_halveFunction _ _).symm

/-- **Cut-offs of weak solutions are of class `L²_1`.** -/
theorem exists_jet_smul_of_weakSolution
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    {h k : Lp TripleSpace 2 (frameVolume e)}
    (hweak : ∀ b, ⟪h, boundedLinearization he u c hc b⟫ = ⟪k, tripleIncl he b⟫) {θ : M → ℝ}
    (hθ : IsBoundedCutoff e θ) (hθc : HasCompactSupport θ) :
    ∃ J, tripleIncl he J =
      fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ) h := by
  obtain ⟨k₀, hk₀, hweak₀⟩ := exists_dirac_datum hc hweak
  choose G hG hGw using fun i => FrameDiracType.exists_isWeakFrameDeriv_smul_of_weakSolution he
    inner_frameClifford frameClifford_anticomm (doubleFunction.comp_memLp' (Lp.memLp h)) hk₀
    hweak₀ hθ.contMDiff hθc i
  set L : TripleSpace →L[ℝ] V₈ := (tripleEquiv.symm : TripleSpace →L[ℝ] V₈) ∘L halveFunction
  have hval : MemLp (fun x => θ x • doubleFunction (h x)) 2 (frameVolume e) := by
    obtain ⟨C, hC⟩ := hθ.exists_bound
    refine MemLp.of_le_mul (c := C) (doubleFunction.comp_memLp' (Lp.memLp h))
      (hθ.contMDiff.continuous.aestronglyMeasurable.smul
        (doubleFunction.comp_memLp' (Lp.memLp h)).1) (ae_of_all _ fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x).1 (norm_nonneg _)
  set F : M → V₈ × (Fin 3 → V₈) := fun x => (L (θ x • doubleFunction (h x)), fun i => L (G i x))
  have hFm : MemLp F 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨L.comp_memLp' hval, memLp_pi_iff.mpr fun i => L.comp_memLp' (hG i)⟩
  refine ⟨sobolevJetOf he F hFm fun i => (hGw i).clm_comp L, Lp.ext ?_⟩
  filter_upwards [coeFn_tripleIncl he (sobolevJetOf he F hFm fun i => (hGw i).clm_comp L),
    sobolevJetOf_ae he F hFm fun i => (hGw i).clm_comp L,
    coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) h] with x h1 h2 h3
  rw [h1, h2, h3]
  simp [F, L, halveFunction_doubleFunction]
  rfl

/-- The image of the cut-off of a weak solution. -/
private theorem boundedLinearization_of_tripleIncl_eq (hend : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    {h k : Lp TripleSpace 2 (frameVolume e)}
    (hweak : ∀ b, ⟪h, boundedLinearization he u c hc b⟫ = ⟪k, tripleIncl he b⟫) {θ : M → ℝ}
    (hθ : IsBoundedCutoff e θ) {J : ↥(frameSobolevJets V₈ he)}
    (hJ : tripleIncl he J = fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ) h) :
    boundedLinearization he u c hc J =
      fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ) k +
        fieldMulL (frameVolume e) (symbolField e θ) (memLp_symbolField he hθ) h := by
  set T := boundedLinearization he u c hc
  set Sθ := fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
  set Qθ := fieldMulL (frameVolume e) (symbolField e θ) (memLp_symbolField he hθ)
  have hS : ∀ f g, ⟪Sθ f, g⟫ = ⟪f, Sθ g⟫ := inner_fieldMulL _ _ fun x p q => by
    show ⟪θ x • p, q⟫ = ⟪p, θ x • q⟫
    rw [real_inner_smul_left, real_inner_smul_right]
  have hQ : ∀ f g, ⟪Qθ f, g⟫ = -⟪f, Qθ g⟫ := fun f g => by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fieldMulL (memLp_symbolField he hθ) f,
      coeFn_fieldMulL (memLp_symbolField he hθ) g] with x h1 h2
    rw [h1, h2, inner_symbolField]
  refine sub_eq_zero.1 (eq_zero_of_forall_inner_jet he fun b => ?_)
  rw [inner_sub_left, inner_add_left, inner_boundedLinearization hend hu hc, hJ, hS, hS, hQ,
    ← tripleIncl_jetSmul hθ b, ← hweak, boundedLinearization_jetSmul hc hθ b, inner_add_right]
  ring

/-- **Regularity.**  A square integrable weak solution of the operator on a manifold with a
cylindrical end is of class `L²_1` and a solution. -/
theorem exists_jet_of_weakSolution (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (h k : Lp TripleSpace 2 (frameVolume e))
    (hweak : ∀ b, ⟪h, boundedLinearization he u c hc b⟫ = ⟪k, tripleIncl he b⟫) :
    ∃ a, tripleIncl he a = h ∧ boundedLinearization he u c hc a = k := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨θ₀, hθ₀, C₀, -, hC₀⟩ := exists_norm_le_boundedLinearization hend hs hc hlim
  obtain ⟨θ, C, hC, hθ, hb, hθs, h1⟩ := hend.exists_exhaustion
  have hθc : ∀ n, HasCompactSupport (θ n) := fun n =>
    (hend.isCompact_le _).of_isClosed_subset (isClosed_tsupport _) (hθs n)
  choose J hJ using fun n => exists_jet_smul_of_weakSolution hc hweak (hθ n) (hθc n)
  set T := boundedLinearization he u c hc
  set K := tripleIncl he ∘L jetSmul he hθ₀
  obtain ⟨N, hN, hKN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ a, ‖K a‖ ≤ N * ‖tripleIncl he a‖ :=
    ⟨‖fieldMulL (frameVolume e) (scalarField θ₀) (memLp_scalarField hθ₀)‖, by positivity, fun a => by
      rw [ContinuousLinearMap.comp_apply, tripleIncl_jetSmul hθ₀ a]
      exact (fieldMulL (frameVolume e) (scalarField θ₀) (memLp_scalarField hθ₀)).le_opNorm _⟩
  set L := T.prod (tripleIncl he)
  have hanti : ∀ a, ‖a‖ ≤ (|C₀| * (1 + N)).toNNReal * ‖L a‖ := fun a => by
    rw [Real.coe_toNNReal _ (by positivity), mul_assoc]
    refine (hC₀ a).trans ((mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
    have hT : ‖T a‖ ≤ ‖L a‖ := norm_fst_le (L a)
    have hI : ‖tripleIncl he a‖ ≤ ‖L a‖ := norm_snd_le (L a)
    nlinarith [hKN a, mul_le_mul_of_nonneg_left hI hN]
  have hcl : IsClosed (Set.range L) :=
    (AddMonoidHomClass.antilipschitz_of_bound L hanti).isClosed_range L.uniformContinuous
  have hev : ∀ x, ∀ᶠ n in atTop, θ n x = 1 ∧ ∀ i, frameDeriv e i (θ n) x = 0 := fun x => by
    filter_upwards [h1 x] with n hn
    refine ⟨hn.self_of_nhds, fun i => ?_⟩
    unfold frameDeriv
    rw [hn.mfderiv_eq, mfderiv_const]
    rfl
  have hone : ∀ f : Lp TripleSpace 2 (frameVolume e), Tendsto (fun n =>
      fieldMulL (frameVolume e) (scalarField (θ n)) (memLp_scalarField (hθ n)) f) atTop (𝓝 f) :=
    fun f => tendsto_fieldMulL _ (C := 1) (fun n x =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        show ‖θ n x • p‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb n x).1 (norm_nonneg _))
      (ae_of_all _ fun x => (hev x).mono fun n hn => by simp [scalarField, hn.1])
  have hzero : Tendsto (fun n =>
      fieldMulL (frameVolume e) (symbolField e (θ n)) (memLp_symbolField he (hθ n)) h)
      atTop (𝓝 0) :=
    tendsto_fieldMulL _ (fun n x => norm_symbolField_le hC (hb n x).2) <| by
      filter_upwards [Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x hx
      filter_upwards [hev x] with n hn
      rw [hx, symbolField_apply]
      simp [hn.2]
      exact map_zero principalCLM
  have hmem : (k, h) ∈ Set.range L := by
    refine hcl.mem_of_tendsto (b := atTop) (f := fun n => L (J n)) ?_
      (Eventually.of_forall fun n => mem_range_self _)
    refine Tendsto.prodMk_nhds ?_ ((hone h).congr fun n => (hJ n).symm)
    have h2 := (hone k).add hzero
    rw [add_zero] at h2
    exact h2.congr fun n =>
      (boundedLinearization_of_tripleIncl_eq hend hu hc hweak (hθ n) (hJ n)).symm
  obtain ⟨a, ha⟩ := hmem
  exact ⟨a, congrArg Prod.snd ha, congrArg Prod.fst ha⟩

end SeibergWitten.Cylinder
