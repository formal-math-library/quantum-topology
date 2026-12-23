/-
Eigenvectors of the linearised operator of class `L²_1` are smooth.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndSmoothness
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Regularity.Derivative

/-!
# Smoothness of eigenvectors

At a smooth configuration, however large at infinity, an eigenvector of class `L²_1` of the
linearised operator solves weakly a system of Dirac type with smooth coefficients, so it is almost
everywhere the jet of a smooth triple: the argument is local and asks no bound on the configuration.

## Main results

* `SeibergWitten.Cylinder.integral_frameClifford_parts`: integration by parts.
* `SeibergWitten.Cylinder.exists_contMDiff_of_linearizationSymbol_eq_smul`: smoothness.
* `SeibergWitten.Cylinder.exists_contMDiff_of_linearizationSymbol_eq_zero`: the case of the kernel.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- A Clifford generator integrates by parts against a test field. -/
theorem integral_frameClifford_parts {h g : M → TripleSpace}
    (hh : MemLp h 2 (frameVolume e)) {i : Fin 3} (hgh : IsWeakFrameDeriv he i h g)
    {φ : M → TripleSpace} (hφ : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => ⟪frameClifford i (g x), φ x⟫) (frameVolume e) ∧
      Integrable (fun x => ⟪h x, frameClifford i (frameDeriv e i φ x)⟫ +
        frameDivergence he i x * ⟪h x, frameClifford i (φ x)⟫) (frameVolume e) ∧
      ∫ x, ⟪frameClifford i (g x), φ x⟫ ∂frameVolume e =
        ∫ x, (⟪h x, frameClifford i (frameDeriv e i φ x)⟫ +
          frameDivergence he i x * ⟪h x, frameClifford i (φ x)⟫) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set B : TripleSpace →L[ℝ] TripleSpace →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (frameClifford i) (ContinuousLinearMap.id ℝ TripleSpace)
  have hB : ∀ p q, B p q = ⟪frameClifford i p, q⟫ := fun p q => rfl
  obtain ⟨θ, hθ, hθc, hθ1⟩ := exists_testCutoff e hφc.isCompact
  obtain ⟨h1, h2, h3⟩ := (hgh.bilin_left B hφ (hh.locallyIntegrable one_le_two)) θ hθ hθc
  have e1 : ∀ x, θ x • (B (φ x) (g x) + B (frameDeriv e i φ x) (h x)) =
      -⟪frameClifford i (g x), φ x⟫ + ⟪h x, frameClifford i (frameDeriv e i φ x)⟫ := fun x => by
    by_cases hx : x ∈ tsupport φ
    · rw [(hθ1 x hx).1, one_smul, hB, hB, inner_frameClifford i (φ x) (g x),
        real_inner_comm (frameClifford i (g x)) (φ x),
        real_inner_comm (h x) (frameClifford i (frameDeriv e i φ x))]
    · simp [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e i hx]
  have e2 : ∀ x, (frameDeriv e i θ x + frameDivergence he i x * θ x) • B (φ x) (h x) =
      frameDivergence he i x * ⟪h x, frameClifford i (φ x)⟫ := fun x => by
    by_cases hx : x ∈ tsupport φ
    · rw [(hθ1 x hx).1, (hθ1 x hx).2 i, zero_add, mul_one, smul_eq_mul, hB,
        real_inner_comm (h x) (frameClifford i (φ x))]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp only [e1] at h1 h3
  simp only [e2] at h2 h3
  have i1 : Integrable (fun x => ⟪h x, frameClifford i (frameDeriv e i φ x)⟫) (frameVolume e) :=
    integrable_inner_of_hasCompactSupport (hh.locallyIntegrable one_le_two)
      ((frameClifford i).continuous.comp (continuous_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hφ (by simp)))
      ((hasCompactSupport_frameDeriv e i hφc).comp_left (map_zero _))
  have i0 : Integrable (fun x => ⟪frameClifford i (g x), φ x⟫) (frameVolume e) :=
    (i1.sub h1).congr (ae_of_all _ fun x => by simp)
  refine ⟨i0, i1.add h2, ?_⟩
  rw [integral_add i0.fun_neg i1, integral_neg] at h3
  rw [integral_add i1 h2]
  linarith

/-- **Eigenvectors are smooth.** -/
theorem exists_contMDiff_of_linearizationSymbol_eq_smul
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (J : ↥(frameSobolevJets V₈ he)) (μ : ℝ)
    (hJ : ∀ᵐ x ∂frameVolume e,
      linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = μ • (J.1 x).1) :
    ∃ w : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ w ∧
      ∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set P : V₈ →L[ℝ] TripleSpace := doubleFunction ∘L (tripleEquiv : V₈ →L[ℝ] TripleSpace)
  set S : TripleSpace →L[ℝ] V₈ := (tripleEquiv.symm : TripleSpace →L[ℝ] V₈) ∘L halveFunction
  have hSP : ∀ p, S (P p) = p := fun p => by simp [S, P, halveFunction_doubleFunction]
  set h : M → TripleSpace := fun x => P (J.1 x).1
  set g : Fin 3 → M → TripleSpace := fun i x => P ((J.1 x).2 i)
  have hh : MemLp h 2 (frameVolume e) :=
    (P ∘L ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp J.1)
  have hgh : ∀ i, IsWeakFrameDeriv he i h (g i) := fun i => (J.2 i).clm_comp P
  set A₀ : M → TripleSpace →L[ℝ] TripleSpace := fun x =>
    halveFunction ∘L (linearizationField he u f x - μ • (tripleEquiv : V₈ →L[ℝ] TripleSpace)) ∘L S
  have hA₀ : ContMDiff I 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞ A₀ :=
    (contMDiff_const (c := halveFunction)).clm_comp
      (((contMDiff_linearizationField hu hf).sub contMDiff_const).clm_comp
        (contMDiff_const (c := S)))
  have heq : ∀ᵐ x ∂frameVolume e, A₀ x (h x) + ∑ i, frameClifford i (g i x) = 0 := by
    filter_upwards [hJ] with x hx
    have h1 := congrArg tripleEquiv hx
    rw [linearizationSymbol_eq_add, map_smul] at h1
    have h2 := congrArg halveFunction h1
    simp only [map_add, map_smul, map_sum, halveFunction_doubleFunction] at h2
    have e1 : S (h x) = (J.1 x).1 := hSP _
    rw [← sub_eq_zero] at h2
    refine Eq.trans ?_ h2
    simp only [A₀, g, P, ContinuousLinearMap.comp_apply, e1, linearizationField, _root_.sub_apply,
      _root_.add_apply, baseAt_apply, _root_.smul_apply, ContinuousLinearEquiv.coe_coe, map_sub,
      map_add, map_smul]
    abel
  set Z : M → TripleSpace →L[ℝ] TripleSpace := fun x =>
    A₀ x - ∑ i, frameDivergence he i x • frameClifford i
  have hZ : ContMDiff I 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞ Z :=
    hA₀.sub (ContMDiff.sum fun i _ => (contMDiff_frameDivergence he i).smul contMDiff_const)
  obtain ⟨q, hq, hhq⟩ := FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution he
    inner_frameClifford frameClifford_anticomm hZ hh
    (k := fun _ => (0 : TripleSpace)) contMDiff_const fun φ hφ hφc => by
    -- integration by parts against each generator
    have hparts := fun i => integral_frameClifford_parts hh (hgh i) hφ hφc
    have hpt : ∀ᵐ x ∂frameVolume e,
        ⟪h x, ∑ i, frameClifford i (frameDeriv e i φ x)⟫ + ⟪Z x (h x), φ x⟫ =
          ∑ i, ((⟪h x, frameClifford i (frameDeriv e i φ x)⟫ +
            frameDivergence he i x * ⟪h x, frameClifford i (φ x)⟫) -
            ⟪frameClifford i (g i x), φ x⟫) := by
      filter_upwards [heq] with x hx
      have h4 := congrArg (fun p => ⟪p, φ x⟫) hx
      simp only [inner_add_left, sum_inner, inner_zero_left] at h4
      simp only [Z, inner_sum, _root_.sub_apply, FunLike.coe_sum, Finset.sum_apply,
        _root_.smul_apply, inner_sub_left, sum_inner, real_inner_smul_left, inner_frameClifford,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib] at h4 ⊢
      linarith
    rw [integral_congr_ae hpt, integral_finsetSum]
    · rw [Finset.sum_eq_zero fun i _ => by
        rw [integral_sub (hparts i).2.1 (hparts i).1, (hparts i).2.2, sub_self]]
      simp
    · exact fun i _ => (hparts i).2.1.sub (hparts i).1
  refine ⟨fun x => S (q x), S.contMDiff.comp hq, ?_⟩
  have hv : (fun x => (J.1 x).1) =ᵐ[frameVolume e] fun x => S (q x) := by
    filter_upwards [hhq] with x hx
    rw [← hx, hSP]
  have hd : ∀ i, (fun x => (J.1 x).2 i) =ᵐ[frameVolume e] frameDeriv e i fun x => S (q x) :=
    fun i => ((J.2 i).congr hv (ae_eq_refl _)).ae_eq (isWeakFrameDeriv_frameDeriv he i
      ((S.contMDiff.comp hq).of_le (by simp)))
  filter_upwards [hv, hd 0, hd 1, hd 2] with x h0 h1 h2 h3
  refine Prod.ext h0 (funext fun i => ?_)
  fin_cases i <;> assumption

/-- Kernel jets are smooth. -/
theorem exists_contMDiff_of_linearizationSymbol_eq_zero
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e, linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = 0) :
    ∃ w : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ w ∧
      ∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x) :=
  exists_contMDiff_of_linearizationSymbol_eq_smul hu hf J 0 (by simpa using hJ)

end SeibergWitten.Cylinder

end
