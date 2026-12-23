/-
Smoothness of weak solutions of the linearised monopole operator of a smooth configuration.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Smooth
import Canon.Lemmas.SeibergWitten.Cylinder.EndRegularity
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# Smoothness of weak solutions on a manifold which need not be compact

For a smooth configuration and a smooth field without zeros the part of order zero of the
linearised operator is smooth, so that a square integrable weak solution `(h, k)` solves weakly a
system of Dirac type with smooth coefficients: if `k` is smooth, so is `h`.

## Main results

* `SeibergWitten.Cylinder.contMDiff_linearizationField`: the part of order zero is smooth.
* `SeibergWitten.Cylinder.exists_contMDiff_ae_eq_of_weakSolution_field`: the same with a part of
  order zero.
* `SeibergWitten.Cylinder.exists_contMDiff_ae_eq_of_weakSolution`: weak solutions with smooth
  right hand side are smooth.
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
  {u : (x : M) → TangentSpace I x} {c : M → C₇}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The part of order zero is smooth for a smooth configuration and a nowhere zero field. -/
theorem contMDiff_linearizationField
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hc : ContMDiff I 𝓘(ℝ, C₇) ∞ c) :
    ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] TripleSpace) ∞ (linearizationField he u c) :=
  (contMDiff_baseAt he hu).add ((contMDiff_potentialAt he hu).clm_apply hc)

/-- **Smoothness with a part of order zero.**  Let `(h, k + Z h)` be a square integrable weak
solution of the operator of a smooth configuration on a sigma-compact manifold, `Z` a bounded
smooth field.  If `k` is almost everywhere equal to a smooth field, so is `h`. -/
theorem exists_contMDiff_ae_eq_of_weakSolution_field [T2Space M] [SigmaCompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    {h k : Lp TripleSpace 2 (frameVolume e)}
    {Z' : M → TripleSpace →L[ℝ] TripleSpace}
    (hZ's : ContMDiff I 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞ Z')
    (hZ'b : MemLp Z' ∞ (frameVolume e))
    (hweak : ∀ b, ⟪h, boundedLinearization he u c hc b⟫ =
      ⟪k, tripleIncl he b⟫ + ⟪fieldMulL (frameVolume e) Z' hZ'b h, tripleIncl he b⟫)
    {k₀ : M → TripleSpace} (hk₀ : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ k₀)
    (hk : k =ᵐ[frameVolume e] k₀) :
    ∃ h₀ : M → TripleSpace, ContMDiff I 𝓘(ℝ, TripleSpace) ∞ h₀ ∧ h =ᵐ[frameVolume e] h₀ := by
  set S : TripleSpace →L[ℝ] V₈ := (tripleEquiv.symm : TripleSpace →L[ℝ] V₈) ∘L halveFunction
  set Z : M → TripleSpace →L[ℝ] TripleSpace := fun x =>
    ContinuousLinearMap.adjoint (linearizationField he u c x ∘L S) ∘L halveFunction -
      halveFunction ∘L Z' x ∘L halveFunction
  have hadj : ContMDiff 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := TripleSpace) (F := TripleSpace)) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := TripleSpace) (F := TripleSpace)
      ).toLinearEquiv.toAddMonoidHom.toRealLinearMap
        (ContinuousLinearMap.adjoint).continuous).contMDiff
  have hZ : ContMDiff I 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞ Z :=
    ((hadj.comp ((contMDiff_linearizationField hu hcs).clm_comp
      (contMDiff_const (c := S)))).clm_comp (contMDiff_const (c := halveFunction))).sub
      ((contMDiff_const (c := halveFunction)).clm_comp
        (hZ's.clm_comp (contMDiff_const (c := halveFunction))))
  obtain ⟨q, hq, hhq⟩ := FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution he
    inner_frameClifford frameClifford_anticomm hZ (doubleFunction.comp_memLp' (Lp.memLp h))
    (halveFunction.contMDiff.comp hk₀) fun χ hχ hχc => by
      obtain ⟨b, hb⟩ := exists_jet_of_hasCompactSupport he (F := fun x => S (χ x))
        (S.contMDiff.comp hχ) (hχc.comp_left (g := S) (map_zero _))
      set h' := fieldMulL (frameVolume e) Z' hZ'b h
      have hbk := sub_eq_iff_eq_add.2 (hweak b)
      rw [L2.inner_def, L2.inner_def, L2.inner_def,
        ← integral_sub (L2.integrable_inner h (boundedLinearization he u c hc b))
          (L2.integrable_inner h' (tripleIncl he b))] at hbk
      refine Eq.trans (integral_congr_ae ?_) (hbk.trans (integral_congr_ae ?_))
      · filter_upwards [coeFn_boundedLinearization_eq hc b, hb, coeFn_tripleIncl he b,
          coeFn_fieldMulL hZ'b h] with x hx hbx hix hh'
        have e1 : (h' : M → TripleSpace) x = Z' x (h x) := hh'
        rw [hx, e1, hix, hbx, inner_add_right, principalCLM_apply, inner_sum, inner_sum,
          add_sub_assoc]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only
          rw [show frameDeriv e i (fun x => S (χ x)) x = S (frameDeriv e i χ x) from
            frameDeriv_clm_apply e i S (hχ.mdifferentiableAt (by simp))]
          simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.apply_symm_apply, doubleFunction_halveFunction]
          exact inner_doubleFunction _ _
        · simp only [Z, sub_apply, inner_sub_left, Function.comp_apply,
            ContinuousLinearMap.comp_apply, halveFunction_doubleFunction, inner_halveFunction]
          congr 1
          exact ContinuousLinearMap.adjoint_inner_left _ _ _
      · filter_upwards [coeFn_tripleIncl he b, hb, hk] with x hx hbx hkx
        rw [hx, hbx, hkx]
        simp only [S, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
        exact (inner_halveFunction _ _).symm
  refine ⟨fun x => halveFunction (q x), halveFunction.contMDiff.comp hq, ?_⟩
  filter_upwards [hhq] with x hx
  rw [← hx, Function.comp_apply, halveFunction_doubleFunction]

/-- **Smoothness.**  Let `(h, k)` be a square integrable weak solution of the operator of a
smooth configuration on a sigma-compact manifold.  If `k` is almost everywhere equal to a smooth
field, so is `h`. -/
theorem exists_contMDiff_ae_eq_of_weakSolution [T2Space M] [SigmaCompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    {h k : Lp TripleSpace 2 (frameVolume e)}
    (hweak : ∀ b, ⟪h, boundedLinearization he u c hc b⟫ = ⟪k, tripleIncl he b⟫)
    {k₀ : M → TripleSpace} (hk₀ : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ k₀)
    (hk : k =ᵐ[frameVolume e] k₀) :
    ∃ h₀ : M → TripleSpace, ContMDiff I 𝓘(ℝ, TripleSpace) ∞ h₀ ∧ h =ᵐ[frameVolume e] h₀ := by
  refine exists_contMDiff_ae_eq_of_weakSolution_field hu hcs hc (Z' := fun _ => 0) contMDiff_const
    (memLp_top_const (0 : TripleSpace →L[ℝ] TripleSpace)) (fun b => ?_) hk₀ hk
  rw [hweak b, left_eq_add, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_fieldMulL (memLp_top_const (0 : TripleSpace →L[ℝ] TripleSpace)) h]
    with x hx
  rw [hx]
  simp

end SeibergWitten.Cylinder

end
