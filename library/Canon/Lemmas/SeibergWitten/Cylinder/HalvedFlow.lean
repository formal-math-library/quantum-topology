/-
Halving the function does not change the flow of operators on triples.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndParity

/-!
# Flows in halved coordinates

The turns commute with the linearised operators only after the scaling of the function by one
half.  A family with a gap and the congruent family in these coordinates have one flow, and the
congruent family has a gap too.

## Main results

* `SeibergWitten.Cylinder.gapResolvent_halved`: the gap in halved coordinates.
* `SeibergWitten.Cylinder.segmentFlow_halved`: the same flow.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory ContinuousLinearMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- An affine path of maps is continuous. -/
private theorem continuous_affine_jets {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A B : X →L[ℝ] Y) {c : ℝ → ℝ} (hc : Continuous c) :
    Continuous fun θ => A + c θ • B :=
  continuous_const.add (hc.smul continuous_const)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The scalings down to one half are bijective on both spaces. -/
private theorem bijective_scale {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Function.Bijective (lpScale (frameVolume e) (1 - θ / 2)) ∧
      Function.Bijective (jetScale he (1 - θ / 2)) := by
  have h0 : (1 - θ / 2) ≠ 0 := by linarith [hθ.2]
  exact ⟨Function.bijective_iff_has_inverse.2 ⟨lpScale _ (1 - θ / 2)⁻¹,
      lpScale_lpScale (inv_mul_cancel₀ h0), lpScale_lpScale (mul_inv_cancel₀ h0)⟩,
    Function.bijective_iff_has_inverse.2 ⟨jetScale he (1 - θ / 2)⁻¹,
      jetScale_jetScale (inv_mul_cancel₀ h0), jetScale_jetScale (mul_inv_cancel₀ h0)⟩⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M]
  [BorelSpace M] in
/-- Down to one half the scaling loses at most a factor two. -/
private theorem norm_le_two_mul_lpScale {μ : Measure M} {c : ℝ} (hc : 2⁻¹ ≤ c)
    (v : Lp TripleSpace 2 μ) : ‖v‖ ≤ 2 * ‖lpScale μ c v‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_lpScale c v] with z hz
  rw [hz]
  exact norm_le_two_mul_norm_tripleScale hc _

variable [CompleteSpace ↥(frameSobolevJets V₈ he)]

/-- **The gap in halved coordinates.** -/
theorem gapResolvent_halved
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)} {g : ℝ}
    (hg : 0 < g) (h : SpectralFlow.GapResolvent (tripleIncl he) T g) :
    SpectralFlow.GapResolvent (tripleIncl he)
      (SpectralFlow.CompactResolvent.congruence T (lpScale (frameVolume e) (1 - 1 / 2))
        (jetScale he (1 - 1 / 2))) (g / 2 ^ 2) := by
  have hb := bijective_scale (e := e) (he := he) (θ := 1) ⟨zero_le_one, le_rfl⟩
  set Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
    ContinuousLinearEquiv.ofBijective (lpScale (frameVolume e) (1 - 1 / 2))
      (LinearMap.ker_eq_bot.2 hb.1.1) (LinearMap.range_eq_top.2 hb.1.2)
  set ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he) :=
    ContinuousLinearEquiv.ofBijective (jetScale he (1 - 1 / 2))
      (LinearMap.ker_eq_bot.2 hb.2.1) (LinearMap.range_eq_top.2 hb.2.2)
  refine h.congruence hg Φ ΦX (fun a => tripleIncl_jetScale _ a)
    (opNorm_le_bound _ zero_le_two fun v => ?_)
  exact (norm_le_two_mul_lpScale (c := 1 - 1 / 2) (by norm_num) (Φ.symm v)).trans
    (le_of_eq (congrArg (2 * ‖·‖) (Φ.apply_symm_apply v)))

/-- **Halving keeps the flow.** -/
theorem segmentFlow_halved {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Y → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)} {C : Set Y}
    (hC : Convex ℝ C) (hS : ContinuousOn S C) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ p ∈ C, SpectralFlow.GapResolvent (tripleIncl he) (S p) g) {x y : Y}
    (hx : x ∈ C) (hy : y ∈ C) :
    SpectralFlow.segmentFlow (tripleIncl he) (fun p => SpectralFlow.CompactResolvent.congruence
        (S p) (lpScale (frameVolume e) (1 - 1 / 2)) (jetScale he (1 - 1 / 2))) x y =
      SpectralFlow.segmentFlow (tripleIncl he) S x y := by
  have hcL : Continuous fun θ : ℝ => lpScale (frameVolume e) (1 - θ / 2) :=
    continuous_affine_jets _ _ (continuous_const.sub (continuous_id.div_const 2))
  have hcX : Continuous fun θ : ℝ => jetScale he (1 - θ / 2) :=
    continuous_affine_jets _ _ (continuous_const.sub (continuous_id.div_const 2))
  have h := SpectralFlow.GapResolvent.segmentFlow_congruence_path (j := tripleIncl he) hC hS hg
    hgap (fun θ => lpScale (frameVolume e) (1 - θ / 2)) (fun θ => jetScale he (1 - θ / 2))
    hcL.continuousOn hcX.continuousOn
    (fun θ hθ => bijective_scale hθ) (fun θ _ a => tripleIncl_jetScale _ a) two_pos
    (fun θ hθ => norm_le_two_mul_lpScale (by linarith [hθ.2])) hx hy
  have h1 : lpScale (frameVolume e) 1 =
      ContinuousLinearMap.id ℝ (Lp TripleSpace 2 (frameVolume e)) := by simp [lpScale]
  have h2 : jetScale he 1 = ContinuousLinearMap.id ℝ ↥(frameSobolevJets V₈ he) := by
    simp [jetScale]
  have h0 : ∀ p, SpectralFlow.CompactResolvent.congruence (S p) (lpScale (frameVolume e) 1)
      (jetScale he 1) = S p := fun p => by
    rw [h1, h2, SpectralFlow.CompactResolvent.congruence, adjoint_id]
    rfl
  simp only [zero_div, sub_zero, h0] at h
  exact h.symm

end SeibergWitten.Cylinder

end
