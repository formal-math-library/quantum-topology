/-
The sign of a configuration of a closed manifold from a shifted turned start.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Shift
import Canon.Lemmas.SeibergWitten.TurnDefect.Parity

/-!
# Shifted starts on closed manifolds

On a closed framed manifold the sign of a configuration is the sign of a unit field times the
parity of the flow to it from a turned configuration with the whole defect and any multiple of
the fourfold scaling of the function.

## Main results

* `SeibergWitten.Cylinder.monopoleSign_eq_turnParity_mul_shift`: the rule.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory Module AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

attribute [local instance] holderTriple_four fact_one_le_four

/-- A small shift of the start of a segment with compact resolvents keeps a gap, and the parity
if the flow along the shift is even. -/
private theorem shift_closed {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j T T' : X →L[ℝ] 𝓗} {S S' : ℝ → X →L[ℝ] 𝓗} (P : 𝓗 →L[ℝ] 𝓗) (ε : ℝ)
    (hP : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫) (hS : S = lineMap T T')
    (hS' : S' = lineMap (T + (ε • P) ∘L j) T') (hc : ∀ s, SpectralFlow.CompactResolvent j (S s)) :
    ∃ g > 0, (∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent j (S' s) g) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent j (T + (a * ε) • (P ∘L j)) g) ∧
      (Continuous fun a : ℝ => T + (a * ε) • (P ∘L j)) ∧
      (Even (SpectralFlow.segmentFlow j (fun a : ℝ => T + (a * ε) • (P ∘L j)) 0 1) →
        (SpectralFlow.segmentFlow j S 0 1).negOnePow =
          (SpectralFlow.segmentFlow j S' 0 1).negOnePow) := by
  subst hS hS'
  have hg : 0 < 2 * ‖ε • P‖ + 1 := by positivity
  obtain ⟨hA, hE, hflow⟩ := SpectralFlow.GapResolvent.segmentFlow_shift hg
    (fun s _ => (hc s).gapResolvent _) (P := ε • P)
    (fun v w => by simp [real_inner_smul_left, real_inner_smul_right, hP]) (by linarith)
  have e : (fun a : ℝ => T + a • ((ε • P) ∘L j)) = fun a => T + (a * ε) • (P ∘L j) :=
    funext fun a => by rw [ContinuousLinearMap.smul_comp, smul_smul]
  refine ⟨_, half_pos hg, hA, fun a ha => congrFun e a ▸ hE a ha,
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const),
    fun hev => ?_⟩
  rw [hflow, e, Int.negOnePow_add, Int.negOnePow_even _ hev, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  {q : M → Fin 3 → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M] [T2Space M] in
/-- The derivatives of a smooth function along a frame are bounded on a closed manifold. -/
private theorem exists_bound_frameDeriv_two (he : IsLocalFrameOn I E ∞ e univ)
    {p r : M → Fin 3 → ℝ} (hp : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ p)
    (hr : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ r) :
    ∃ B : ℝ, (∀ i x, ‖frameDeriv e i p x‖ ≤ B) ∧ ∀ i x, ‖frameDeriv e i r x‖ ≤ B := by
  have hc : Continuous fun x => ∑ i, (‖frameDeriv e i p x‖ + ‖frameDeriv e i r x‖) :=
    continuous_finsetSum _ fun i _ =>
      ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hp).continuous.norm).add
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hr).continuous.norm
  obtain ⟨B, hB⟩ := (isCompact_univ.image hc).bddAbove
  have h : ∀ i x, ‖frameDeriv e i p x‖ + ‖frameDeriv e i r x‖ ≤ B := fun i x =>
    (Finset.single_le_sum (f := fun i => ‖frameDeriv e i p x‖ + ‖frameDeriv e i r x‖)
      (fun i _ => by positivity) (Finset.mem_univ i)).trans (hB (mem_image_of_mem _ (mem_univ x)))
  exact ⟨B, fun i x => (le_add_of_nonneg_right (norm_nonneg _)).trans (h i x),
    fun i x => (le_add_of_nonneg_left (norm_nonneg _)).trans (h i x)⟩

/-- **The sign of a configuration from a shifted turned start.** -/
theorem monopoleSign_eq_turnParity_mul_shift (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {ρ f : M → C₇}
    (hρ : Continuous ρ)
    (hρt : ∀ x, (ρ x).1 = (((ρ x).1.re : ℝ) : ℍ[ℝ]) ∧ ((ρ x).1 = 0 ∨ q x = direction he u x))
    {c : Configuration he} (hc : jetValueFour hE he C₇ c =ᵐ[frameVolume e] f) (ε : ℝ)
    (hρm : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hfm : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hA : MemLp (fun x => defectTerm he q x + ε • tripleScale 4) ∞ (frameVolume e)) :
    monopoleSign he u c = ((turnParity hE he hu hq *
        (SpectralFlow.segmentFlow (tripleIncl he)
          (perturbedSegment hρm hfm hA) 0 1).negOnePow : ℤˣ) : ℤ) ∧
      ∃ g > 0, ∀ s ∈ Icc (0 : ℝ) 1,
        SpectralFlow.GapResolvent (tripleIncl he) (perturbedSegment hρm hfm hA s) g := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := isFiniteMeasure_frameVolume he
  have hD : MemLp (defectTerm he q) ∞ (frameVolume e) := by
    have h := memLp_add_smul_tripleScale hA (-ε)
    exact h.ae_eq (ae_of_all _ fun x => by module)
  have hρ4 : MemLp ρ 4 (frameVolume e) :=
    hρ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : IsTurned he u q hρ4.toLp := by
    filter_upwards [hρ4.coeFn_toLp] with x hx
    rw [hx]
    exact hρt x
  have hfam := defectFamily_lineMap hE hu hq hρ4.coeFn_toLp hc hρm hfm hD
  have hseg : SpectralFlow.segmentFlow (tripleIncl he) (defectFamily hE he hu hq)
      (hρ4.toLp, 1) (jetValueFour hE he C₇ c, 0) =
        SpectralFlow.segmentFlow (tripleIncl he) (perturbedSegment hρm hfm hD) 0 1 :=
    SpectralFlow.segmentFlow_congr _ fun t => by
      rw [hfam t, lineMap_apply_ring', sub_zero, mul_one, add_zero]
  obtain ⟨g, hg, hgA, hgE, hcont, hpar⟩ := shift_closed (S := perturbedSegment hρm hfm hD)
    (S' := perturbedSegment hρm hfm hA) (lpScale (frameVolume e) 4) ε
    (fun v w => by rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_lpScale])
    rfl (perturbedSegment_shift hρm hfm hD ε hA)
    fun s => hfam s ▸ compactResolvent_defectFamily hE he hu hq hq1 _
  obtain ⟨B, hBn, hBq⟩ := exists_bound_frameDeriv_two he (contMDiff_direction he u hu.1 hu.2) hq
  have ht : IsTurnedPiece he u q ρ := fun x => by
    refine (hρt x).2.imp_right fun h => ⟨h, ?_⟩
    rw [(hρt x).1]
    exact Quaternion.coe_commutes _ _
  have hev := even_segmentFlow_turned_shift hu hq hq1 hBn hBq hD (convex_Icc (0 : ℝ) 1)
    (fun _ => hρm) (fun _ _ => ht) (fun a : ℝ => a * ε) hcont.continuousOn hg hgE
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  exact ⟨by rw [monopoleSign_eq_turnParity_mul hE he hu hq hq1 hp, hseg, hpar hev], g, hg, hgA⟩

end SeibergWitten.Cylinder

end
