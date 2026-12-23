/-
Shifts of the start of a piece parity which remove its kernel.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Segment
import Canon.Lemmas.SpectralFlow.SpectralGap.Perturbation
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Shifted starts

The sign rule on long necks asks starts without kernel, which turned starts need not be.  A small
multiple of the fourfold scaling of the function is a scalar in the halved formula, so it commutes
with the turn: it keeps the gap and the parity of a piece, and all but countably many such
multiples remove the kernel of the start.

## Main results

* `SeibergWitten.Cylinder.fieldMulL_add_smul_tripleScale`: the shifted field of order zero.
* `SeibergWitten.Cylinder.exists_gap_perturbedSegment`: the segment of a piece has a gap.
* `SeibergWitten.Cylinder.pieceParity_shift_eq`: shifts within the gap keep it and the parity.
* `SeibergWitten.Cylinder.exists_pieceParity_shift`: small shifts keep the gap and the parity.
* `SeibergWitten.Cylinder.countable_setOf_not_injective_shift`: the exceptional shifts.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory Filter AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A bounded field shifted by a constant, or scaled, is bounded. -/
private theorem memLp_shift {X W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : X → W} (hF : MemLp F ∞ μ) (w : W) (s : ℝ) :
    MemLp (fun x => F x + w) ∞ μ ∧ MemLp (fun x => s • F x) ∞ μ :=
  ⟨hF.add (memLp_top_const w), hF.const_smul s⟩

/-- A scaled symmetric map is symmetric, and a scaled vanishing map vanishes. -/
private theorem inner_smul_symm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {F : W →L[ℝ] W} (h : ∀ v w, ⟪F v, w⟫ = ⟪v, F w⟫) (s : ℝ) (v w : W) :
    ⟪(s • F) v, w⟫ = ⟪v, (s • F) w⟫ ∧ (F = 0 → s • F = 0) :=
  ⟨by simp [real_inner_smul_left, real_inner_smul_right, h], fun h0 => by rw [h0, smul_zero]⟩

/-- Sums with a multiple composed on the right. -/
private theorem add_smul_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Z) (D P : Y →L[ℝ] Z) (ι : X →L[ℝ] Y) (ε : ℝ) :
    B + (D + ε • P) ∘L ι = B + D ∘L ι + (ε • P) ∘L ι ∧ (ε • P) ∘L ι = ε • (P ∘L ι) :=
  ⟨by ext; simp; module, by ext; simp⟩

/-- A small shift of the start of a segment with a gap: both new segments keep half the gap, and
the parities agree if the flow along the shift is even. -/
private theorem shift_start {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j T T' : X →L[ℝ] 𝓗} {S S' : ℝ → X →L[ℝ] 𝓗} {g : ℝ} (hg : 0 < g) (P : 𝓗 →L[ℝ] 𝓗) (ε : ℝ)
    (hP : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫) (hPg : ‖ε • P‖ ≤ g / 2) (hS : S = lineMap T T')
    (hS' : S' = lineMap (T + (ε • P) ∘L j) T')
    (h : ∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent j (S s) g) :
    (∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent j (S' s) (g / 2)) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent j (T + (a * ε) • (P ∘L j)) (g / 2)) ∧
      (Continuous fun a : ℝ => T + (a * ε) • (P ∘L j)) ∧
      (Even (SpectralFlow.segmentFlow j (fun a : ℝ => T + (a * ε) • (P ∘L j)) 0 1) →
        (SpectralFlow.segmentFlow j S' 0 1).negOnePow =
          (SpectralFlow.segmentFlow j S 0 1).negOnePow) := by
  subst hS hS'
  obtain ⟨hA, hE, hflow⟩ := SpectralFlow.GapResolvent.segmentFlow_shift hg h
    (fun v w => (inner_smul_symm hP ε v w).1) hPg
  have e : (fun a : ℝ => T + a • ((ε • P) ∘L j)) = fun a => T + (a * ε) • (P ∘L j) :=
    funext fun a => by rw [ContinuousLinearMap.smul_comp, smul_smul]
  refine ⟨hA, fun a ha => congrFun e a ▸ hE a ha,
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const),
    fun hev => ?_⟩
  rw [hflow, e, Int.negOnePow_add, Int.negOnePow_even _ hev, one_mul]

/-- Small multiples of a map. -/
private theorem exists_norm_smul_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (w : W)
    {b : ℝ} (hb : 0 < b) : ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ → ‖ε • w‖ ≤ b := by
  refine ⟨b / (‖w‖ + 1), by positivity, fun ε hε => ?_⟩
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right hε (norm_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg w]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {q : M → Fin 3 → ℝ} {τ : M → ℝ}
  {A : M → TripleSpace →L[ℝ] TripleSpace}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [TopologicalSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- A bounded field shifted by a constant is bounded. -/
theorem memLp_add_smul_tripleScale {μ : Measure M} (hA : MemLp A ∞ μ) (ε : ℝ) :
    MemLp (fun x => A x + ε • tripleScale 4) ∞ μ :=
  (memLp_shift (W := TripleSpace →L[ℝ] TripleSpace) hA (ε • tripleScale 4) 1).1

omit [IsManifold I ∞ M] [TopologicalSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- **The shifted field** acts by the shifted map. -/
theorem fieldMulL_add_smul_tripleScale {μ : Measure M} (hA : MemLp A ∞ μ) (ε : ℝ)
    (h : MemLp (fun x => A x + ε • tripleScale 4) ∞ μ) :
    fieldMulL μ (fun x => A x + ε • tripleScale 4) h = fieldMulL μ A hA + ε • lpScale μ 4 := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  rw [_root_.add_apply, _root_.smul_apply]
  filter_upwards [coeFn_fieldMulL h J, coeFn_fieldMulL hA J, coeFn_lpScale 4 J,
    Lp.coeFn_add (fieldMulL μ A hA J) (ε • lpScale μ 4 J), Lp.coeFn_smul ε (lpScale μ 4 J)]
    with x h1 h2 h3 h4 h5
  rw [h4, Pi.add_apply, h5, Pi.smul_apply, h1, h2, h3]
  rfl

/-- The segment with a shifted field starts at the shifted operator. -/
theorem perturbedSegment_shift {ρ f : M → C₇}
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e)) (hA : MemLp A ∞ (frameVolume e))
    (ε : ℝ) (h : MemLp (fun x => A x + ε • tripleScale 4) ∞ (frameVolume e)) :
    perturbedSegment hρ hf h = lineMap
      (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he +
        (ε • lpScale (frameVolume e) 4) ∘L tripleIncl he)
      (boundedLinearization he u f hf) := by
  unfold perturbedSegment
  rw [fieldMulL_add_smul_tripleScale hA ε h, (add_smul_comp _ _ _ _ ε).1]

variable [T2Space M] [SigmaCompactSpace M] {ρ f : M → C₇}

/-- **The segment of a piece has a gap.** -/
theorem exists_gap_perturbedSegment (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    (hD : MemLp (defectTerm he q) ∞ (frameVolume e)) {R : ℝ}
    (hR : ∀ x, R < τ x → defectTerm he q x = 0) {σ : ℝ} (hσ : σ ≠ 0)
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hρl : Tendsto ρ (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0))) :
    ∃ g > 0, ∀ s ∈ Icc (0 : ℝ) 1,
      SpectralFlow.GapResolvent (tripleIncl he) (perturbedSegment hρ hf hD s) g := by
  have hm : ∀ s : ℝ, MemLp (fun x => (1 - s) • defectTerm he q x) ∞ (frameVolume e) :=
    fun s => (memLp_shift (W := TripleSpace →L[ℝ] TripleSpace) hD 0 (1 - s)).2
  obtain ⟨g, hg, hgap⟩ := exists_forall_gapResolvent_perturbed h hu
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun s x => (1 - s) • ρ x + s • f x) (σ := fun _ => σ)
    (fun s => memLp_linearizationField_segment hρ hf s) (fun _ _ => hσ) (fun s _ => by
      have hl := (hρl.const_smul (1 - s)).add (hfl.const_smul s)
      rwa [← add_smul, sub_add_cancel, one_smul] at hl)
    hm (fun s _ x v w => (inner_smul_symm (inner_defectTerm hq hq1 x) (1 - s) v w).1)
    (fun s _ => ⟨R, fun x hx =>
      (inner_smul_symm (inner_defectTerm hq hq1 x) (1 - s) 0 0).2 (hR x hx)⟩)
    (lineMap_continuous.continuousOn.congr fun s _ => perturbed_lineMap hρ hf hD s)
  exact ⟨g, hg, fun s hs => (congrArg (fun S => SpectralFlow.GapResolvent (tripleIncl he) S g)
    (perturbed_lineMap hρ hf hD s)).mp (hgap s hs)⟩

omit [SigmaCompactSpace M] in
/-- **A shift of the start by at most half the gap keeps half the gap and the parity.** -/
theorem pieceParity_shift_eq
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B) (hD : MemLp (defectTerm he q) ∞ (frameVolume e))
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (ht : IsTurnedPiece he u q ρ) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1,
      SpectralFlow.GapResolvent (tripleIncl he) (perturbedSegment hρ hf hD s) g)
    {ε : ℝ} (hε : ‖ε • lpScale (frameVolume e) 4‖ ≤ g / 2)
    (hA : MemLp (fun x => defectTerm he q x + ε • tripleScale 4) ∞ (frameVolume e)) :
    (∀ s ∈ Icc (0 : ℝ) 1,
      SpectralFlow.GapResolvent (tripleIncl he) (perturbedSegment hρ hf hA s) (g / 2)) ∧
      pieceParity he u (fun x => defectTerm he q x + ε • tripleScale 4) ρ f =
        pieceParity he u (defectTerm he q) ρ f := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨hgA, hgE, hcont, hpar⟩ := shift_start (S := perturbedSegment hρ hf hD)
    (S' := perturbedSegment hρ hf hA) hg (lpScale (frameVolume e) 4) ε
    (fun v w => by rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_lpScale]) hε
    rfl (perturbedSegment_shift hρ hf hD ε hA) hgap
  have hev := even_segmentFlow_turned_shift hu hq hq1 hdn hdq hD (convex_Icc (0 : ℝ) 1)
    (fun _ => hρ) (fun _ _ => ht) (fun a : ℝ => a * ε) hcont.continuousOn (half_pos hg) hgE
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  refine ⟨hgA, ?_⟩
  rw [pieceParity_eq hρ hf hA, pieceParity_eq hρ hf hD]
  exact hpar hev

/-- **Small shifts of the start keep the gap and the parity of a piece.** -/
theorem exists_pieceParity_shift (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B) (hD : MemLp (defectTerm he q) ∞ (frameVolume e))
    {R : ℝ} (hR : ∀ x, R < τ x → defectTerm he q x = 0) {σ : ℝ} (hσ : σ ≠ 0)
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hρl : Tendsto ρ (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (ht : IsTurnedPiece he u q ρ) :
    ∃ ε₀ > 0, ∃ g > 0, ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∀ hA : MemLp (fun x => defectTerm he q x + ε • tripleScale 4) ∞ (frameVolume e),
        (∀ s ∈ Icc (0 : ℝ) 1,
          SpectralFlow.GapResolvent (tripleIncl he) (perturbedSegment hρ hf hA s) g) ∧
        pieceParity he u (fun x => defectTerm he q x + ε • tripleScale 4) ρ f =
          pieceParity he u (defectTerm he q) ρ f := by
  obtain ⟨g, hg, hgap⟩ := exists_gap_perturbedSegment h hu hq hq1 hD hR hσ hρ hf hρl hfl
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_norm_smul_le (lpScale (frameVolume e) 4) (half_pos hg)
  exact ⟨ε₀, hε₀, g / 2, half_pos hg, fun ε hε hA =>
    pieceParity_shift_eq hu hq hq1 hdn hdq hD hρ hf ht hg hgap (hsmall ε hε) hA⟩

/-- **All but countably many shifts remove the kernel of the start.** -/
theorem countable_setOf_not_injective_shift
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e)) (hA : MemLp A ∞ (frameVolume e))
    (hsymm : ∀ a b, ⟪perturbedSegment hρ hf hA 0 a, tripleIncl he b⟫ =
      ⟪tripleIncl he a, perturbedSegment hρ hf hA 0 b⟫) :
    {ε : ℝ | ¬ Function.Injective
      (perturbedSegment hρ hf (memLp_add_smul_tripleScale hA ε) 0)}.Countable := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := isLocallyFiniteMeasure_frameVolume he
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  refine (SpectralFlow.countable_setOf_not_injective_add_smul
    (Q := lpScale (frameVolume e) 4) (T := perturbedSegment hρ hf hA 0)
    (injective_tripleIncl he) hsymm (fun v w => ?_) fun v hv => ?_).mono fun ε hε => ?_
  · rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_lpScale]
  · have h2 : lpScale (frameVolume e) 4 v =
        lpScale (frameVolume e) 2 (lpScale (frameVolume e) 2 v) := Lp.ext <| by
      filter_upwards [coeFn_lpScale 4 v, coeFn_lpScale 2 (lpScale (frameVolume e) 2 v),
        coeFn_lpScale 2 v] with x h1 h2 h3
      obtain ⟨w, hw⟩ := tripleEquiv.surjective (v x)
      rw [h1, h2, h3, ← hw]
      simp [← mul_assoc]
      norm_num
    rw [h2, ← ContinuousLinearMap.adjoint_inner_right, adjoint_lpScale, real_inner_self_eq_norm_sq]
    refine sq_pos_of_pos (norm_pos_iff.2 fun h0 => hv ?_)
    rw [← lpScale_lpScale (inv_mul_cancel₀ (two_ne_zero' ℝ)) v, h0, map_zero]
  · rw [Set.mem_ofPred_eq, perturbedSegment_shift hρ hf hA ε, lineMap_apply_zero,
      ContinuousLinearMap.smul_comp] at hε
    rwa [Set.mem_ofPred_eq, perturbedSegment, lineMap_apply_zero]

end SeibergWitten.Cylinder

end
