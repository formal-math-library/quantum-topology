/-
The parity of a piece between configurations which carry the direction to a field without defect.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Shift

/-!
# Pieces without defect

When the defect of a unit field vanishes on a piece and the spinors of two configurations carry
the direction to the field, `ψ n = q ψ`, every configuration between them does, so the flow
between their operators is even and the parity of the segment is one.

## Main results

* `SeibergWitten.Cylinder.pieceParity_eq_one_of_intertwined`: the parity is one.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory Filter AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Multiples of a field which vanishes act by zero. -/
private theorem fieldMulL_smul_of_eq_zero {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : X → V →L[ℝ] W} (hA : ∀ x, A x = 0) {c : ℝ} (h : MemLp (fun x => c • A x) ∞ μ) :
    fieldMulL μ (fun x => c • A x) h = 0 := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  filter_upwards [coeFn_fieldMulL h J, Lp.coeFn_zero W 2 μ] with x h1 h2
  rw [h1, _root_.zero_apply, h2, hA x]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {q : M → Fin 3 → ℝ} {τ : M → ℝ} {ρ f : M → C₇}

/-- **The parity between configurations which carry the direction to a field without defect is
one.** -/
theorem pieceParity_eq_one_of_intertwined (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B) (hD : MemLp (defectTerm he q) ∞ (frameVolume e))
    (hD0 : ∀ x, defectTerm he q x = 0) {σ : ℝ} (hσ : σ ≠ 0)
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hρl : Tendsto ρ (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hρi : ∀ x, (ρ x).1 * imQ (direction he u x) = imQ (q x) * (ρ x).1)
    (hfi : ∀ x, (f x).1 * imQ (direction he u x) = imQ (q x) * (f x).1) :
    pieceParity he u (defectTerm he q) ρ f = 1 := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨g, hg, hgap⟩ :=
    exists_gap_perturbedSegment h hu hq hq1 hD (R := 0) (fun x _ => hD0 x) hσ hρ hf hρl hfl
  have hseg : ∀ s : ℝ, perturbedSegment hρ hf hD s = boundedLinearization he u
      (fun x => (1 - s) • ρ x + s • f x) (memLp_linearizationField_segment hρ hf s) +
        fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he := fun s => by
    rw [← perturbed_lineMap hρ hf hD s,
      fieldMulL_smul_of_eq_zero (V := TripleSpace) (W := TripleSpace) hD0]
    congr 1
    refine ContinuousLinearMap.ext fun J => Lp.ext ?_
    simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_apply]
    filter_upwards [coeFn_fieldMulL hD (tripleIncl he J),
      Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2
    rw [_root_.zero_apply, h1, h2, hD0 x]
    simp
  have hev := even_segmentFlow_intertwined_shift hu hq hq1 hdn hdq hD (convex_Icc (0 : ℝ) 1)
    (c := fun s x => (1 - s) • ρ x + s • f x) (memLp_linearizationField_segment hρ hf)
    (fun s _ x => by
      simp only [Prod.fst_add, Prod.smul_fst, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        hρi x, hfi x])
    (fun _ => 0)
    (lineMap_continuous.continuousOn.congr fun s _ => by
      simpa [perturbedSegment] using (hseg s).symm)
    hg (fun s hs => by simpa [← hseg s] using hgap s hs) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  rw [pieceParity_eq hρ hf hD]
  refine Int.negOnePow_even _ ?_
  convert hev using 2
  exact funext fun s => by simpa using hseg s

end SeibergWitten.Cylinder

end
