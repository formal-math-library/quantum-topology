/-
The estimate of one piece of a glued linearised monopole operator.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Operator
import Canon.Lemmas.SeibergWitten.Cylinder.EndEstimate

/-!
# One piece of a split operator

Let a shared cut-off identify a part of a framed three-manifold `M` with a part of a model `N`
whose linearised operator is bounded below on jets supported there.  Cutting a jet of `M` off into
the model and glueing it back multiplies it by the square of the cut-off, and the result is bounded
by the image of the jet under the operator of `M`, up to the derivative of the cut-off and the
distance of the configurations times the `L²` norm of the jet.

## Main results

* `SeibergWitten.Cylinder.exists_norm_le_piece`: the estimate of a piece.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I x}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}

/-- **The estimate of a piece.**  Multiplication by the square of a shared cut-off is bounded by
the operator, if the model is bounded below on jets supported where the cut-off is. -/
theorem exists_norm_le_piece (h : IsSharedCutoff e j δ χ χ') (hj : IsFrameIdentification e' e j)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ∀ x ∈ j.source, direction he' u' x = direction he u (j x)) {c : M → C₇} {c' : N → C₇}
    {η : ℝ} (hη : 0 ≤ η) (hc : ∀ᵐ x ∂frameVolume e', χ x ≠ 0 → ‖c' x - c (j x)‖ ≤ η)
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hT : ∀ J, T J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c y).1 (c y).2 (J.1 y)))
    {T' : ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hT' : ∀ J, T' J =ᵐ[frameVolume e']
      fun x => tripleEquiv (linearizationSymbol he' u' x (c' x).1 (c' x).2 (J.1 x)))
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ J ∈ supportedJets he' (tsupport χ), ‖J‖ ≤ a * ‖T' J‖) :
    ∃ P : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he),
      (∀ J, ((P J).1 : M → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e] fun y =>
        ((χ' y * χ' y) • (J.1 y).1, fun i => (χ' y * χ' y) • (J.1 y).2 i +
          frameDeriv e i (fun z => χ' z * χ' z) y • (J.1 y).1)) ∧
      ∀ J, ‖P J‖ ≤
        (1 + δ) * a * (‖T J‖ + cutConstant * (δ + η) * ‖tripleIncl he J‖) := by
  obtain ⟨C, -, hC⟩ := hj.exists_cutJets (he := he) (he' := he') (V := V₈) h.contMDiff
    h.tsupport_subset h.nonneg h.abs_le_left (h.abs_frameDeriv_left_le hj)
  obtain ⟨G, hG, hG'⟩ := hj.symm.exists_cutJets (he := he') (he' := he) (V := V₈) h.contMDiff'
    h.tsupport_subset' h.nonneg h.abs_le h.abs_frameDeriv_le
  obtain ⟨D, hD, hD'⟩ := h.exists_cutLp (W := TripleSpace) hj
  refine ⟨G ∘L C, fun J => (hG' (C J)).trans
    (h.ae_glue_cutJet hj h.contMDiff' h.tsupport_subset' (hC J)), fun J => ?_⟩
  have hmem : C J ∈ supportedJets he' (tsupport χ) := by
    filter_upwards [hC J] with x hx hxs
    simp only [hx, image_eq_zero_of_notMem_tsupport hxs,
      frameDeriv_eq_zero_of_notMem_tsupport e' _ hxs, zero_smul, add_zero]
    rfl
  have hcomm := norm_linearization_cut_sub_le h hj hu hdir hη hc J (hC J) (hT' (C J)) (hT J)
    (hD' (T J))
  calc ‖(G ∘L C) J‖ ≤ (1 + δ) * ‖C J‖ :=
        (G.le_opNorm _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
    _ ≤ (1 + δ) * (a * (‖T J‖ + cutConstant * (δ + η) * ‖tripleIncl he J‖)) := by
        refine mul_le_mul_of_nonneg_left ((hbound _ hmem).trans
          (mul_le_mul_of_nonneg_left ?_ ha)) (by linarith [h.nonneg])
        exact (norm_le_norm_add_norm_sub' _ (D (T J))).trans
          (add_le_add ((D.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hD)) hcomm)
    _ = _ := by ring

end SeibergWitten.Cylinder
