/-
The neck as a piece of a split linearised monopole operator.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedInverse.Glued
import Canon.Lemmas.SeibergWitten.Cylinder.ParallelEstimate
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.NeckBound

/-!
# The neck piece

A jet with compact support is bounded in `L²_1` by its image under the linearised operator as soon
as its value is, with a constant which only depends on bounds of the structure functions and of
the part of order zero on the support.  So the neck is a piece with a constant independent of its
length: over a region of parallel direction, such as one flat up to a rotation, near the constant
spinor `s ≠ 0` the constant depends on `s` and the bound of the structure functions alone.

## Main results

* `SeibergWitten.Cylinder.norm_le_of_parallel`: the bound in a region of parallel direction.
* `SeibergWitten.Cylinder.isModelPiece_parallel`: the neck is a piece.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The bound of a neck near the constant spinor `s` whose structure functions are at most `N`. -/
def neckConstant (s N : ℝ) : ℝ :=
  supportConstant N (parallelBound s N + exists_norm_potentialAt_le.choose) (4 / |s|)

/-- It is not negative. -/
theorem neckConstant_nonneg (s N : ℝ) : 0 ≤ neckConstant s N :=
  supportConstant_nonneg (add_nonneg (parallelBound_nonneg s N)
    exists_norm_potentialAt_le.choose_spec.1) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {c : M → C₇}
  {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}

variable [CompactSpace M]

omit [SigmaCompactSpace M] in
/-- **The bound in a region of parallel direction** near the constant spinor, with a constant
which depends on the spinor and the bound of the structure functions alone. -/
theorem norm_le_of_parallel
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hT : ∀ J, T J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c y).1 (c y).2 (J.1 y)))
    {U K : Set M} (hU : IsParallelRegion he u U) (hK : IsCompact K) (hKU : K ⊆ U) {s N η : ℝ}
    (hN : ∀ x ∈ U, ∀ i j k, |structureFunction he i j k x| ≤ N) (hs : s ≠ 0) (hη1 : η ≤ 1)
    (hη : cutConstant * η ≤ |s| / 4)
    (hc : ∀ᵐ x ∂frameVolume e, x ∈ K → ‖c x - ((s : ℍ[ℝ]), 0)‖ ≤ η)
    {J : ↥(frameSobolevJets V₈ he)} (hJ : J ∈ supportedJets he K) :
    ‖J‖ ≤ neckConstant s N * ‖T J‖ := by
  have := isFiniteMeasure_frameVolume he
  set cs : M → C₇ := fun _ => ((s : ℍ[ℝ]), 0)
  have hF := continuous_linearizationField (he := he) (c := cs) hu continuous_const
  obtain ⟨B, hB⟩ := (isCompact_range
    ((continuous_norm (E := V₈ →L[ℝ] TripleSpace)).comp hF)).bddAbove
  have hcs : MemLp (linearizationField he u cs) ∞ (frameVolume e) :=
    memLp_top_of_bound (f := linearizationField he u cs) hF.aestronglyMeasurable B
      (ae_of_all _ fun x => hB ⟨x, rfl⟩)
  obtain ⟨hP0, hP⟩ := exists_norm_potentialAt_le.choose_spec
  refine norm_le_of_value_le hT hU.isOpen hK hKU
    (add_nonneg (parallelBound_nonneg s N) hP0) hN ?_ hJ ?_
  · filter_upwards [hc] with x hx hxK
    have hsplit : linearizationField he u c x =
        linearizationField he u cs x + potentialAt (direction he u x) (c x - cs x) := by
      simp only [linearizationField, map_sub]
      abel
    rw [hsplit]
    refine (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add
      (norm_linearizationField_le_of_parallel (hU.isParallelAt x (hKU hxK)) s
        (hN x (hKU hxK))) ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ hP0 fun v =>
      (hP _ (norm_direction_le_one he u x) _ v).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hP0 ((hx hxK).trans hη1))
      (norm_nonneg _)
  · have h := mul_norm_tripleIncl_le_of_parallel hu hU hK hKU hcs hc hT hJ
    rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.2 hs)]
    nlinarith [mul_le_mul_of_nonneg_right hη (norm_nonneg (tripleIncl he J))]

omit [SigmaCompactSpace M] in
/-- **The neck is a piece**: a cut-off supported in a region of parallel direction where the
configuration is near the constant spinor. -/
theorem isModelPiece_parallel
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hT : ∀ J, T J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c y).1 (c y).2 (J.1 y)))
    {U : Set M} (hU : IsParallelRegion he u U) {ψ : M → ℝ} {δ : ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (h1 : ∀ y, |ψ y| ≤ 1) (hδ : 0 ≤ δ) (hd : ∀ i y, |frameDeriv e i ψ y| ≤ δ)
    (hψU : tsupport ψ ⊆ U) {s N η : ℝ}
    (hN : ∀ x ∈ U, ∀ i j k, |structureFunction he i j k x| ≤ N) (hs : s ≠ 0) (hη1 : η ≤ 1)
    (hη : cutConstant * η ≤ |s| / 4)
    (hc : ∀ᵐ x ∂frameVolume e, x ∈ tsupport ψ → ‖c x - ((s : ℍ[ℝ]), 0)‖ ≤ η) {η' : ℝ}
    (hη' : 0 ≤ η') :
    IsModelPiece he he u u (OpenPartialHomeomorph.ofSet univ isOpen_univ) δ ψ ψ c η'
      (neckConstant s N) :=
  isModelPiece_self hψ h1 hδ hd hη' hT fun _ hJ =>
    norm_le_of_parallel hu hT hU (isClosed_tsupport ψ).isCompact hψU hN hs hη1 hη hc hJ


end SeibergWitten.Cylinder
