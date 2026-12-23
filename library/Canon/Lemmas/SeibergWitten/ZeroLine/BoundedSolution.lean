/-
Bounded weak solutions of quadratic systems of Dirac type are smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.LocalGain

/-!
# Regularity of bounded solutions

In dimension four a locally bounded weak solution `v` of `∑ k, γ k (e k v) + Z v + q (v, v) = κ` is
smooth, if the symbol `γ` is of Dirac type and the field `Z` and the right side `κ` are smooth.

## Main result

* `SeibergWitten.ZeroLine.exists_contMDiff_of_isWeakSolution`.
-/

open Manifold MeasureTheory Module FurtherProofs FurtherProofs.InstantonKnot
open PropertyP (IsDiracSymbol IsWeakSolution)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e Set.univ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
/-- Locally bounded functions are locally square integrable. -/
private theorem memLocFrameL2Sobolev_zero (he : IsLocalFrameOn I E ∞ e Set.univ) {f : M → V}
    (hf : AEStronglyMeasurable f (frameVolume e))
    (hB : ∀ K : Set M, IsCompact K → ∃ B : ℝ, ∀ᵐ x ∂frameVolume e, x ∈ K → ‖f x‖ ≤ B) :
    MemLocFrameL2Sobolev he 0 f := fun θ hθ hθc => by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨B, hB⟩ := hB _ hθc.isCompact
  refine (hθ.continuous.memLp_of_hasCompactSupport (p := 2) hθc).of_le_mul (c := B)
    (hθ.continuous.aestronglyMeasurable.smul hf) ?_
  filter_upwards [hB] with x hxB
  rw [norm_smul, mul_comm]
  by_cases hx : x ∈ tsupport θ
  · exact mul_le_mul_of_nonneg_right (hxB hx) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Regularity** of locally bounded solutions. -/
theorem exists_contMDiff_of_isWeakSolution (hE : finrank ℝ E = 4) {γ : ι → V →L[ℝ] W}
    (hγ : IsDiracSymbol γ) {Z : M → V →L[ℝ] W} (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z)
    (q : V →L[ℝ] V →L[ℝ] W) {κ : M → W} (hκ : ContMDiff I 𝓘(ℝ, W) ∞ κ) {v : M → V}
    (hv : AEStronglyMeasurable v (frameVolume e))
    (hB : ∀ K : Set M, IsCompact K → ∃ B : ℝ, ∀ᵐ x ∂frameVolume e, x ∈ K → ‖v x‖ ≤ B)
    (h : IsWeakSolution he γ v fun x => κ x - (Z x (v x) + q (v x) (v x))) :
    ∃ w : M → V, ContMDiff I 𝓘(ℝ, V) ∞ w ∧ v =ᵐ[frameVolume e] w := by
  have h0 : MemLocFrameL2Sobolev he 0 v := memLocFrameL2Sobolev_zero he hv hB
  have h0' : MemLocFrameL2Sobolev he 0 fun x => κ x - (Z x (v x) + q (v x) (v x)) := by
    refine memLocFrameL2Sobolev_zero he (hκ.continuous.aestronglyMeasurable.sub
      (((ContinuousLinearMap.id ℝ (V →L[ℝ] W)).aestronglyMeasurable_comp₂
        hZ.continuous.aestronglyMeasurable hv).add (q.aestronglyMeasurable_comp₂ hv hv)))
      fun K hK => ?_
    obtain ⟨B, hB⟩ := hB K hK
    have h1 : Continuous fun a : M × V => κ a.1 - (Z a.1 a.2 + q a.2 a.2) :=
      (hκ.continuous.comp continuous_fst).sub (((hZ.continuous.comp continuous_fst).clm_apply
        continuous_snd).add ((q.continuous.comp continuous_snd).clm_apply continuous_snd))
    obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : V) B)).exists_bound_of_continuousOn
      h1.continuousOn
    exact ⟨C, hB.mono fun x hxB hx => hC (x, v x) ⟨hx, mem_closedBall_zero_iff.2 (hxB hx)⟩⟩
  -- the first derivatives
  have h1 : MemLocFrameL2Sobolev he 1 v := memLocFrameL2Sobolev_one_of_isWeakSolution hE hγ 0
    (memLocFrameL2Sobolev_of_contMDiff he 1 (contMDiff_const (c := (0 : V)))) v _ h0 h0'
    (by simpa using h)
  obtain ⟨v', hv'⟩ := PropertyP.exists_isLocalJet h1
  have h2 : (fun x => ∑ k, γ k (v' k x)) =ᵐ[frameVolume e]
      fun x => κ x - (Z x (v x) + q (v x) (v x)) :=
    (PropertyP.isWeakSolution_of_isWeakFrameDeriv γ h1.locallyIntegrable
      hv'.isWeakFrameDeriv).ae_eq h (locallyIntegrable_finsetSum _ fun k _ =>
        ((hv'.isWeakFrameDeriv k).clm_comp (γ k)).locallyIntegrable) h0'.locallyIntegrable
  -- all derivatives
  have h3 (k : ℕ) : MemLocFrameL2Sobolev he (k + 1) v := by
    induction k with
    | zero => exact h1
    | succ k ih =>
      exact memLocFrameL2Sobolev_succ_of_isLocalJet hE hγ hZ q hv' h2 ih
        (memLocFrameL2Sobolev_of_contMDiff he _ hκ)
  exact exists_contMDiff_ae_eq_of_forall_memLocFrameL2Sobolev he fun k => (h3 k).of_succ

end SeibergWitten.ZeroLine
