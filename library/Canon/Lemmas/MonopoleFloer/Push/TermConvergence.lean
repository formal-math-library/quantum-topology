/-
Linearised equations whose terms of order zero converge at each time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineCompact
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Labels

/-!
# Convergence of the terms at each time

Let the terms of order zero of linearised equations over a cylinder be bounded and converge at each
time.  Then the equations converge on each section.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.tendsto_sliceTerm`: the terms on a section.
* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_line`: the equations.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

namespace MetricBundle

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : MetricBundle T V) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {b : ι → ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {C : ℝ}

/-- **Bounded slice terms which tend to zero** at each time tend to zero on each section. -/
theorem tendsto_sliceTerm (hC : ∀ᶠ i in l, ∀ t, ‖b i t‖ ≤ C)
    (hb : ∀ t, Tendsto (fun i => b i t) l (𝓝 0)) (f : Lp V 2 T.cylinder.volume) :
    Tendsto (fun i => F.sliceTerm (b i) f) l (𝓝 0) := by
  set g := F.sliceEquiv f
  have h1 (i : ι) : ‖F.sliceTerm (b i) f‖ ^ 2 = ∫ t, ‖b i t (g t)‖ ^ 2 := by
    rw [← F.sliceEquiv.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sliceEquiv_sliceTerm (b i) f] with t ht
    rw [ht, real_inner_self_eq_norm_sq]
  have h2 : Tendsto (fun i => ∫ t, ‖b i t (g t)‖ ^ 2) l (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => (C * ‖g t‖) ^ 2)
      (.of_forall fun i => ((Lp.aestronglyMeasurable _).congr
        (coeFn_sliceEquiv_sliceTerm (b i) f)).norm.pow 2) ?_ ?_ (.of_forall fun t => ?_)
    · filter_upwards [hC] with i hi
      refine .of_forall fun t => ?_
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) ((b i t).le_of_opNorm_le (hi t) _) 2
    · simp only [mul_pow]
      exact ((Lp.memLp g).integrable_norm_pow two_ne_zero).const_mul _
    · simpa using (((ContinuousLinearMap.apply ℝ _ (g t)).continuous.tendsto 0).comp
        (hb t)).norm.pow 2
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  simp only [integral_zero, ← h1] at h2
  simpa [Real.sqrt_sq (norm_nonneg _)] using h2.sqrt

end Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}

/-- Operators whose slice terms converge at each time converge on each section. -/
private theorem tendsto_lineOperator {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {b' : ι → ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ t, ‖b' i t - b t‖ ≤ C) (hb : ∀ t, Tendsto (fun i => b' i t) l (𝓝 (b t)))
    (v : F'.jets) : Tendsto (fun i => F.lineOperator F' γ L L' (b' i) v) l
      (𝓝 (F.lineOperator F' γ L L' b v)) := by
  have h1 := F.tendsto_sliceTerm (b := fun i => b' i - b) hC
    (fun t => by simpa using (hb t).sub_const (b t)) (L.compLpL 2 _ (F'.jetValue v))
  have h2 := ((L'.compLpL 2 Ψ.frame.cylinder.volume).continuous.tendsto 0).comp h1
  rw [map_zero] at h2
  exact tendsto_sub_nhds_zero_iff.1 (h2.congr fun i => (lineOperator_sub_apply b (b' i) v).symm)

end MetricBundle

end FurtherProofs.InstantonKnot

open FurtherProofs.InstantonKnot in
/-- **Equations whose terms converge** at each time converge on each section. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.tendsto_line {D : SliceDatum} {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {c : ℝ →ᵇ D.ZeroTerm} {c' : ι → ℝ →ᵇ D.ZeroTerm} {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ t, ‖c' i t - c t‖ ≤ C) (hc : ∀ t, Tendsto (fun i => c' i t) l (𝓝 (c t)))
    (v : D.spinc.pairs.jets) : Tendsto (fun i => D.line (c' i) v) l (𝓝 (D.line c v)) :=
  MetricBundle.tendsto_lineOperator (Ψ := D.metric.cylinderEnd 1 (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) hC hc v
