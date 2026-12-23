/-
Values of jets on closed manifolds.
-/
import Canon.Lemmas.Manifold.FrameSobolevJetsClosed
import Canon.Lemmas.Manifold.SobolevEmbedding.Rellich
import Canon.Lemmas.SeibergWitten.CubeLinearization.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Values of jets on closed manifolds

* `SeibergWitten.jetValue`: the value of a jet in `L²`.
* `SeibergWitten.isCompactOperator_jetValue`: the compactness of Rellich.
* `SeibergWitten.isFiniteMeasure_frameVolume`: the volume of a frame on a closed manifold is finite.
* `SeibergWitten.secondCountableTopology_of_compact`: a closed manifold with finite-dimensional
  model is second countable.
* `SeibergWitten.coeFn_jetValue`: the value in `L²` is the value.
* `SeibergWitten.injective_jetValue`: a jet is determined by its value.
-/

open Set Filter Topology MeasureTheory Module Manifold
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [BoundarylessManifold I M] [T2Space M] in
/-- The volume of a frame on a closed manifold is finite. -/
theorem isFiniteMeasure_frameVolume (he : IsLocalFrameOn I E ∞ e univ) :
    IsFiniteMeasure (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact CompactSpace.isFiniteMeasure

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [Fintype ι] in
/-- A closed manifold with finite-dimensional model is second countable. -/
theorem secondCountableTopology_of_compact
    (_he : IsLocalFrameOn I E ∞ e univ) : SecondCountableTopology M := by
  have := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M

/-- The value of a jet of class `L²_1`, in `L²`. -/
def jetValue (he : IsLocalFrameOn I E ∞ e univ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ↥(frameSobolevJets V he) →L[ℝ] Lp V 2 (frameVolume e) :=
  (ContinuousLinearMap.fst ℝ V (ι → V)).compLpL 2 (frameVolume e) ∘L
    (frameSobolevJets V he).subtypeL

omit [T2Space M] [CompactSpace M] in
/-- The value in `L²` is the value. -/
theorem coeFn_jetValue (he : IsLocalFrameOn I E ∞ e univ) (J : ↥(frameSobolevJets V he)) :
    jetValue he V J =ᵐ[frameVolume e] fun x => (J.1 x).1 :=
  (ContinuousLinearMap.fst ℝ V (ι → V)).coeFn_compLp J.1

/-- A jet is determined by its value. -/
theorem injective_jetValue (he : IsLocalFrameOn I E ∞ e univ) :
    Function.Injective (jetValue he V) := by
  refine (injective_iff_map_eq_zero _).2 fun J hJ => frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J ?_
  have h := coeFn_jetValue he J
  rw [hJ] at h
  filter_upwards [h, Lp.coeFn_zero V 2 (frameVolume e)] with x hx hx0
  rw [← hx, hx0]
  rfl

/-- **Rellich**: the value in `L²` depends compactly on the jet. -/
theorem isCompactOperator_jetValue (he : IsLocalFrameOn I E ∞ e univ) :
    IsCompactOperator (jetValue he V) := by
  refine (isCompactOperator_iff_isCompact_closure_image_ball (jetValue he V).toLinearMap
    (zero_lt_one (α := ℝ))).2 (isCompact_iff_isSeqCompact.2 ?_)
  intro y hy
  have hnear : ∀ n : ℕ, ∃ J, ‖J‖ < 1 ∧ dist (y n) (jetValue he V J) < 1 / (n + 1) := fun n => by
    obtain ⟨w, ⟨J, hJ, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 (hy n) _ Nat.one_div_pos_of_nat
    exact ⟨J, mem_ball_zero_iff.1 hJ, hw⟩
  choose J hJ1 hJy using hnear
  set f : ℕ → M → V := fun n x => ((J n).1 x).1
  set g : ℕ → ι → M → V := fun n i x => ((J n).1 x).2 i
  have hle : ∀ {q : M → V} (n : ℕ), (∀ x, ‖q x‖ ≤ ‖((J n).1 : M → V × (ι → V)) x‖) →
      eLpNorm q 2 (frameVolume e) ≤ 1 := fun {q} n h => by
    refine (eLpNorm_mono h).trans ?_
    rw [← Lp.enorm_def, ← ofReal_norm, ENNReal.ofReal_le_one]
    exact (hJ1 n).le
  obtain ⟨φ, F, hφ, hF, hlim⟩ := SobolevEmbedding.exists_subseq_tendsto_eLpNorm he (f := f) (g := g)
    (fun n => (ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp (J n).1))
    (fun n i => ((ContinuousLinearMap.proj i : (ι → V) →L[ℝ] V).comp
      (ContinuousLinearMap.snd ℝ V (ι → V))).comp_memLp' (Lp.memLp (J n).1))
    (fun n i => (J n).2 i) (A := 1 + Fintype.card ι) fun n => by
      refine (add_le_add (hle n fun x => norm_fst_le _) (Finset.sum_le_sum fun i _ =>
        hle n fun x => (norm_le_pi_norm _ i).trans (norm_snd_le _))).trans (le_of_eq ?_)
      simp
  have hconv : Tendsto (fun n => jetValue he V (J (φ n))) atTop (𝓝 (hF.toLp F)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hlim.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [coeFn_jetValue he (J (φ n)), hF.coeFn_toLp] with x hx hx'
    rw [Pi.sub_apply, Pi.sub_apply, hx, hx']
  refine ⟨hF.toLp F, mem_closure_of_tendsto hconv (Eventually.of_forall fun n => ?_), φ, hφ, ?_⟩
  · exact mem_image_of_mem _ (mem_ball_zero_iff.2 (hJ1 (φ n)))
  · refine (tendsto_iff_of_dist ?_).2 hconv
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hJy (φ n)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop

end SeibergWitten
