/-
The volume of tubes about the zeros of a regular function.
-/
import Canon.Lemmas.Manifold.FrameVolumeImageBelow
import Canon.Lemmas.Manifold.FrameVolumeImageBound
import Canon.Lemmas.Manifold.SubmersionChart
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume of tubes

Let `f` be a function on a manifold with values in a space of dimension `m`, and let the derivative
be surjective at a zero `p`. Near `p` the volume of the set where `f` is within `r` of a given small
vector is comparable to `r ^ m`.

## Main results

* `Manifold.exists_frameVolume_tube_le`: the bound from above.
* `Manifold.exists_le_frameVolume_tube`: the bound from below.
-/

open Function Metric Module MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace K M]
  [IsManifold J ∞ M] [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace J x} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (he : IsLocalFrameOn J F ∞ e univ) {f : M → E}
  (hf : ContMDiff J 𝓘(ℝ, E) ∞ f) {p : M} (h0 : f p = 0)
  (hs : Surjective (mfderiv J 𝓘(ℝ, E) f p))

include hf h0 hs

omit [MeasurableSpace F] [BorelSpace F] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Coordinates near a regular point, one of which is the function. -/
private theorem exists_chart : ∃ (k : ℕ) (_ : F ≃L[ℝ] EuclideanSpace ℝ (Fin k) × E)
    (j : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k) × E)), p ∈ j.source ∧
      (j p).2 = 0 ∧ (∀ q ∈ j.source, (j q).2 = f q) ∧
      ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × E) ∞ j j.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × E) J ∞ j.symm j.target := by
  obtain ⟨P, j, hp, -, -, hj, hj1, hj2⟩ := exists_submersionChart hf hs
  have h1 (q : M) (hq : q ∈ j.source) : (j q).2 = f q := congrArg Prod.snd (hj q hq)
  let D : F →L[ℝ] E := mfderiv J 𝓘(ℝ, E) f p
  have h2 := LinearMap.finrank_le_finrank_of_surjective (f := (D : F →ₗ[ℝ] E)) hs
  exact ⟨_, .ofFinrankEq (by simp [h2]), j, hp, (h1 p hp).trans h0, h1, hj1, hj2⟩

include he

/-- **The volume of tubes from above.** -/
theorem exists_frameVolume_tube_le : ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0, ∃ r₀ > 0, ∀ r, 0 ≤ r → r ≤ r₀ →
    frameVolume e {q ∈ U | ‖f q‖ ≤ r} ≤ C * ENNReal.ofReal (r ^ finrank ℝ E) := by
  borelize E
  obtain ⟨k, T, j, hp, hp0, hjf, hj1, hj2⟩ := exists_chart hf h0 hs
  obtain ⟨δ, hδ, hδj⟩ := nhds_basis_closedBall.mem_iff.1 (j.open_target.mem_nhds (j.map_source hp))
  set ν := (finBasis ℝ E).addHaar
  obtain ⟨C, hC, h1⟩ := exists_frameVolume_image_le he ((volume : Measure _).prod ν) T
    (isCompact_closedBall (j p) δ)
    fun q hq => hj2.contMDiffAt (j.open_target.mem_nhds (hδj hq))
  have h2 : C * (volume (closedBall (j p).1 δ) * ν (ball 0 1)) ≠ ⊤ := ENNReal.mul_ne_top hC
    (ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_ball_lt_top.ne)
  refine ⟨j.source ∩ j ⁻¹' closedBall (j p) δ, Filter.inter_mem (j.open_source.mem_nhds hp)
    ((j.continuousAt hp).preimage_mem_nhds (closedBall_mem_nhds _ hδ)),
    (C * (volume (closedBall (j p).1 δ) * ν (ball 0 1))).toNNReal, δ, hδ, fun r hr hrδ => ?_⟩
  have h3 : closedBall (j p) δ = closedBall (j p).1 δ ×ˢ closedBall 0 δ := by
    rw [closedBall_prod_same, ← hp0]
  calc _ ≤ frameVolume e (j.symm '' (closedBall (j p).1 δ ×ˢ closedBall 0 r)) := by
        refine measure_mono fun q hq => ⟨j q, ⟨?_, ?_⟩, j.left_inv hq.1.1⟩
        · exact (h3 ▸ hq.1.2 : j q ∈ closedBall (j p).1 δ ×ˢ closedBall 0 δ).1
        · rw [hjf q hq.1.1, mem_closedBall_zero_iff]
          exact hq.2
    _ ≤ C * (volume.prod ν) (closedBall (j p).1 δ ×ˢ closedBall 0 r) :=
        h1 _ (h3 ▸ prod_mono subset_rfl (closedBall_subset_closedBall hrδ))
          ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    _ = _ := by
        rw [Measure.prod_prod, Measure.addHaar_closedBall _ _ hr, ENNReal.coe_toNNReal h2]
        ring

/-- **The volume of tubes from below.** -/
theorem exists_le_frameVolume_tube {W : Set M} (hW : W ∈ 𝓝 p) : ∃ C : ℝ≥0, ∃ r₀ > 0, ∀ r z, 0 ≤ r →
    r ≤ r₀ → ‖z‖ ≤ r₀ →
      ENNReal.ofReal (r ^ finrank ℝ E) ≤ C * frameVolume e {q ∈ W | ‖f q - z‖ ≤ r} := by
  borelize E
  obtain ⟨k, T, j, hp, hp0, hjf, hj1, hj2⟩ := exists_chart hf h0 hs
  set ν := (finBasis ℝ E).addHaar
  obtain ⟨U, hU, C, h1⟩ := exists_nhds_le_frameVolume_image he ((volume : Measure _).prod ν) T
    hj1 hj2 hp
  have hV : U ∩ (j.target ∩ j.symm ⁻¹' W) ∈ 𝓝 (j p) :=
    Filter.inter_mem hU (Filter.inter_mem (j.open_target.mem_nhds (j.map_source hp))
      ((j.continuousAt_symm (j.map_source hp)).preimage_mem_nhds (by rwa [j.left_inv hp])))
  obtain ⟨δ, hδ, hδj⟩ := nhds_basis_closedBall.mem_iff.1 hV
  have h3 : closedBall (j p) δ = closedBall (j p).1 δ ×ˢ closedBall 0 δ := by
    rw [closedBall_prod_same, ← hp0]
  set V := volume (closedBall (j p).1 δ) * ν (ball 0 1)
  have hV0 : V ≠ 0 :=
    mul_ne_zero (measure_closedBall_pos _ _ hδ).ne' (measure_ball_pos _ _ one_pos).ne'
  have hV1 : V ≠ ⊤ := ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_ball_lt_top.ne
  refine ⟨V.toNNReal⁻¹ * C, δ / 2, half_pos hδ, fun r z hr hrδ hz => ?_⟩
  have h4 : closedBall (j p).1 δ ×ˢ closedBall z r ⊆ closedBall (j p) δ := by
    rw [h3]
    refine prod_mono subset_rfl (closedBall_subset_closedBall' ?_)
    rw [dist_zero_right]
    linarith
  have h5 : ENNReal.ofReal (r ^ finrank ℝ E) * V ≤ C * frameVolume e {q ∈ W | ‖f q - z‖ ≤ r} := by
    calc _ = (volume.prod ν) (closedBall (j p).1 δ ×ˢ closedBall z r) := by
          rw [Measure.prod_prod, Measure.addHaar_closedBall _ _ hr]
          ring
      _ ≤ C * frameVolume e (j.symm '' (closedBall (j p).1 δ ×ˢ closedBall z r)) :=
          h1 _ (h4.trans (hδj.trans inter_subset_left))
            ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      _ ≤ _ := by
          gcongr
          rintro _ ⟨q, hq, rfl⟩
          have h6 := (hδj (h4 hq)).2
          refine ⟨h6.2, ?_⟩
          rw [← hjf _ (j.map_target h6.1), j.right_inv h6.1, ← dist_eq_norm]
          exact hq.2
  rw [ENNReal.coe_mul, ENNReal.coe_inv (by simp [ENNReal.toNNReal_eq_zero_iff, hV0, hV1]),
    ENNReal.coe_toNNReal hV1, mul_assoc, mul_comm V⁻¹, ← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (.inl hV0) (.inl hV1)).2 h5

end Manifold
