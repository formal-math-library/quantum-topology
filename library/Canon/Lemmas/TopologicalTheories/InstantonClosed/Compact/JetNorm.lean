/-
Constant maps and differences in the jet norms along a frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameJet

/-!
# Complements on jet norms

A pointwise bound gives a bound in square mean, a constant linear map multiplies every jet norm by
at most its norm, and the jet norms of a difference are bounded by those of its terms.

* `FarTopology.InstantonClosed.meanNorm_le_mul`: pointwise bounds.
* `FarTopology.InstantonClosed.jetNorm_clm_le`: constant linear maps.
* `FarTopology.InstantonClosed.jetNorm_sub_le`: differences.
-/

open scoped Manifold ContDiff
open Set MeasureTheory Manifold

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {F : Type*} [NormedAddCommGroup F]
  {G : Type*} [NormedAddCommGroup G]

/-- A continuous function is integrable for the volume of a frame. -/
theorem integrable_of_continuous (he : IsLocalFrameOn I E ∞ e univ) {h : M → F}
    (hh : Continuous h) : Integrable h (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact hh.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- A pointwise bound bounds the square mean. -/
theorem meanNorm_le_mul (he : IsLocalFrameOn I E ∞ e univ) {f : M → F} {g : M → G}
    (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    meanNorm e f ≤ C * meanNorm e g := by
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memLp_two_of_continuous he hg).eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ h) 2)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  rfl

variable [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- A constant linear map multiplies the jet norms by at most its norm. -/
theorem jetNorm_clm_le (he : IsLocalFrameOn I E ∞ e univ) (L : F →L[ℝ] G) :
    ∀ (m : ℕ) {u : M → F}, ContMDiff I 𝓘(ℝ, F) ∞ u →
      jetNorm e m (fun x => L (u x)) ≤ ‖L‖ * jetNorm e m u
  | 0, _, hu => meanNorm_le_mul he hu.continuous (norm_nonneg L) fun x => L.le_opNorm _
  | m + 1, u, hu => by
    have h : ∀ i, frameDeriv e i (fun x => L (u x)) = fun x => L (frameDeriv e i u x) := fun i =>
      funext fun x => frameDeriv_clm_apply e i L (hu.mdifferentiableAt (by simp))
    simp only [jetNorm, h, mul_add, Finset.mul_sum]
    exact add_le_add (meanNorm_le_mul he hu.continuous (norm_nonneg L) fun x => L.le_opNorm _)
      (Finset.sum_le_sum fun i _ => jetNorm_clm_le he L m (contMDiff_frameDeriv' he i hu))

/-- The jet norms of a difference. -/
theorem jetNorm_sub_le (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ) {u v : M → F}
    (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) (hv : ContMDiff I 𝓘(ℝ, F) ∞ v) :
    jetNorm e m (u - v) ≤ jetNorm e m u + jetNorm e m v := by
  have h := jetNorm_clm_le he (-ContinuousLinearMap.id ℝ F) m hv
  have hn : ‖-ContinuousLinearMap.id ℝ F‖ ≤ 1 := by
    rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
  rw [sub_eq_add_neg]
  refine (jetNorm_add_le he m hu hv.neg).trans (add_le_add le_rfl (h.trans ?_))
  exact mul_le_of_le_one_left (jetNorm_nonneg m v) hn

end FarTopology.InstantonClosed

end
