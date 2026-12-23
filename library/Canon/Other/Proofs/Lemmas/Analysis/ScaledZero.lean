import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-!
# One zero after scaling

A function that rises through each of its zeros has one zero when it changes its sign. Near a
zero a map of class `C¹` read at a small scale is as near to its differential as we like, with
its derivative, so an open condition on the values and the derivatives of the differential along
a compact set holds at small scales.

## Main results

* `Canon.existsUnique_zero_of_hasDerivAt_pos`
* `Canon.eventually_scaled_mem`
-/

open Set Filter Topology Metric

namespace Canon

/-- A function with positive derivative at each zero and a change of sign has one zero. -/
theorem existsUnique_zero_of_hasDerivAt_pos {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hd : ∀ x ∈ Ioo a b, F x = 0 → HasDerivAt F (F' x) x)
    (hpos : ∀ x ∈ Ioo a b, F x = 0 → 0 < F' x) (ha : F a < 0) (hb : 0 < F b) :
    ∃! x, x ∈ Icc a b ∧ F x = 0 := by
  obtain ⟨x₀, hx₀, h0⟩ := intermediate_value_Icc hab hc ⟨ha.le, hb.le⟩
  have hin : ∀ x ∈ Icc a b, F x = 0 → x ∈ Ioo a b := fun x hx h =>
    ⟨hx.1.lt_of_ne fun e => (e ▸ ha).ne h, hx.2.lt_of_ne fun e => (e ▸ hb).ne' h⟩
  have hside : ∀ x ∈ Icc a b, F x = 0 →
      (∀ᶠ y in 𝓝[>] x, 0 < F y) ∧ ∀ᶠ y in 𝓝[<] x, F y < 0 := fun x hx h => by
    have hev := (hasDerivAt_iff_tendsto_slope.1 (hd x (hin x hx h) h)).eventually
      (lt_mem_nhds (hpos x (hin x hx h) h))
    constructor
    · filter_upwards [hev.filter_mono (nhdsWithin_mono x fun y hy => (mem_Ioi.1 hy).ne'),
        self_mem_nhdsWithin] with y hy (hxy : x < y)
      rw [slope_def_field, h, sub_zero] at hy
      exact (div_pos_iff_of_pos_right (sub_pos.2 hxy)).1 hy
    · filter_upwards [hev.filter_mono (nhdsWithin_mono x fun y hy => (mem_Iio.1 hy).ne),
        self_mem_nhdsWithin] with y hy (hxy : y < x)
      rw [slope_def_field, h, sub_zero] at hy
      rcases div_pos_iff.1 hy with h' | h'
      · linarith [h'.2]
      · exact h'.1
  have key : ∀ x₁ ∈ Icc a b, F x₁ = 0 → ∀ x₂ ∈ Icc a b, F x₂ = 0 → ¬ x₁ < x₂ :=
      fun x₁ h₁ h₁' x₂ h₂ h₂' hlt => by
    have hnn : Icc x₁ b ⊆ {y | 0 ≤ F y} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ h₁'.ge fun y hy => ?_
      · rw [inter_comm]
        exact (hc.mono (Icc_subset_Icc_left h₁.1)).preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_Ici
      · have hyI : y ∈ Icc a b := ⟨h₁.1.trans hy.2.1, hy.2.2.le⟩
        rcases (show 0 ≤ F y from hy.1).lt_or_eq with h | h
        · have hmem : ∀ᶠ z in 𝓝[>] y, z ∈ Icc a b := by
            filter_upwards [Ioo_mem_nhdsGT hy.2.2] with z hz using ⟨hyI.1.trans hz.1.le, hz.2.le⟩
          exact (((hc y hyI).tendsto.mono_left (le_inf nhdsWithin_le_nhds
            (le_principal_iff.2 hmem))).eventually (lt_mem_nhds h)).mono fun z hz => hz.le
        · exact (hside y hyI h.symm).1.mono fun z hz => hz.le
    obtain ⟨y, hy, hy'⟩ := ((hside x₂ h₂ h₂').2.and (Ioo_mem_nhdsLT hlt)).exists
    exact hy.not_ge (hnn ⟨hy'.1.le, hy'.2.le.trans h₂.2⟩)
  exact ⟨x₀, ⟨hx₀, h0⟩, fun y hy => le_antisymm (not_lt.1 (key x₀ hx₀ h0 y hy.1 hy.2))
    (not_lt.1 (key y hy.1 hy.2 x₀ hx₀ h0))⟩

/-- At small scales a map of class `C¹` that sends zero to zero has along a compact family of
values and velocities the open properties of its differential. -/
theorem eventually_scaled_mem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (hG : ContDiffAt ℝ 1 G 0) (h0 : G 0 = 0)
    {K : Set (E × E)} (hK : IsCompact K) {W : Set (F × F)} (hW : IsOpen W)
    (hKW : ∀ p ∈ K, (fderiv ℝ G 0 p.1, fderiv ℝ G 0 p.2) ∈ W) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ p ∈ K, (r⁻¹ • G (r • p.1), fderiv ℝ G (r • p.1) p.2) ∈ W := by
  set L := fderiv ℝ G 0
  obtain ⟨δ, hδ, hsub⟩ := (hK.image (f := fun p : E × E => (L p.1, L p.2))
    (by fun_prop)).exists_thickening_subset_open hW (image_subset_iff.2 hKW)
  obtain ⟨C, hC⟩ := hK.isBounded.subset_ball 0
  set D := max C 1
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbd : ∀ p ∈ K, ‖p.1‖ ≤ D ∧ ‖p.2‖ ≤ D := fun p hp => by
    have := (mem_ball_zero_iff.1 (hC hp)).le.trans (le_max_left C 1)
    exact ⟨(norm_fst_le p).trans this, (norm_snd_le p).trans this⟩
  have h1 : ∀ᶠ y in 𝓝 (0 : E), ‖G y - L y‖ ≤ δ / (2 * D) * ‖y‖ := by
    simpa [h0] using ((hG.differentiableAt (by simp)).hasFDerivAt.isLittleO.bound
      (show 0 < δ / (2 * D) by positivity))
  have h2 : ∀ᶠ y in 𝓝 (0 : E), ‖fderiv ℝ G y - L‖ ≤ δ / (2 * D) :=
    ((hG.continuousAt_fderiv (by simp)).tendsto.eventually
      (closedBall_mem_nhds L (show 0 < δ / (2 * D) by positivity))).mono fun y hy => by
      rwa [← dist_eq_norm]
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) (div_pos hρ hD)),
    self_mem_nhdsWithin] with r hr (hr0 : r ≠ 0) p hp
  rw [mem_ball_zero_iff, lt_div_iff₀ hD] at hr
  obtain ⟨hp1, hp2⟩ := hbd p hp
  have hn : ‖r • p.1‖ ≤ ‖r‖ * D := (norm_smul r p.1).le.trans (by gcongr)
  obtain ⟨hv, hder⟩ := hball (show dist (r • p.1) 0 < ρ by
    rw [dist_zero_right]; exact hn.trans_lt hr)
  refine hsub (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hp, ?_⟩)
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]
  constructor
  · calc ‖r⁻¹ • G (r • p.1) - L p.1‖ = ‖r‖⁻¹ * ‖G (r • p.1) - L (r • p.1)‖ := by
          rw [← norm_inv, ← norm_smul, smul_sub, map_smul, inv_smul_smul₀ hr0]
      _ ≤ ‖r‖⁻¹ * (δ / (2 * D) * (‖r‖ * D)) := by gcongr; exact hv.trans (by gcongr)
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  · calc ‖fderiv ℝ G (r • p.1) p.2 - L p.2‖ = ‖(fderiv ℝ G (r • p.1) - L) p.2‖ := rfl
      _ ≤ δ / (2 * D) * D := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ

end Canon
