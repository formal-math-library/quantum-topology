/-
Differentiation in time of an integral over a region of coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Differentiating an integral in time

* `Riemannian.Coord.hasDerivWithinAt_setIntegral`: for a function smooth in time and space that
  vanishes outside a compact part of the region, the derivative of the integral is the integral
  of the derivative, at each time of the interval, its ends included.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter

namespace Riemannian

namespace Coord

variable {n : ℕ} {I : Set ℝ} {U K : Set (Space n)} {Φ : ℝ → Space n → ℝ}

/-- In an interval with more than one point each point has a neighbourhood which is a
non-degenerate closed interval. -/
theorem exists_Icc_mem_nhdsWithin (hI : I.OrdConnected) (hI' : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    ∃ a b, a < b ∧ t ∈ Icc a b ∧ Icc a b ⊆ I ∧ Icc a b ∈ 𝓝[I] t := by
  classical
  set a := if h : ∃ c ∈ I, c < t then h.choose else t with ha
  set b := if h : ∃ c ∈ I, t < c then h.choose else t with hb
  have haI : a ∈ I ∧ a ≤ t := by
    rw [ha]
    split_ifs with h
    exacts [⟨h.choose_spec.1, h.choose_spec.2.le⟩, ⟨ht, le_rfl⟩]
  have hbI : b ∈ I ∧ t ≤ b := by
    rw [hb]
    split_ifs with h
    exacts [⟨h.choose_spec.1, h.choose_spec.2.le⟩, ⟨ht, le_rfl⟩]
  have hleft : ∃ a', a' < t ∧ ∀ s ∈ I, a' < s → a ≤ s := by
    by_cases h : ∃ c ∈ I, c < t
    · exact ⟨a, by rw [ha, dif_pos h]; exact h.choose_spec.2, fun s _ hs => hs.le⟩
    · exact ⟨t - 1, by linarith, fun s hs _ => by
        rw [ha, dif_neg h]
        exact not_lt.1 fun hlt => h ⟨s, hs, hlt⟩⟩
  have hright : ∃ b', t < b' ∧ ∀ s ∈ I, s < b' → s ≤ b := by
    by_cases h : ∃ c ∈ I, t < c
    · exact ⟨b, by rw [hb, dif_pos h]; exact h.choose_spec.2, fun s _ hs => hs.le⟩
    · exact ⟨t + 1, by linarith, fun s hs _ => by
        rw [hb, dif_neg h]
        exact not_lt.1 fun hlt => h ⟨s, hs, hlt⟩⟩
  refine ⟨a, b, ?_, ⟨haI.2, hbI.2⟩, hI.out haI.1 hbI.1, ?_⟩
  · obtain ⟨c, hc, hct⟩ := hI'.exists_ne t
    rcases lt_or_gt_of_ne hct with h | h
    · refine lt_of_lt_of_le ?_ hbI.2
      rw [ha, dif_pos ⟨c, hc, h⟩]
      exact (Exists.choose_spec (⟨c, hc, h⟩ : ∃ c ∈ I, c < t)).2
    · refine lt_of_le_of_lt haI.2 ?_
      rw [hb, dif_pos ⟨c, hc, h⟩]
      exact (Exists.choose_spec (⟨c, hc, h⟩ : ∃ c ∈ I, t < c)).2
  · obtain ⟨a', ha', hla⟩ := hleft
    obtain ⟨b', hb', hlb⟩ := hright
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha' hb')] with s hs hs'
    exact ⟨hla s hs hs'.1, hlb s hs hs'.2⟩

/-- A continuous function that vanishes outside a compact part of a region is integrable on it. -/
theorem integrableOn_of_eq_zero_outside (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : Space n → ℝ} (hf : ContinuousOn f U) (h0 : ∀ y ∈ U, y ∉ K → f y = 0) :
    IntegrableOn f U :=
  IntegrableOn.of_forall_sdiff_eq_zero ((hf.mono hKU).integrableOn_compact hK) hU.measurableSet
    fun y hy => h0 y hy.1 hy.2

/-- **Differentiation under the integral sign.** If `Φ` is smooth in time and space on `I × U` and
vanishes outside the compact set `K ⊆ U`, then the time derivative of `∫_U Φ` at a time of `I` is
the integral of the time derivative. -/
theorem hasDerivWithinAt_setIntegral (hI : I.OrdConnected) (hI' : I.Nontrivial) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => Φ p.1 p.2) (I ×ˢ U))
    (h0 : ∀ s ∈ I, ∀ y ∈ U, y ∉ K → Φ s y = 0) {t : ℝ} (ht : t ∈ I) {D : Space n → ℝ}
    (hD : ∀ y ∈ U, HasDerivWithinAt (fun s => Φ s y) (D y) I t) :
    HasDerivWithinAt (fun s => ∫ y in U, Φ s y) (∫ y in U, D y) I t := by
  obtain ⟨a, b, hab, htJ, hJI, hJ⟩ := exists_Icc_mem_nhdsWithin hI hI' ht
  set Ψ : ℝ × Space n → ℝ := fun p => Φ p.1 p.2
  have hud := uniqueDiffOn_interval_prod (U := U) hI hI' hU
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((hΦ.continuousOn_fderivWithin hud (by simp)).mono
      (Set.prod_mono hJI hKU) : ContinuousOn (fderivWithin ℝ Ψ (I ×ˢ U)) (Icc a b ×ˢ K))
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hcont : ∀ s ∈ I, ContinuousOn (Φ s) U := fun s hs =>
    (contDiffOn_slice hΦ hs).continuousOn
  have hint : ∀ s ∈ I, IntegrableOn (Φ s) U := fun s hs =>
    integrableOn_of_eq_zero_outside hU hK hKU (hcont s hs) (h0 s hs)
  have hlip : ∀ s ∈ Icc a b, ∀ y ∈ U, |Φ s y - Φ t y| ≤
      K.indicator (fun _ => max C 0 * ‖(((1 : ℝ), (0 : Space n)) : ℝ × Space n)‖) y * |s - t| := by
    intro s hs y hy
    by_cases hyK : y ∈ K
    · rw [Set.indicator_of_mem hyK]
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => Φ r y)
        (f' := fun r => fderivWithin ℝ Ψ (I ×ˢ U) (r, y) (1, 0)) (fun r hr => ?_) (fun r hr => ?_)
        (convex_Icc a b) htJ hs
      · have h1 : HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ (I ×ˢ U) (r, y)) (I ×ˢ U) (r, y) :=
          ((hΦ.differentiableOn (by simp)) (r, y) ⟨hJI hr, hy⟩).hasFDerivWithinAt
        have h2 : HasDerivWithinAt (fun r => (r, y)) ((1 : ℝ), (0 : Space n)) (Icc a b) r :=
          (hasDerivWithinAt_id r _).prodMk (hasDerivWithinAt_const r _ y)
        exact h1.comp_hasDerivWithinAt r h2 fun q hq => mk_mem_prod (hJI hq) hy
      · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul_of_nonneg_right ((hC (r, y) ⟨hr, hyK⟩).trans (le_max_left _ _))
          (norm_nonneg _)
    · rw [Set.indicator_of_notMem hyK, zero_mul, h0 s (hJI hs) y hy hyK, h0 t ht y hy hyK,
        sub_self, abs_zero]
  have hev : ∀ᶠ s in 𝓝[I \ {t}] t, s ∈ Icc a b ∧ s ≠ t := by
    filter_upwards [nhdsWithin_mono t sdiff_subset hJ, self_mem_nhdsWithin] with s hs hs'
    exact ⟨hs, fun h => hs'.2 h⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have key : Tendsto (fun s => ∫ y in U, slope (fun r => Φ r y) t s) (𝓝[I \ {t}] t)
      (𝓝 (∫ y in U, D y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (K.indicator fun _ => max C 0 * ‖(((1 : ℝ), (0 : Space n)) : ℝ × Space n)‖) ?_ ?_ ?_ ?_
    · filter_upwards [hev] with s hs
      refine ContinuousOn.aestronglyMeasurable ?_ hU.measurableSet
      simp only [slope_def_field]
      exact ((hcont s (hJI hs.1)).sub (hcont t ht)).div_const _
    · filter_upwards [hev] with s hs
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      rw [slope_def_field, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hs.2))]
      exact hlip s hs.1 y hy
    · exact ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator
        hK.measurableSet).integrableOn
    · filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      exact hasDerivWithinAt_iff_tendsto_slope.1 (hD y hy)
  refine key.congr' ?_
  filter_upwards [hev] with s hs
  simp only [slope_def_field]
  rw [integral_div, integral_sub (hint s (hJI hs.1)) (hint t ht)]

end Coord

end Riemannian
