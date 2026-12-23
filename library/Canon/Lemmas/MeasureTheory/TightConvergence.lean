/-
Convergence of integrals from convergence almost everywhere, boundedness and tightness.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Convergence of integrals of a tight family

If functions tend almost everywhere to a function and for every `r` there is a set of finite
measure on which they are eventually bounded and off which their absolute integral is eventually
at most `r`, the limit is integrable and the integrals tend to its integral.

## Main results

* `MeasureTheory.integrable_and_tendsto_integral_of_tight`
-/

open Filter Set
open scoped Topology ENNReal

namespace MeasureTheory

variable {α ι E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

/-- **Convergence of the integrals of a tight family.** -/
theorem integrable_and_tendsto_integral_of_tight {f : ι → α → E} {g : α → E}
    (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (htight : ∀ r : ℝ, 0 < r → ∃ K : Set α, MeasurableSet K ∧ μ K < ⊤ ∧ ∃ B : ℝ,
      ∀ᶠ i in l, (∀ x ∈ K, ‖f i x‖ ≤ B) ∧ ∫⁻ x in Kᶜ, ‖f i x‖ₑ ∂μ ≤ ENNReal.ofReal r) :
    Integrable g μ ∧ Tendsto (fun i => ∫ x, f i x ∂μ) l (𝓝 (∫ x, g x ∂μ)) := by
  have hg : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae l hm hlim
  have hout : ∀ {r : ℝ} {K : Set α},
      (∀ᶠ i in l, ∫⁻ x in Kᶜ, ‖f i x‖ₑ ∂μ ≤ ENNReal.ofReal r) →
        ∫⁻ x in Kᶜ, ‖g x‖ₑ ∂μ ≤ ENNReal.ofReal r := fun {r K} h => by
    calc ∫⁻ x in Kᶜ, ‖g x‖ₑ ∂μ = ∫⁻ x in Kᶜ, liminf (fun i => ‖f i x‖ₑ) l ∂μ :=
          lintegral_congr_ae (by
            filter_upwards [ae_restrict_of_ae hlim] with x hx using hx.enorm.liminf_eq.symm)
      _ ≤ liminf (fun i => ∫⁻ x in Kᶜ, ‖f i x‖ₑ ∂μ) l :=
          lintegral_liminf_le' fun i => (hm i).enorm.restrict
      _ ≤ ENNReal.ofReal r := liminf_le_of_frequently_le' h.frequently
  have hin : ∀ {K : Set α} {B : ℝ}, MeasurableSet K → (∀ᶠ i in l, ∀ x ∈ K, ‖f i x‖ ≤ B) →
      ∀ᵐ x ∂μ.restrict K, ‖g x‖ ≤ B := fun {K B} hK h => by
    filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem hK] with x hx hxK
    exact le_of_tendsto hx.norm (h.mono fun i hi => hi x hxK)
  have hint : ∀ {h : α → E} {r B : ℝ} {K : Set α}, AEStronglyMeasurable h μ → MeasurableSet K →
      μ K < ⊤ → (∀ᵐ x ∂μ.restrict K, ‖h x‖ ≤ B) →
        ∫⁻ x in Kᶜ, ‖h x‖ₑ ∂μ ≤ ENNReal.ofReal r → Integrable h μ :=
      fun {h r B K} hh hK hfin hB hr => by
    have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hfin⟩
    have h1 : IntegrableOn h K μ := Integrable.of_bound hh.restrict B hB
    have h2 : IntegrableOn h Kᶜ μ :=
      ⟨hh.restrict, hr.trans_lt ENNReal.ofReal_lt_top⟩
    simpa using h1.union h2
  obtain ⟨K, hK, hfin, B, hev⟩ := htight 1 one_pos
  have hgi : Integrable g μ :=
    hint hg hK hfin (hin hK (hev.mono fun i h => h.1)) (hout (hev.mono fun i h => h.2))
  refine ⟨hgi, Metric.tendsto_nhds.2 fun e he => ?_⟩
  obtain ⟨K, hK, hfin, B, hev⟩ := htight (e / 4) (by linarith)
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hfin⟩
  have hKlim : Tendsto (fun i => ∫ x in K, f i x ∂μ) l (𝓝 (∫ x in K, g x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun i => (hm i).restrict)
      (hev.mono fun i h => (ae_restrict_mem hK).mono fun x hx => h.1 x hx)
      (integrable_const B) (ae_restrict_of_ae hlim)
  have hsmall : ∀ {h : α → E}, ∫⁻ x in Kᶜ, ‖h x‖ₑ ∂μ ≤ ENNReal.ofReal (e / 4) →
      ‖∫ x in Kᶜ, h x ∂μ‖ ≤ e / 4 := fun {h} hh =>
    (ENNReal.ofReal_le_ofReal_iff (by linarith)).1
      ((ofReal_norm _).trans_le ((enorm_integral_le_lintegral_enorm _).trans hh))
  filter_upwards [hev, Metric.tendsto_nhds.1 hKlim (e / 4) (by linarith)] with i hi hd
  have hfi : Integrable (f i) μ :=
    hint (hm i) hK hfin ((ae_restrict_mem hK).mono fun x hx => hi.1 x hx) hi.2
  rw [← integral_add_compl hK hfi, ← integral_add_compl hK hgi, dist_eq_norm, add_sub_add_comm]
  have h1 := hsmall hi.2
  have h2 := hsmall (hout (hev.mono fun i h => h.2))
  rw [dist_eq_norm] at hd
  calc _ ≤ ‖(∫ x in K, f i x ∂μ) - ∫ x in K, g x ∂μ‖ +
        ‖(∫ x in Kᶜ, f i x ∂μ) - ∫ x in Kᶜ, g x ∂μ‖ := norm_add_le _ _
    _ < e / 4 + (e / 4 + e / 4) :=
        add_lt_add_of_lt_of_le hd ((norm_sub_le _ _).trans (add_le_add h1 h2))
    _ ≤ e := by linarith

end MeasureTheory
