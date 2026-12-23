/-
Functions with nonnegative integrals against nonnegative test functions.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Nonnegative densities

An integrable function on an open set is nonnegative almost everywhere if its integrals against
nonnegative continuous functions with compact support are nonnegative.

* `MeasureTheory.ae_nonneg_of_forall_integral_mul_nonneg`
-/

open Filter Metric Set Topology

namespace MeasureTheory

/-- An integrable function is nonnegative almost everywhere on an open set if its integrals against
nonnegative functions with compact support in this set are nonnegative. -/
theorem ae_nonneg_of_forall_integral_mul_nonneg {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {ρ : Measure X} [IsFiniteMeasure ρ] {U : Set X}
    (hU : IsOpen U) {g : X → ℝ} (hg : IntegrableOn g U ρ)
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U → (∀ x, 0 ≤ f x) →
      0 ≤ ∫ x, f x * g x ∂ρ) : ∀ᵐ x ∂ρ, x ∈ U → 0 ≤ g x := by
  have hK (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) : 0 ≤ ∫ x in K, g x ∂ρ := by
    obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hδ
    let f (n : ℕ) (x : X) : ℝ := thickenedIndicator (hu n).1 K x
    have h₁ (n : ℕ) : tsupport (f n) ⊆ cthickening δ K := by
      refine closure_minimal (fun x hx => ?_) isClosed_cthickening
      by_contra hxK
      exact hx (congrArg NNReal.toReal (thickenedIndicator_zero (hu n).1 K fun hxδ => hxK
        (thickening_subset_cthickening_of_le (hu n).2.le K hxδ)))
    have h₂ (n : ℕ) : 0 ≤ ∫ x in U, f n x * g x ∂ρ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (hδU (h₁ n hx')), zero_mul]]
      exact h _ (by fun_prop) (hK.cthickening.of_isClosed_subset (isClosed_tsupport _) (h₁ n))
        ((h₁ n).trans hδU) fun x => NNReal.coe_nonneg _
    refine ge_of_tendsto' (x := atTop) ?_ h₂
    rw [← inter_eq_self_of_subset_right hKU, ← setIntegral_indicator hK.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x => |g x|) (fun n =>
      AEStronglyMeasurable.mul (by fun_prop) hg.1) hg.abs (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · rw [norm_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      simpa [f] using thickenedIndicator_le_one (hu n).1 K x
    · have h₃ := tendsto_pi_nhds.1
        (thickenedIndicator_tendsto_indicator_closure (fun n => (hu n).1) hlim K) x
      rw [hK.isClosed.closure_eq] at h₃
      have h₄ := ((NNReal.tendsto_coe.2 h₃).mul_const (g x))
      by_cases hx : x ∈ K
      · simpa [hx, f] using h₄
      · simpa [hx, f] using h₄
  by_contra hn
  obtain ⟨g', hg', hgg⟩ := hg.1
  have hN : MeasurableSet (U ∩ {x | g' x < 0}) :=
    hU.measurableSet.inter (measurableSet_lt hg'.measurable measurable_const)
  have hpos : 0 < ρ (U ∩ {x | g' x < 0}) := by
    refine pos_iff_ne_zero.2 fun h0 => hn ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, (ae_restrict_iff' hU.measurableSet).1 hgg]
      with x h₁ h₂ hx
    rw [h₂ hx]
    exact not_lt.1 fun h₃ => h₁ ⟨hx, h₃⟩
  obtain ⟨K, hKN, hKc, hKρ⟩ := hN.exists_lt_isCompact hpos
  have h₁ := hK K hKc fun x hx => (hKN hx).1
  have h₂ : ∀ᵐ x ∂ρ.restrict K, g x < 0 := by
    refine (ae_restrict_iff' hKc.measurableSet).2 ?_
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hgg] with x hx hxK
    rw [hx (hKN hxK).1]
    exact (hKN hxK).2
  have h₃ : ∫ x in K, -g x ∂ρ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae (h₂.mono fun x hx => (neg_pos.2 hx).le))
    rw [integral_neg]
    exact neg_nonpos.2 h₁
  rw [integral_eq_zero_iff_of_nonneg_ae (h₂.mono fun x hx => (neg_pos.2 hx).le)
    (hg.mono_set fun x hx => (hKN hx).1).neg] at h₃
  refine hKρ.ne' (Measure.restrict_eq_zero.1 (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 ?_)))
  filter_upwards [h₂, h₃] with x h₄ h₅
  exact h₄.ne (neg_eq_zero.1 h₅)

end MeasureTheory
