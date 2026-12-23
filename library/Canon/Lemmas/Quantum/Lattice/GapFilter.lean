/-
Filters that invert the Liouvillian outside a gap.
-/
import Canon.Lemmas.FurtherTheory.TailFilter
import Canon.Quantum.Lattice.KuboHall

/-!
# The filters at a gap

An odd weight of stretched exponential decay with transform `-i / ω` outside the gap, negated,
is a filter of the Kubo formula: the stretched exponential beats every inverse power. Up to null
sets the filters are the functions of tail integrals of the weights of the spectral flow.

* `Quantum.Lattice.exists_isGapFilter`: filters exist.
* `Quantum.Lattice.isGapFilter_iff_exists_isWeight`: they come from the spectral flow.
-/

open MeasureTheory Filter Asymptotics LatticeDynamics Real

namespace Quantum.Lattice

/-- Filters exist at every positive gap. -/
theorem exists_isGapFilter {γ : ℝ} (hγ : 0 < γ) : ∃ W : ℝ → ℝ, IsGapFilter γ W := by
  obtain ⟨W, -, hint, hfour, C, hC, c, hc, hdec⟩ := SpectralFlow.exists_inverting_weight_decay hγ
  refine ⟨fun t => -W t, hint.neg, fun n => ?_, fun ω hω => ?_⟩
  · obtain ⟨K, -, hK⟩ := exists_one_add_pow_mul_exp_neg_le n hc
    refine IsBigO.of_bound (C * K) ?_
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually (eventually_ge_atTop 1)]
      with t ht
    rw [Real.norm_eq_abs] at ht
    have ht0 : 0 < |t| := one_pos.trans_le ht
    rw [norm_neg, Real.norm_eq_abs, norm_inv, norm_pow, Real.norm_eq_abs, abs_abs]
    have hexp : exp (-c * |t| / log (2 + |t|) ^ 2) ≤ exp (-(c * logDampedExponent |t|)) := by
      rw [neg_mul, neg_div, mul_div_assoc]
      gcongr
      exact logDampedExponent_le_div_log_two_add (abs_nonneg t)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc |W t| * |t| ^ n ≤ C * exp (-(c * logDampedExponent |t|)) * (1 + |t|) ^ n := by
          refine mul_le_mul ((hdec t).trans (mul_le_mul_of_nonneg_left hexp hC.le))
            (pow_le_pow_left₀ (abs_nonneg t) (le_add_of_nonneg_left zero_le_one) n) (by positivity)
            (by positivity)
      _ = C * ((1 + |t|) ^ n * exp (-(c * logDampedExponent |t|))) := by ring
      _ ≤ C * K := by gcongr; exact hK _ (abs_nonneg t)
  · simp only [Complex.ofReal_neg, neg_mul, integral_neg, hfour ω hω, neg_div, neg_neg]

/-- **Filters and weights of the spectral flow.** At a positive gap a function that decays faster
than every inverse power is a filter exactly when it is almost everywhere the function of tail
integrals of a weight of the spectral flow with all moments. -/
theorem isGapFilter_iff_exists_isWeight {γ : ℝ} (hγ : 0 < γ) {W : ℝ → ℝ} :
    IsGapFilter γ W ↔ (∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹) ∧
      ∃ w : ℝ → ℝ, SpectralFlow.IsWeight γ w ∧ (∀ n : ℕ, Integrable fun t => |t| ^ n * |w t|) ∧
        W =ᵐ[volume] SpectralFlow.filter w := by
  refine ⟨fun h => ⟨h.decay, FurtherTheory.exists_isWeight_ae_eq hγ h.integrable h.decay
    h.transform⟩, fun ⟨hdec, w, hw, _, hae⟩ => ?_⟩
  obtain ⟨hint, -, htr⟩ := (FurtherTheory.isTailFilter_iff hγ).1 ⟨⟨w, hw, hae⟩, hdec⟩
  exact ⟨hint, hdec, htr⟩

end Quantum.Lattice
