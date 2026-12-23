/-
The distance of a pair of functions from the translations of a vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.LinearEstimate

/-!
# The distance from the translations of a vortex

For a vortex of degree one the linearised equation bounds the distance of a pair of test functions
from the multiples of the variation under translations.

## Main result

* `SeibergWitten.PlaneVortex.IsVortex.exists_integral_norm_sub_smul_le`: the bound.
-/

open MeasureTheory SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α : ℂ → ℂ}

/-- **The linearised vortex equation** bounds the distance from the multiples of the variation under
translations. -/
theorem IsVortex.exists_integral_norm_sub_smul_le (h : IsVortex κ q α) (hκ : 0 < κ)
    (hd : ∫ z, κ * (1 - ‖α z‖ ^ 2) = 2 * Real.pi) :
    ∃ C, 0 < C ∧ ∀ x : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → HasCompactSupport x →
      ∫ z, ‖x z - ((∫ z, inner ℂ (translationMode κ q α z) (x z)) /
          (∫ z, ‖translationMode κ q α z‖ ^ 2 : ℝ)) • translationMode κ q α z‖ ^ 2 ≤
        C * ∫ z, ‖linearised κ q α x z‖ ^ 2 := by
  obtain ⟨C, hC, hle⟩ := exists_norm_testMap_le hκ (∫ z, (1 - ‖α z‖ ^ 2))
  have hN := h.integral_norm_sq_translationMode_pos hκ hd
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  have hm := h.memLp_translationMode hκ
  refine ⟨C ^ 2, by positivity, fun x hx hc => ?_⟩
  have hx2 : MemLp x 2 := hx.continuous.memLp_of_hasCompactSupport hc
  have hf2 : MemLp (linearised κ q α x) 2 := (contDiff_linearised hq hα hx).continuous
    |>.memLp_of_hasCompactSupport (.intro hc fun z hz =>
      (linearised_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.1 hz)).1)
  obtain ⟨v, w, hvw, hv, hw1, hw2⟩ := LinearMap.exists_add_eq_of_norm_le hC.le (hle h le_rfl)
    (x := hx2.toLp x) (f := hf2.toLp _) fun y =>
      (inner_toLp hx2 (memLp_adjointLinearised hq hα y)).trans ((integral_inner_linearised hq hα hx
        y.contDiff (.inl hc)).symm.trans (inner_toLp hf2 (memLp_test y)).symm)
  obtain ⟨a, ha⟩ := h.ae_eq_smul_translationMode hκ hd (Lp.memLp w) fun y hy hyc => by
    have h1 := inner_toLp (Lp.memLp w) (memLp_adjointLinearised (κ := κ) hq hα
      ⟨y, hy, hyc, Set.subset_univ _⟩)
    rw [Lp.toLp_coeFn] at h1
    exact h1.symm.trans (hw1 _)
  have h1 : w = a • hm.toLp _ := by
    refine Lp.ext (ha.trans ?_)
    filter_upwards [Lp.coeFn_smul a (hm.toLp _), hm.coeFn_toLp] with z h2 h3
    rw [h2, Pi.smul_apply, h3]
  have h2 : inner ℂ (hm.toLp _) v = 0 := hw2 _ fun y => by
    refine (inner_toLp hm (memLp_adjointLinearised hq hα y)).trans ?_
    rw [← integral_inner_linearised hq hα h.contDiff_translationMode y.contDiff
      (.inr y.hasCompactSupport)]
    simp [h.linearised_translationMode hκ.le]
  have h3 : ∫ z, inner ℂ (translationMode κ q α z) (x z) =
      a * (∫ z, ‖translationMode κ q α z‖ ^ 2 : ℝ) := by
    rw [← inner_toLp hm hx2, ← hvw, inner_add_right, h2, h1, inner_smul_right, zero_add,
      inner_self_eq_norm_sq_to_K, ← norm_toLp_sq hm]
    simp
  rw [h3, mul_div_cancel_right₀ _ (by exact_mod_cast hN.ne')]
  have h4 : v = (hx2.sub (hm.const_smul a)).toLp _ := by
    rw [MemLp.toLp_sub hx2 (hm.const_smul a), MemLp.toLp_const_smul a hm, ← h1,
      ← hvw, add_sub_cancel_right]
  have h5 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [h4, norm_toLp_sq, mul_pow, norm_toLp_sq] at h5
  exact h5

end SeibergWitten.PlaneVortex
