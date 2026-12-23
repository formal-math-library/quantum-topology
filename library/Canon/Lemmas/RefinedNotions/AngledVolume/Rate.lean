import Canon.Lemmas.RefinedNotions.AngledVolume.ThreeLines

/-!
# The rate at zero from bounds of the Laplace transform

Let `J ℏ` be even functions whose values at zero decay at the rate `W` as `ℏ → 0⁺`.  If on one
vertical line the Laplace transforms decay at the rate `V`, up to an exponential along the line,
then `V ≤ W`.

## Main results

* `RefinedNotions.AngledVolume.rate_le`
-/

noncomputable section

open Complex Filter MeasureTheory
open scoped Real Topology

namespace RefinedNotions.AngledVolume

/-- **The rate on a line is at most the rate at zero.** -/
theorem rate_le {J : ℝ → ℝ → ℂ} {l V W : ℝ}
    (hJ : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), Continuous (J ħ) ∧ (∀ x, J ħ (-x) = J ħ x) ∧ J ħ 0 ≠ 0 ∧
      Integrable fun x : ℝ => J ħ x * Real.exp (-(x * l) / √ħ))
    (hW : Tendsto (fun ħ : ℝ => 2 * π * ħ * Real.log ‖J ħ 0‖) (𝓝[>] 0) (𝓝 (-W)))
    (hV : ∀ η > 0, ∃ L ε C : ℝ, 0 < ε ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ τ : ℝ,
      ‖laplace (J ħ) √ħ (l + τ * I)‖ ≤
        C * Real.exp ((-(V - η) / (2 * π) + L * τ - ε * |τ|) / ħ)) :
    V ≤ W := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨L, ε, C, hε, hC⟩ := hV η hη
  have hlim : Tendsto (fun ħ : ℝ => 2 * π * ħ * Real.log (C / (π * ε)) - (V - η)) (𝓝[>] 0)
      (𝓝 (-(V - η))) :=
    (Continuous.tendsto' (by fun_prop) (0 : ℝ) _ (by simp)).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto hW hlim ?_
  · linarith
  filter_upwards [hJ, hC, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ħ h hb h01
  obtain ⟨hc, hf, h0, hi⟩ := h
  have hħ : 0 < ħ := h01.1
  have hs : 0 < √ħ := Real.sqrt_pos.2 hħ
  have key := norm_apply_zero_le (L := L / ħ) (A := C * Real.exp (-(V - η) / (2 * π) / ħ)) hc hf hs
    (div_pos hε hħ) hi fun τ => (hb τ).trans_eq (by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring)
  have hJ0 : 0 < ‖J ħ 0‖ := norm_pos_iff.2 h0
  have hC0 : 0 < C := by
    by_contra hneg
    have h1 : C * Real.exp (-(V - η) / (2 * π) / ħ) / (π * √ħ * (ε / ħ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg)
        (Real.exp_pos _).le) (by positivity)
    linarith
  have hle : ‖J ħ 0‖ ≤ C / (π * ε) * Real.exp (-(V - η) / (2 * π) / ħ) := by
    refine key.trans ?_
    have e : C * Real.exp (-(V - η) / (2 * π) / ħ) / (π * √ħ * (ε / ħ)) =
        C / (π * ε) * Real.exp (-(V - η) / (2 * π) / ħ) * √ħ := by
      have h2 := Real.mul_self_sqrt hħ.le
      field_simp
      rw [sq, h2]
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 h01.2.le)
  have hlog := Real.log_le_log hJ0 hle
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have h3 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * π * ħ)
  refine h3.trans_eq ?_
  rw [mul_add, sub_eq_add_neg]
  congr 1
  field_simp

end RefinedNotions.AngledVolume

end
