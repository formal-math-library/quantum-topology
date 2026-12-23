import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A kink in the plane

The vertical axis is changed on a short interval into a curve with one transverse double point,
whose two branches cross in a prescribed sense.

## Main result

* `Canon.exists_plane_kink`.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon

/-- A plane curve that is the vertical axis outside a short interval and has one transverse double
point there, with a prescribed sign. -/
theorem exists_plane_kink {σ ε : ℝ} (hσ : σ ^ 2 = 1) (hε : 0 < ε) :
    ∃ (κ D : ℝ → ℝ × ℝ) (c : ℝ), ContDiff ℝ ∞ κ ∧ (∀ u, HasDerivAt κ (D u) u) ∧
      (∀ u, D u ≠ 0) ∧ (∀ u, ε ≤ |u| → κ u = (0, u)) ∧
      (∀ u, |u| < ε → (κ u).1 ≠ 0 ∧ |(κ u).1| ≤ ε ∧ |(κ u).2| ≤ ε) ∧ 0 < c ∧ c < ε ∧
      κ (-c) = κ c ∧
      (∀ u u', |u| < ε → |u'| < ε → κ u = κ u' → u ≠ u' →
        (u = c ∧ u' = -c) ∨ (u = -c ∧ u' = c)) ∧
      0 < σ * ((D (-c)).1 * (D c).2 - (D (-c)).2 * (D c).1) := by
  let ρ : ℝ → ℝ := fun s => Real.exp 1 * expNegInvGlue (1 - s ^ 2)
  have hρs : ContDiff ℝ ∞ ρ :=
    contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))
  have hsq : ∀ {s : ℝ}, |s| < 1 → 0 < 1 - s ^ 2 := fun {s} hs => by
    have := (sq_lt_one_iff_abs_lt_one s).2 hs
    linarith
  have hin : ∀ {s : ℝ}, |s| < 1 → ρ s = Real.exp (1 - (1 - s ^ 2)⁻¹) := fun {s} hs => by
    simp only [ρ, expNegInvGlue, if_neg (not_le.2 (hsq hs))]
    rw [← Real.exp_add]
    congr 1
  have hout : ∀ {s : ℝ}, 1 ≤ |s| → ρ s = 0 := fun {s} hs => by
    have : 1 ≤ s ^ 2 := (one_le_sq_iff_one_le_abs s).2 hs
    simp [ρ, expNegInvGlue.zero_of_nonpos (show 1 - s ^ 2 ≤ 0 by linarith)]
  have hρ0 : ∀ s, 0 ≤ ρ s := fun s => mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg _)
  have hρ1 : ∀ s, ρ s ≤ 1 := fun s => by
    rcases lt_or_ge |s| 1 with h | h
    · rw [hin h, Real.exp_le_one_iff, sub_nonpos]
      exact one_le_inv₀ (hsq h) |>.2 (by nlinarith [sq_nonneg s])
    · rw [hout h]; exact zero_le_one
  set P : ℝ → ℝ := deriv ρ
  have hPd : ∀ s, HasDerivAt ρ (P s) s := fun s =>
    (hρs.differentiable (by simp) s).hasDerivAt
  have hPin : ∀ {s : ℝ}, |s| < 1 → P s = ρ s * (-(2 * s) / (1 - s ^ 2) ^ 2) := fun {s} hs => by
    refine HasDerivAt.deriv ?_
    have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_sub 1
    have h2 := ((h1.inv (hsq hs).ne').const_sub 1).exp
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by rw [hin hs, Pi.inv_apply]; ring)
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hs] with u hu
    exact hin hu
  have hPout : ∀ {s : ℝ}, 1 ≤ |s| → P s = 0 := fun {s} hs =>
    IsLocalMin.deriv_eq_zero (.of_forall fun u => (hout hs).le.trans (hρ0 u))
  -- the double point
  set s₀ := √(Real.log 2 / (1 + Real.log 2))
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs₀sq : s₀ ^ 2 = Real.log 2 / (1 + Real.log 2) := Real.sq_sqrt (by positivity)
  have hs₀ : 0 < s₀ := Real.sqrt_pos.2 (by positivity)
  have hs₀1 : s₀ < 1 := by
    have : s₀ ^ 2 < 1 := by rw [hs₀sq, div_lt_one (by positivity)]; linarith
    nlinarith
  have hs₀a : |s₀| < 1 := by rwa [abs_of_pos hs₀]
  have hhalf : ∀ {s : ℝ}, |s| < 1 → ρ s = 1 / 2 → s = s₀ ∨ s = -s₀ := fun {s} hs h => by
    rw [hin hs, one_div, ← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), Real.exp_eq_exp,
      Real.log_inv] at h
    have h2 : (1 - s ^ 2)⁻¹ = 1 + Real.log 2 := by linarith
    have h3 : 1 - s ^ 2 = (1 + Real.log 2)⁻¹ := by rw [← h2, inv_inv]
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [hs₀sq]
    field_simp at h3 ⊢
    linarith
  have hρhalf : ρ s₀ = 1 / 2 := by
    have h : (1 - s₀ ^ 2)⁻¹ = 1 + Real.log 2 := by rw [hs₀sq]; field_simp; ring
    rw [hin hs₀a, h, show 1 - (1 + Real.log 2) = -Real.log 2 by ring, Real.exp_neg,
      Real.exp_log two_pos, one_div]
  have hinv : ∀ s, ρ (-s) = ρ s := fun s => by simp [ρ]
  -- the curve
  let κ : ℝ → ℝ × ℝ := fun u => (σ * ε * ρ (u / ε), u * (1 - 2 * ρ (u / ε)))
  let D : ℝ → ℝ × ℝ := fun u =>
    (σ * P (u / ε), (1 - 2 * ρ (u / ε)) - 2 * (u / ε) * P (u / ε))
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hlt : ∀ {u : ℝ}, |u| < ε → |u / ε| < 1 := fun {u} hu => by
    rwa [abs_div, abs_of_pos hε, div_lt_one hε]
  have hge : ∀ {u : ℝ}, ε ≤ |u| → 1 ≤ |u / ε| := fun {u} hu => by
    rwa [abs_div, abs_of_pos hε, one_le_div hε]
  refine ⟨κ, D, ε * s₀, ?_, fun u => ?_, fun u => ?_, fun u hu => ?_, fun u hu => ?_,
    mul_pos hε hs₀, by nlinarith, ?_, fun u u' hu hu' he hne => ?_, ?_⟩
  · have h := hρs.comp (contDiff_id.div_const ε)
    exact (contDiff_const.mul h).prodMk
      (contDiff_id.mul (contDiff_const.sub (contDiff_const.mul h)))
  · have h : HasDerivAt (fun u => ρ (u / ε)) (P (u / ε) * (1 / ε)) u :=
      HasDerivAt.comp (h := fun u => u / ε) (h₂ := ρ) u (hPd (u / ε))
        ((hasDerivAt_id' u).div_const ε)
    refine ((h.const_mul (σ * ε)).congr_deriv ?_).prodMk
      (((hasDerivAt_id' u).mul ((h.const_mul 2).const_sub 1)).congr_deriv ?_)
    · field_simp
    · field_simp
      ring
  · intro h0
    simp only [D, Prod.mk_eq_zero, mul_eq_zero, hσ0, false_or] at h0
    rcases lt_or_ge |u / ε| 1 with h | h
    · have h1 := h0.1
      rw [hPin h] at h1
      have hne : ρ (u / ε) ≠ 0 := by rw [hin h]; exact (Real.exp_pos _).ne'
      simp [hne, (hsq h).ne'] at h1
      rcases h1 with h1 | h1
      · have hz : ρ 0 = 1 := by rw [hin (by simp)]; norm_num
        norm_num [h1, hz] at h0
      · exact hε.ne' h1
    · rw [hout h, hPout h] at h0
      norm_num at h0
  · simp [κ, hout (hge hu)]
  · have h := hlt hu
    have hpos : 0 < ρ (u / ε) := by rw [hin h]; exact Real.exp_pos _
    have habs : |σ| = 1 := by
      rcases sq_eq_one_iff.1 hσ with h | h <;> simp [h]
    refine ⟨mul_ne_zero (mul_ne_zero hσ0 hε.ne') hpos.ne', ?_, ?_⟩
    · simp only [κ, abs_mul, habs, one_mul, abs_of_pos hε, abs_of_pos hpos]
      exact mul_le_of_le_one_right hε.le (hρ1 _)
    · simp only [κ, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg u) ?_).trans hu.le
      rw [abs_le]
      constructor <;> linarith [hρ0 (u / ε), hρ1 (u / ε)]
  · simp [κ, neg_div, hinv, mul_div_cancel_left₀ _ hε.ne', hρhalf]
  · simp only [κ, Prod.mk.injEq, mul_right_inj' (mul_ne_zero hσ0 hε.ne')] at he
    obtain ⟨h1, h2⟩ := he
    rw [← h1] at h2
    have hh : ρ (u / ε) = 1 / 2 := by
      rcases eq_or_ne (1 - 2 * ρ (u / ε)) 0 with h | h
      · linarith
      · exact absurd (mul_right_cancel₀ h h2) hne
    have hd : ∀ {x : ℝ}, |x| < ε → ρ (x / ε) = 1 / 2 → x = ε * s₀ ∨ x = -(ε * s₀) :=
      fun {x} hx h => by
      rcases hhalf (hlt hx) h with h | h <;> [left; right] <;>
        · rw [div_eq_iff hε.ne'] at h
          linarith
    rcases hd hu hh with rfl | rfl <;> rcases hd hu' (h1 ▸ hh) with rfl | rfl
    exacts [absurd rfl hne, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, absurd rfl hne]
  · have hneg : P (-s₀) = -P s₀ := by
      rw [hPin (by rwa [abs_neg]), hPin hs₀a, hinv]
      ring
    have hP0 : P s₀ ≠ 0 := by
      rw [hPin hs₀a, hρhalf]
      simp [hs₀.ne', (hsq hs₀a).ne']
    simp only [D, neg_div, mul_div_cancel_left₀ _ hε.ne', hneg, hinv, hρhalf]
    have : 0 < σ ^ 2 * (P s₀ ^ 2 * s₀) := by rw [hσ, one_mul]; positivity
    nlinarith

end Canon
