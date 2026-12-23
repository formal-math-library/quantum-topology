/-
Weighted bounds of paths moved by paths of operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedSmooth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted bounds of moved paths

A path whose derivative is bounded by an integrable weight stays within a multiple of the integral
of the weight from its early limit.  A path of operators with two bounded derivatives which rests
outside a compact interval carries a bounded path whose first two derivatives are bounded with a
continuous weight to one with the same bounds up to a constant: where the weight is unbounded the
operators do not move.

## Main results

* `FarTopology.InstantonClosed.norm_sub_le_mul_integral`: the distance from the early limit.
* `FarTopology.InstantonClosed.exists_weighted_apply_le`: the bounds of the moved path.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open Cylinder

variable {Y H : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- **The distance from the early limit** of a path whose derivative is bounded by a multiple of
an integrable weight. -/
theorem norm_sub_le_mul_integral [CompleteSpace H] {a a' : ℝ → H} {L : H} {w : ℝ → ℝ} {E : ℝ}
    (hE : 0 ≤ E) (hd : ∀ t, HasDerivAt a (a' t) t) (hc : Continuous a')
    (hb : ∀ t, ‖a' t‖ ≤ E * w t) (hw : Integrable w) (hw0 : ∀ t, 0 ≤ w t)
    (hlim : Tendsto a atBot (𝓝 L)) (t : ℝ) : ‖a t - L‖ ≤ E * ∫ s, w s := by
  refine le_of_tendsto ((tendsto_const_nhds.sub hlim).norm) ?_
  filter_upwards [eventually_le_atBot t] with s hs
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hc.intervalIntegrable s t), ← integral_const_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le hs (ae_of_all _ fun r _ => hb r)
    (hw.const_mul E).intervalIntegrable).trans ?_
  rw [intervalIntegral.integral_of_le hs]
  exact setIntegral_le_integral (hw.const_mul E) (ae_of_all _ fun r => mul_nonneg hE (hw0 r))

/-- A path of operators which rests near a time has derivative zero there. -/
theorem eq_zero_of_hasDerivAt_of_eventually_eq {M : ℝ → H} {M' : H} {t : ℝ}
    (hd : HasDerivAt M M' t) (hM : ∀ᶠ s in 𝓝 t, M s = M t) : M' = 0 :=
  hd.unique ((hasDerivAt_const t (M t)).congr_of_eventuallyEq hM)

/-- **The bounds of a moved path.**  For a path `M` of operators with two bounded derivatives
which rests outside a compact interval the path `b = M a` is bounded and its first two derivatives
are bounded with the weight, linearly in these bounds of `a`. -/
theorem exists_weighted_apply_le {M : ℝ → Y →L[ℝ] H} (hM : IsBddSmooth 2 M) {R : ℝ}
    (hrest : ∀ t, R < |t| → ∀ᶠ s in 𝓝 t, M s = M t) {c : ℝ → ℝ} (hc : Continuous c)
    (hc0 : ∀ t, 0 ≤ c t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℕ → ℝ → Y) (b : ℕ → ℝ → H),
      (∀ j t, HasDerivAt (a j) (a (j + 1) t) t) → (∀ j t, HasDerivAt (b j) (b (j + 1) t) t) →
      (∀ t, b 0 t = M t (a 0 t)) → ∀ E : ℝ, (∀ t, ‖a 0 t‖ ≤ E) →
      (∀ j < 2, ∀ t, c t * ‖a (j + 1) t‖ ≤ E) →
        (∀ t, ‖b 0 t‖ ≤ K * E) ∧ ∀ j < 2, ∀ t, c t * ‖b (j + 1) t‖ ≤ K * E := by
  obtain ⟨⟨C₀, hC₀⟩, M', hd, ⟨C₁, hC₁⟩, M'', hd', -, C₂, hC₂⟩ := hM
  have h0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have h1 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have h2 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hz : ∀ t, R < |t| → M' t = 0 := fun t ht =>
    eq_zero_of_hasDerivAt_of_eventually_eq (hd t) (hrest t ht)
  have hz' : ∀ t, R < |t| → M'' t = 0 := fun t ht =>
    eq_zero_of_hasDerivAt_of_eventually_eq (hd' t)
      (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds ht)
        fun s (hs : R < |s|) => show M' s = M' t by rw [hz s hs, hz t ht])
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -|R|) (b := |R|)).exists_bound_of_continuousOn
    hc.continuousOn
  have hcut : ∀ {N : ℝ → Y →L[ℝ] H} {C : ℝ}, (∀ t, ‖N t‖ ≤ C) → (∀ t, R < |t| → N t = 0) →
      ∀ t, c t * ‖N t‖ ≤ |D| * C := fun {N C} hN hN0 t => by
    rcases lt_or_ge R |t| with ht | ht
    · rw [hN0 t ht, norm_zero, mul_zero]
      exact mul_nonneg (abs_nonneg D) ((norm_nonneg _).trans (hN t))
    · refine mul_le_mul ?_ (hN t) (norm_nonneg _) (abs_nonneg D)
      exact (Real.le_norm_self (c t)).trans
        ((hD t (abs_le.1 (ht.trans (le_abs_self R)))).trans (le_abs_self D))
  refine ⟨C₀ + 2 * C₁ + |D| * C₁ + |D| * C₂, by positivity,
    fun a b ha hb hab E hE0 hE => ?_⟩
  have hE' : 0 ≤ E := (norm_nonneg _).trans (hE0 0)
  have hb0 : b 0 = fun t => M t (a 0 t) := funext hab
  have hb1 : ∀ t, b 1 t = M' t (a 0 t) + M t (a 1 t) := fun t =>
    (hb0 ▸ hb 0 t).unique ((hd t).clm_apply (ha 0 t))
  have hb2 : ∀ t, b 2 t = M'' t (a 0 t) + M' t (a 1 t) + (M' t (a 1 t) + M t (a 2 t)) :=
    fun t => (show b 1 = fun t => M' t (a 0 t) + M t (a 1 t) from funext hb1) ▸ hb 1 t |>.unique
      (((hd' t).clm_apply (ha 0 t)).add ((hd t).clm_apply (ha 1 t)))
  have hterm : ∀ {N : Y →L[ℝ] H} {y : Y} {w C : ℝ}, 0 ≤ w → ‖N‖ ≤ C → w * ‖y‖ ≤ E →
      w * ‖N y‖ ≤ C * E := fun {N y w C} hw hN hy => by
    refine (mul_le_mul_of_nonneg_left (N.le_opNorm y) hw).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul hN hy (mul_nonneg hw (norm_nonneg _)) ((norm_nonneg _).trans hN)
  have hrest' : ∀ {N : ℝ → Y →L[ℝ] H} {C : ℝ}, (∀ t, c t * ‖N t‖ ≤ C) → ∀ t : ℝ,
      c t * ‖N t (a 0 t)‖ ≤ C * E := fun {N C} hN t => by
    refine (mul_le_mul_of_nonneg_left ((N t).le_opNorm _) (hc0 t)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (hN t) (hE0 t) (norm_nonneg _)
      (le_trans (mul_nonneg (hc0 t) (norm_nonneg _)) (hN t))
  refine ⟨fun t => ?_, fun j hj t => ?_⟩
  · rw [hab]
    refine ((M t).le_opNorm _).trans ((mul_le_mul (hC₀ t) (hE0 t) (norm_nonneg _) h0).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hE'
    linarith [mul_nonneg (abs_nonneg D) h1, mul_nonneg (abs_nonneg D) h2]
  · have e0 := hrest' (hcut hC₁ hz) t
    have e0' := hrest' (hcut hC₂ hz') t
    have e1 := hterm (hc0 t) (hC₁ t) (hE 0 two_pos t)
    have e1' := hterm (hc0 t) (hC₀ t) (hE 0 two_pos t)
    have e2 := hterm (hc0 t) (hC₀ t) (hE 1 one_lt_two t)
    have hp₁ := mul_nonneg h1 hE'
    have hp₂ := mul_nonneg (mul_nonneg (abs_nonneg D) h1) hE'
    have hp₃ := mul_nonneg (mul_nonneg (abs_nonneg D) h2) hE'
    have hn : ∀ x y : H, c t * ‖x + y‖ ≤ c t * ‖x‖ + c t * ‖y‖ := fun x y =>
      (mul_le_mul_of_nonneg_left (norm_add_le x y) (hc0 t)).trans_eq (mul_add _ _ _)
    interval_cases j
    · rw [hb1]
      linarith [hn (M' t (a 0 t)) (M t (a 1 t))]
    · rw [hb2]
      linarith [hn (M'' t (a 0 t) + M' t (a 1 t)) (M' t (a 1 t) + M t (a 2 t)),
        hn (M'' t (a 0 t)) (M' t (a 1 t)), hn (M' t (a 1 t)) (M t (a 2 t))]

end FarTopology.InstantonClosed

end
