import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.PathConnected

/-!
# Changes of the parameter of a closed curve

Changes of parameter fixing zero with prescribed slope there, or carrying one parameter to another.

## Main results

* `Canon.exists_isParameterChange_deriv_eq`
* `Canon.exists_isParameterChange_apply_eq`
-/

noncomputable section

open Set Real Filter
open scoped ContDiff Topology

namespace Canon

open SimpleClosedCurve

/-- A change of parameter fixes zero and has any given slope in `(0, 1]` there. -/
theorem exists_isParameterChange_deriv_eq {k : ℝ} (hk : k ∈ Ioc (0 : ℝ) 1) :
    ∃ u : ℝ → ℝ, IsParameterChange u ∧ u 0 = 0 ∧ deriv u 0 = k := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => t - (1 - k) / (2 * π) * sin (2 * π * t))
      (1 - (1 - k) * cos (2 * π * t)) t := fun t => by
    have h1 : HasDerivAt (fun t => sin (2 * π * t)) (cos (2 * π * t) * (2 * π)) t :=
      (hasDerivAt_sin _).comp t (by simpa using (hasDerivAt_id' t).const_mul (2 * π))
    refine ((hasDerivAt_id' t).sub (h1.const_mul ((1 - k) / (2 * π)))).congr_deriv ?_
    field_simp
  refine ⟨fun t => t - (1 - k) / (2 * π) * sin (2 * π * t),
    ⟨contDiff_id.sub (contDiff_const.mul (contDiff_sin.comp
    (contDiff_const.mul contDiff_id))), fun t => ?_, ⟨1, .inl rfl, fun t => ?_⟩⟩, by simp, ?_⟩
  · rw [(hd t).deriv]
    nlinarith [cos_le_one (2 * π * t), neg_one_le_cos (2 * π * t), hk.1, hk.2]
  · rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, sin_add_two_pi]
    push_cast
    ring
  · rw [(hd 0).deriv]
    simp

/-- A change of parameter fixes zero and carries any given parameter in `(0, 1)` to any other. -/
theorem exists_isParameterChange_apply_eq {d c : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ u : ℝ → ℝ, IsParameterChange u ∧ u 0 = 0 ∧ u d = c := by
  let R : ℝ → ℝ → Prop := fun a b =>
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ t, 0 < deriv u t) ∧ (∀ t, u (t + 1) = u t + 1) ∧
      u 0 = 0 ∧ u a = b
  suffices h : R d c by
    obtain ⟨u, hu, hu', hper, h0, hval⟩ := h
    exact ⟨u, ⟨hu, fun t => (hu' t).ne', 1, .inl rfl, fun t => by simpa using hper t⟩, h0, hval⟩
  -- a small bump moves a parameter
  have hstep : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 → |b - a| * π < sin (π * a) ^ 2 → R a b := by
    intro a b ha hab
    have hs : 0 < sin (π * a) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha.1)
      (by nlinarith [pi_pos, ha.2])
    set k := (b - a) / sin (π * a) ^ 2 with hk
    have hkπ : |k| * π < 1 := by
      rw [hk, abs_div, abs_of_pos (pow_pos hs 2), div_mul_eq_mul_div, div_lt_one (pow_pos hs 2)]
      exact hab
    have hd : ∀ t : ℝ, HasDerivAt (fun t => t + k * sin (π * t) ^ 2)
        (1 + k * π * sin (2 * (π * t))) t := fun t => by
      have h1 : HasDerivAt (fun t => sin (π * t)) (cos (π * t) * π) t :=
        (hasDerivAt_sin _).comp t (by simpa using (hasDerivAt_id' t).const_mul π)
      refine ((hasDerivAt_id' t).add ((h1.pow 2).const_mul k)).congr_deriv ?_
      rw [sin_two_mul]
      ring
    refine ⟨fun t => t + k * sin (π * t) ^ 2, contDiff_id.add
      (contDiff_const.mul ((contDiff_sin.comp
      (contDiff_const.mul contDiff_id)).pow 2)), fun t => ?_, fun t => ?_, by simp, ?_⟩
    · rw [(hd t).deriv]
      have h2 : |k * π * sin (2 * (π * t))| ≤ |k| * π := by
        rw [abs_mul, abs_mul, abs_of_pos pi_pos]
        exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
      linarith [(abs_le.1 h2).1]
    · simp only
      rw [mul_add, mul_one, sin_add_pi]
      ring
    · simp only
      rw [hk, div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')]
      ring
  refine isPreconnected_Ioo.induction₂' R (fun a ha => ?_)
    (fun a b d _ _ _ ⟨u, hu, hud, hup, hu0, hab⟩ ⟨v, hv, hvd, hvp, hv0, hbd⟩ => ?_)
    hd hc
  · have hs : 0 < sin (π * a) ^ 2 := pow_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha.1)
      (by nlinarith [pi_pos, ha.2])) 2
    have h₁ : ∀ᶠ b in 𝓝 a, |b - a| * π < sin (π * a) ^ 2 :=
      (((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto' a 0
        (by simp)).eventually (gt_mem_nhds hs)
    have h₂ : ∀ᶠ b in 𝓝 a, |a - b| * π < sin (π * b) ^ 2 :=
      (((continuous_const.sub continuous_id).abs.mul continuous_const).tendsto' a 0
        (by simp)).eventually_lt ((continuous_sin.comp (continuous_const.mul continuous_id)).pow
          2).continuousAt hs
    filter_upwards [nhdsWithin_le_nhds h₁, nhdsWithin_le_nhds h₂, self_mem_nhdsWithin]
      with b hb hb' hbI
    exact ⟨hstep a b ha hb, hstep b a hbI hb'⟩
  · refine ⟨v ∘ u, hv.comp hu, fun t => ?_, fun t => by simp [hup, hvp], by simp [hu0, hv0],
      by simp [hab, hbd]⟩
    rw [deriv_comp t (hv.differentiable (by simp) _) (hu.differentiable (by simp) _)]
    exact mul_pos (hvd _) (hud _)

end Canon
