/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnLeg
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnWindow
import Canon.Lemmas.Skein.CapCoordDeriv

/-!
# The weight and the level along the cut window of the straightened turn

Along the window of the straightened turn of the chart of a picture, cut on its two legs, the
band is ruled between the two straight legs with the weight `(1 + sg · capCoord (ρ x)) / 2`,
where `sg` is the sign which makes `sg · ρ` increasing.  `Skein.Bigon.capWindow_deriv` has the
properties of this weight and of the level of the window which the move of the turn to a turn
of the strip asks for: the weight is smooth, `0` on the first leg, `1` on the second, weakly
increasing, and where it is stationary the level moves, towards the wall on the first leg and
away from it on the second.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}

/-- **The weight and the derivative of the level along the cut window.**  Let the cap
parameter `ρ`, with `sg · ρ` increasing at a positive rate on `[t₀, t₁]` (`sg = ±1`), take the
values `-p o`, `-3/4`, `3/4`, `p (!o)` at the cuts `x₁ < z₁ < z₂ < x₂`, where the legs of the
chart turn `chartTurn ξα ξα 1` have the depths `d o`, `d (!o) ≤ ρ₀` at the parameters `p o`,
`p (!o)`, and let the level of the chart move away from the wall with the depth up to the
depth `ρ₀ ≥ 2 ξα`.  Then the weight `(1 + sg · capCoord (ρ x)) / 2` is smooth, `0` on
`[x₁, z₁]`, `1` on `[z₂, x₂]`, with a nonnegative derivative on `[x₁, x₂]`; where this
derivative vanishes the derivative of the squeezed level of the turn does not; and the level
increases on `[x₁, z₁]` and decreases on `[z₂, x₂]` at the right wall, the reverse at the left
wall. -/
theorem capWindow_deriv {r : Bool} (hψ : IsOrientedHalfDisc orientation ψ)
    (hwall : ((ψ 0).1 : ℝ) = wallX r) {ρ₀ : ℝ}
    (hCH1 : ∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
      0 < (1 - 2 * ((ψ 0).1 : ℝ)) * fderiv ℝ (chartLevel ψ) ζ (1, 0))
    {ξα : ℝ} (hξα : 0 < ξα) (hξα1 : ξα ≤ 1) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {o : Bool}
    {t₀ x₁ z₁ z₂ x₂ t₁ : ℝ} {p d : Bool → ℝ} (hp0 : ∀ bb, 0 < p bb)
    (hp2 : ∀ bb, 1 / 2 ≤ p bb ^ 2) (hpd : ∀ bb, turnDepth ξα ξα 1 (p bb) = d bb)
    (hord : t₀ < x₁ ∧ x₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < x₂ ∧ x₂ < t₁)
    (hmono : StrictMonoOn (fun x => cond o 1 (-1) * ρ x) (Icc t₀ t₁))
    (hρt₀ : cond o 1 (-1) * ρ t₀ = -(9 / 10)) (hρx₁ : cond o 1 (-1) * ρ x₁ = -p o)
    (hρz₁ : cond o 1 (-1) * ρ z₁ = -(3 / 4)) (hρz₂ : cond o 1 (-1) * ρ z₂ = 3 / 4)
    (hρx₂ : cond o 1 (-1) * ρ x₂ = p (!o)) (hρt₁ : cond o 1 (-1) * ρ t₁ = 9 / 10)
    (hder : ∀ x ∈ Icc t₀ t₁, 0 < cond o 1 (-1) * deriv ρ x) (hdρ₀ : ∀ bb, d bb ≤ ρ₀)
    (hξρ₀ : 2 * ξα ≤ ρ₀) :
    ContDiff ℝ ∞ (fun x => (1 + cond o 1 (-1) * capCoord (ρ x)) / 2) ∧
      (∀ x ∈ Icc x₁ z₁, (1 + cond o 1 (-1) * capCoord (ρ x)) / 2 = 0) ∧
      (∀ x ∈ Icc z₂ x₂, (1 + cond o 1 (-1) * capCoord (ρ x)) / 2 = 1) ∧
      (∀ x ∈ Icc x₁ x₂, 0 ≤ deriv (fun x => (1 + cond o 1 (-1) * capCoord (ρ x)) / 2) x) ∧
      (∀ x ∈ Icc x₁ x₂, deriv (fun x => (1 + cond o 1 (-1) * capCoord (ρ x)) / 2) x = 0 →
        deriv (fun x => (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3) x ≠
          0) ∧
      (∀ x ∈ Icc x₁ z₁,
        cond r
          (0 < deriv (fun x => (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3)
            x)
          (deriv (fun x => (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3) x <
            0)) ∧
      ∀ x ∈ Icc z₂ x₂,
        cond r
          (deriv (fun x => (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3) x <
            0)
          (0 < deriv (fun x => (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3)
            x) := by
  set sg : ℝ := cond o 1 (-1) with hsg
  have hsg2 : sg * sg = 1 := by cases o <;> simp [hsg]
  obtain ⟨hx₁, hxz₁, hz, hzx₂, hx₂⟩ := hord
  obtain ⟨-, -, -, -, -, -, hleg₀, hmid, hleg₁, -⟩ := capWindow_depths hξα hξα1 hp0 hp2 hpd
    ⟨hx₁, hxz₁, hz, hzx₂, hx₂⟩ hmono hρt₀ hρx₁ hρz₁ hρz₂ hρx₂ hρt₁
  have hsub : Icc x₁ x₂ ⊆ Icc t₀ t₁ := Icc_subset_Icc hx₁.le hx₂.le
  -- the derivative of the weight
  have hdS : ∀ x, deriv (fun x => (1 + sg * capCoord (ρ x)) / 2) x =
      sg * deriv ρ x * deriv capCoord (ρ x) / 2 := by
    intro x
    have hc : HasDerivAt capCoord (deriv capCoord (ρ x)) (ρ x) :=
      (contDiff_capCoord.differentiable (by simp)).differentiableAt.hasDerivAt
    have hr : HasDerivAt ρ (deriv ρ x) x :=
      (hρ.differentiable (by simp)).differentiableAt.hasDerivAt
    have h := (((hc.comp x hr).const_mul sg).const_add 1).div_const 2
    rw [show (fun x => (1 + sg * capCoord (ρ x)) / 2) =
      fun x => (1 + sg * (capCoord ∘ ρ) x) / 2 from rfl, h.deriv]
    ring
  -- the depth of the window between the cuts
  have hdepth : ∀ x ∈ Icc x₁ x₂, turnDepth ξα ξα 1 (ρ x) ≤ ρ₀ := by
    intro x hx
    rcases le_total x z₁ with h1 | h1
    · exact (hleg₀ x ⟨hx.1, h1⟩).2.2.trans (hdρ₀ o)
    · rcases le_total x z₂ with h2 | h2
      · exact (hmid x ⟨h1, h2⟩).2.trans hξρ₀
      · exact (hleg₁ x ⟨h2, hx.2⟩).2.2.trans (hdρ₀ (!o))
  -- where the cap coordinate is stationary the level moves
  have hlev : ∀ x ∈ Icc x₁ x₂, deriv capCoord (ρ x) = 0 →
      0 < (1 - 2 * ((ψ 0).1 : ℝ)) * ((sg * ρ x) * (sg * deriv ρ x)) *
        deriv (fun x => (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3) x := by
    intro x hx hc
    have hρx : deriv ρ x ≠ 0 := by
      intro h0
      have := hder x (hsub hx)
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    have h := deriv_turnLevel_pos hψ hξα (by linarith) hξα hξα1 hρ hCH1 hc (hdepth x hx) hρx
    have e : (sg * ρ x) * (sg * deriv ρ x) = ρ x * deriv ρ x := by
      rw [mul_mul_mul_comm, hsg2, one_mul]
    rwa [e]
  refine ⟨((contDiff_const.add (contDiff_const.mul (contDiff_capCoord.comp hρ))).div_const 2),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hneg, h916, -⟩ := hleg₀ x hx
    have hc := (capCoord_of_leg o (q := ρ x) (by linarith)).1 hneg
    rw [hc]
    cases o <;> simp [hsg]
  · intro x hx
    obtain ⟨hpos, h916, -⟩ := hleg₁ x hx
    have hc := (capCoord_of_leg o (q := ρ x) (by linarith)).2 hpos
    rw [hc]
    cases o <;> norm_num [hsg]
  · intro x hx
    rw [hdS]
    have h1 := hder x (hsub hx)
    have h2 := deriv_capCoord_nonneg (ρ x)
    positivity
  · intro x hx h0
    rw [hdS] at h0
    have h1 := hder x (hsub hx)
    have hc : deriv capCoord (ρ x) = 0 := by
      rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h0).resolve_right (by norm_num)) with h | h
      · exact absurd h h1.ne'
      · exact h
    intro hX
    have := hlev x hx hc
    rw [hX, mul_zero] at this
    exact lt_irrefl _ this
  · intro x hx
    obtain ⟨hneg, h916, -⟩ := hleg₀ x hx
    have hc : deriv capCoord (ρ x) = 0 := deriv_capCoord_of_lt (by linarith)
    have h := hlev x ⟨hx.1, hx.2.trans (hz.le.trans hzx₂.le)⟩ hc
    have h1 := hder x (hsub ⟨hx.1, hx.2.trans (hz.le.trans hzx₂.le)⟩)
    have hneg' : (sg * ρ x) * (sg * deriv ρ x) < 0 := mul_neg_of_neg_of_pos hneg h1
    rw [hwall] at h
    cases r
    · simp only [wallX, cond_false, mul_zero, sub_zero, one_mul] at h ⊢
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg hneg'.le (not_lt.1 hcon)
      linarith
    · simp only [wallX, cond_true] at h ⊢
      by_contra hcon
      have := mul_nonneg_of_nonpos_of_nonpos hneg'.le (not_lt.1 hcon)
      linarith
  · intro x hx
    obtain ⟨hpos, h916, -⟩ := hleg₁ x hx
    have hc : deriv capCoord (ρ x) = 0 := deriv_capCoord_of_lt (by linarith)
    have h := hlev x ⟨(hxz₁.le.trans hz.le).trans hx.1, hx.2⟩ hc
    have h1 := hder x (hsub ⟨(hxz₁.le.trans hz.le).trans hx.1, hx.2⟩)
    have hpos' : 0 < (sg * ρ x) * (sg * deriv ρ x) := mul_pos hpos h1
    rw [hwall] at h
    cases r
    · simp only [wallX, cond_false, mul_zero, sub_zero, one_mul] at h ⊢
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos hpos'.le (not_lt.1 hcon)
      linarith
    · simp only [wallX, cond_true] at h ⊢
      by_contra hcon
      have := mul_nonneg hpos'.le (not_lt.1 hcon)
      linarith

end Skein.Bigon
