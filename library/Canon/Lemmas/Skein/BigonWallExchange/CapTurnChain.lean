/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonGermValue
import Canon.Lemmas.Skein.BigonWallExchange.ChartTurnStrip
import Canon.Lemmas.Skein.BigonWallExchange.StraightTurnImplant

/-!
# From the window of the cap in a collar to the straightened turn

Let a germ of a tangle of the thickened strip have a window along which its band is the squeeze
of the standard cap of a picture at a wall, and let a region which contains the squeeze of the
part `x₀ ≤ 231/100` of the half-ball of the picture be free of the other cores.  Two implants
in the wall chart of the strip which is the identity over the middle levels move the cap to
the turn `chartTurn ξ μ 1` of the chart of the picture
(`Skein.Bigon.exists_isImplantWindow_chartTurn`) and then straighten this turn near the wall
(`Skein.Bigon.exists_isImplantWindow_straightTurn`).  The resulting germ has the same values,
coincides with the given one off the window, and has the window with the straightened turn as
its model.

## Main statements

* `Skein.Bigon.exists_straightTurn_of_capWindow`: the germ with the straightened turn.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {R : Type*} [CommRing R] {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- **From the window of the cap to the straightened turn.**  Let `(ψ, f)` be the chart of a
picture at a wall of the thickened strip, `ρ₀ ≤ 3/2` a depth up to which the estimates of the
chart hold (`exists_isImplantWindow_straightTurn`), and `θ` a smooth rate with values in
`[0, 1]` which vanishes on the levels of the part `ρ₀ ≤ x₀ ≤ 231/100`, `|x₁| ≤ 1` of the chart.
Let the band of the component `k₃` of the germ `(c, a)` be, at the parameters of `[t₀, t₁]` and
for `|s| ≤ 1/2`, the squeeze of the standard cap of the picture at the cap parameter `ρ t`,
where `ρ` runs from `-9/10` to `9/10` or back with a nonvanishing derivative, and let every
point of the cores in the region `P`, which contains the squeeze of the part `x₀ ≤ 231/100` of
the half-ball, be a point of this window.  Then for `0 < ξ ≤ 3/2` and `0 < μ ≤ 1` there is a
germ with the same values which coincides with `(c, a)` off the window and has, in the wall
chart of the strip which is the identity over the middle levels, the implant window `[t₀, t₁]`
of width `1/18` whose model is the turn `chartTurn ξ μ 1` straightened at the rate `θ`, with
the free region `P`; the core of this model lies in `P`. -/
theorem exists_straightTurn_of_capWindow (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) {ρ₀ : ℝ} (hρ₀ : ρ₀ ≤ 3 / 2)
    (hJ : ∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1, ∀ η ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
      0 < fderiv ℝ (chartLevel ψ) ζ (1, 0) * fderiv ℝ (chartSecond ψ) η (0, 1) -
        fderiv ℝ (chartLevel ψ) ζ (0, 1) * fderiv ℝ (chartSecond ψ) η (1, 0))
    (hD : ∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
      0 < fderiv ℝ (chartLevel ψ) ζ (1, 0) * (chartSecond ψ (0, 1) - chartSecond ψ (0, -1)))
    (hB : ∀ q ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1, ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      (p.1.1 : ℝ) = chartLevel ψ q →
      min (chartSecond ψ q) (min (chartSecond ψ (0, 1)) (chartSecond ψ (0, -1))) ≤ p.1.2 →
      p.1.2 ≤ max (chartSecond ψ q) (max (chartSecond ψ (0, 1)) (chartSecond ψ (0, -1))) →
      p.2 ∈ Icc (f 0) (f 1) →
      p ∈ Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 231 / 100}))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ01 : ∀ v, θ v ∈ Icc (0 : ℝ) 1)
    (hθ0 : ∀ q ∈ Icc ρ₀ (231 / 100 : ℝ) ×ˢ Icc (-1 : ℝ) 1, θ ((chartLevel ψ q + 1) / 3) = 0)
    {ξ μ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 3 / 2) (hμ : 0 < μ) (hμ' : μ ≤ 1) (w : Rˣ) (b : Bool)
    {P : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    (hP : collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) ⊆ P)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {k₃ : Fin n ⊕ Fin m} {ρ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hρ : ContDiff ℝ ∞ ρ) (ht : t₀ < t₁) (hlt : t₁ - t₀ < 1)
    (hwin : Icc t₀ t₁ ⊆ interior (coreDom (n := n) (m := m) k₃))
    (hρ' : ∀ t ∈ Icc t₀ t₁, deriv ρ t ≠ 0)
    (hends : (Monotone ρ ∧ ρ t₀ = -(9 / 10) ∧ ρ t₁ = 9 / 10) ∨
      (Antitone ρ ∧ ρ t₀ = 9 / 10 ∧ ρ t₁ = -(9 / 10)))
    (hW : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      Sum.elim c a k₃ (t, s) = collarPt (capRibbon ψ f (ρ t, s)))
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ P →
      ∃ t ∈ Icc t₀ t₁, SameParam k k₃ s t) :
    ∃ (c' : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ),
      IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a' ∧
      (∀ (s t : List ℤˣ) (x : R), IsGermValue w b c a s t x → IsGermValue w b c' a' s t x) ∧
      EqOffArc c' c a' a k₃ t₀ t₁ ∧
      IsImplantWindow (stripChart (stripMid (1 / 3))) c' a' k₃ 0 1 t₀ t₁ (1 / 18)
        (fun p => straightTurn θ ψ f ξ μ (ρ p.1, p.2)) P ∧
      ∀ x ∈ Icc t₀ t₁, stripChart (stripMid (1 / 3)) (straightTurn θ ψ f ξ μ (ρ x, 0)) ∈ P := by
  have h3 : (0 : ℝ) < 1 / 3 := by norm_num
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨W, e, hchart, -, -⟩ := exists_isWallChart_stripMid h3 (by norm_num : (1 / 3 : ℝ) < 1 / 2)
  -- the window of the cap
  have hw₀ := isImplantWindow_capRibbon h3 le_rfl hψ.1 hf.1 hρ ht hlt hwin hW hfree
  -- the cap is moved to the turn of the chart
  obtain ⟨y₁, y₂, C, A, hy₁, -, hy₂, hfam, hC, hA, hoff, hw₁⟩ :=
    exists_isImplantWindow_chartTurn h3 le_rfl hchart hg hψ hf hρ hρ' hends hw₀ hP hξ hξ' hμ hμ'
  -- the turn is straightened
  obtain ⟨z₁, z₂, C', A', hz₁, -, hz₂, hfam', hC', hA', hoff', hw₂, hcore⟩ :=
    exists_isImplantWindow_straightTurn h3 le_rfl hchart (hfam.isTangleGerm h01) hψ hf hρ hρ'
      hends hξ hξ' hμ hμ' hw₁ hP hρ₀ hJ hD hB hθ hθ01 hθ0
  refine ⟨C' 1, A' 1, hfam'.isTangleGerm h01, fun s t x hv => ?_, ?_, ?_, hcore⟩
  · refine IsGermValue.of_isTangleGermFamily hfam' ?_
    rw [hC', hA']
    refine IsGermValue.of_isTangleGermFamily hfam ?_
    rw [hC, hA]
    exact hv
  · exact (hoff'.mono (by linarith) (by linarith)).trans (hoff.mono (by linarith) (by linarith))
  · have e18 : (1 : ℝ) / 2 / 3 / 3 = 1 / 18 := by norm_num
    rw [← e18]
    exact hw₂

end Skein.Bigon
