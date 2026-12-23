/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnWindow
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnFree
import Canon.Lemmas.Skein.BigonWallExchange.ImplantWindow

/-!
# The slab under the turn of the cap meets the cores only in the cut window

The cap of the third germ of an exchange of states at a wall, straightened in the chart of the
squeezed strip, is replaced by a turn of the strip which runs through the flat band over the
segment between the two ends of the picture, at the levels between the level of the cuts of the
window and the tip of the turn.  This file shows that this slab meets the cores of the germ only
at parameters of the cut window: it lies in the free region of the exchange, whose only core
points are points of the window of the cap, and the points of the window outside the cuts lie
strictly on the far side of the level of the cuts.

## Main statement

* `Skein.Bigon.capWindow_free`: the slab meets the cores only in the sub-window.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- **The slab meets the cores only in the sub-window.**  Let the germ `(c, a)` have the window
of the straightened squeezed turn along `[t₀, t₁]`, with the free region of the exchange over a
rectangle of the picture `(ψ, f)` whose points near the wall `r` are points of the half-ball,
and let the level of the window lie strictly on the far side of the level `lg` outside the cuts
`[x₁, x₂]`.  Then a point of a core which lies over the segment between the two ends of the
picture, at a level between `lg` and a level `ξ` short of the wall, is a point of the window at
a parameter of `[x₁, x₂]`. -/
theorem capWindow_free {r : Bool} (hf : IsHeightChange f) {y₀ y₁ h₀ h₁ η : ℝ}
    (hK : IsPictureRect ψ f y₀ y₁ h₀ h₁)
    (hbox : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, |(p.1.1 : ℝ) - wallX r| ≤ η →
      (p.1.2, p.2) ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁ →
      p ∈ Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 231 / 100}))
    {θ : ℝ → ℝ} {ξα : ℝ} {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {k₃ : Fin n ⊕ Fin m} {ρ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hw : IsImplantWindow (stripChart (stripMid (1 / 3))) c a k₃ 0 1 t₀ t₁ (1 / 18)
      (fun p => straightTurn θ ψ f ξα ξα (ρ p.1, p.2))
      (exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁)))
    (o : Bool) {lg ξ x₁ x₂ : ℝ}
    (hlg : cond r (2 / 3 - η / 3 ≤ lg ∧ 1 / 3 ≤ lg) (lg ≤ 2 / 3 ∧ lg ≤ 1 / 3 + η / 3))
    (hξ : cond r (ξ < 1) (0 < ξ))
    (hout : ∀ x ∈ Icc t₀ t₁, x ∉ Icc x₁ x₂ →
      cond r ((chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3 < lg)
        (lg < (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3)) :
    ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ v S' : ℝ, S' ∈ Icc (0 : ℝ) 1 →
      cond r (lg ≤ v ∧ v ≤ ξ) (ξ ≤ v ∧ v ≤ lg) →
      core c a k s = stripPt v
        ((pictureEnd ψ f o).1 + S' * ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1))
        ((1 - S') * (pictureEnd ψ f o).2 + S' * (pictureEnd ψ f (!o)).2) →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₃ s (0 + 1 * x) := by
  intro k s hs v S' hS' hv hcore
  -- the level `v` lies in the strip, short of the wall, on the wall side of `lg`
  have hv' : v ∈ Icc (0 : ℝ) 1 ∧ cond r (2 / 3 - η / 3 ≤ v ∧ 1 / 3 ≤ v ∧ v < 1)
      (0 < v ∧ v ≤ 2 / 3 ∧ v ≤ 1 / 3 + η / 3) := by
    cases r
    · have h1 : ξ ≤ v ∧ v ≤ lg := hv
      have h2 : lg ≤ 2 / 3 ∧ lg ≤ 1 / 3 + η / 3 := hlg
      have h3 : 0 < ξ := hξ
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2, h2.1]⟩, by linarith [h1.1],
        by linarith [h1.2, h2.1], by linarith [h1.2, h2.2]⟩
    · have h1 : lg ≤ v ∧ v ≤ ξ := hv
      have h2 : 2 / 3 - η / 3 ≤ lg ∧ 1 / 3 ≤ lg := hlg
      have h3 : ξ < 1 := hξ
      exact ⟨⟨by linarith [h1.1, h2.2], by linarith [h1.2]⟩, by linarith [h1.1, h2.1],
        by linarith [h1.1, h2.2], by linarith [h1.2]⟩
  obtain ⟨hv01, hvfree⟩ := hv'
  -- the flat point lies in the free region
  have hfree : core c a k s ∈ exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
    rw [hcore]
    exact stripPt_mem_exchangeFree hf hK hbox o hS' hvfree
  obtain ⟨x, hx, hsame⟩ := hw.free k s hs hfree
  refine ⟨x, ?_, hsame⟩
  -- the level of the point of the window is the level of the flat point
  have hlev : (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3 = v := by
    have h1 : core c a k s =
        stripChart (stripMid (1 / 3)) (straightTurn θ ψ f ξα ξα (ρ x, 0)) := by
      rw [hsame.core_eq hg, core_eq_elim]
      exact hw.std x hx 0 (by norm_num)
    rw [← stripChart_straightTurn_fst θ ψ f ξα ξα (ρ x) 0, ← h1, hcore]
    exact congrArg Prod.fst (coords_stripPt hv01
      ((pictureEnd ψ f o).1 + S' * ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1))
      ((1 - S') * (pictureEnd ψ f o).2 + S' * (pictureEnd ψ f (!o)).2))
  by_contra hxn
  have h2 := hout x hx hxn
  rw [hlev] at h2
  cases r
  · have h1 : ξ ≤ v ∧ v ≤ lg := hv
    have h3 : lg < v := h2
    exact absurd h3 (not_lt.2 h1.2)
  · have h1 : lg ≤ v ∧ v ≤ ξ := hv
    have h3 : v < lg := h2
    exact absurd h3 (not_lt.2 h1.1)

end Skein.Bigon
