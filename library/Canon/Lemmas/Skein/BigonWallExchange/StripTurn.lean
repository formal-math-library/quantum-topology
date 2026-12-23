/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Form
import Canon.Lemmas.Skein.BigonWallExchange.RuledBand
import Canon.Lemmas.Skein.BigonWallExchange.StripChart
import Canon.Lemmas.Skein.BigonWallExchange.TurnLevel
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Skein.BigonGermValue
import Canon.Lemmas.Skein.Wall.TwistImplant

/-!
# The turn of a strip of the bigon

A window of a component of a tangle germ in the thickened strip runs, in the ruled form of the
bigon, from the height of one end to the height of the other while its level goes towards a
wall and comes back.  This file moves such a window, by an isotopy of tangle germs supported
in an inner window, to the standard turn: the level is a parabola with a prescribed tip and
the weight is the standard smooth step across the parabola.

## Main results

* `Skein.Bigon.exists_turnLevel_cond`: the new levels of the turn at either wall.
* `Skein.Bigon.clampWeight`: the weight of a window continued by constants, with its
  smoothness and its derivative.
* `Skein.Bigon.exists_stripTurn_family`: the isotopy to the standard turn.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-! ### The new levels at both walls -/

/-- The new levels of the turn, at the right wall (`r = true`) and, mirrored, at the left wall
(`r = false`). -/
theorem exists_turnLevel_cond (r : Bool) {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ}
    (hy : x₁ < y₁ ∧ y₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < y₂ ∧ y₂ < x₂) {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hleg₀ : ∀ x ∈ Icc x₁ z₁, cond r (0 < deriv X x) (deriv X x < 0))
    (hleg₁ : ∀ x ∈ Icc z₂ x₂, cond r (deriv X x < 0) (0 < deriv X x)) {ξ mm : ℝ}
    (hlevel : cond r (mm < 0 ∧ ∀ x ∈ Icc x₁ x₂, X x < ξ + 4 * mm)
      (0 < mm ∧ ∀ x ∈ Icc x₁ x₂, ξ + 4 * mm < X x)) :
    ∃ (X' : ℝ → ℝ) (xc w : ℝ), 0 < w ∧ y₁ < xc - w ∧ xc - w < z₁ ∧ z₂ < xc + w ∧
      xc + w < y₂ ∧ ContDiff ℝ ∞ X' ∧ (∀ x, x ∉ Ioo y₁ y₂ → X' x = X x) ∧
      (∀ x, |x - xc| ≤ w → X' x = ξ + mm * ((x - xc) / w) ^ 2) ∧
      (∀ x ∈ Icc x₁ x₂, w < |x - xc| → cond r (X' x < ξ + mm) (ξ + mm < X' x)) ∧
      (∀ x ∈ Icc x₁ x₂, cond r (X x ≤ X' x ∧ X' x ≤ ξ) (ξ ≤ X' x ∧ X' x ≤ X x)) ∧
      (∀ x ∈ Icc x₁ x₂, x ≤ xc - w → cond r (0 < deriv X' x) (deriv X' x < 0)) ∧
      ∀ x ∈ Icc x₁ x₂, xc + w ≤ x → cond r (deriv X' x < 0) (0 < deriv X' x) := by
  cases r with
  | true =>
    simp only [cond_true] at hleg₀ hleg₁ hlevel ⊢
    exact exists_turnLevel hy hX hleg₀ hleg₁ hlevel.1 hlevel.2
  | false =>
    simp only [cond_false] at hleg₀ hleg₁ hlevel ⊢
    have hd : ∀ (F : ℝ → ℝ) (x : ℝ), deriv (fun x => 1 - F x) x = -deriv F x := fun F x =>
      deriv_const_sub 1
    obtain ⟨Z, xc, w, hw, h1, h2, h3, h4, hZ, hoff, hpar, hfar, hbtw, hd₀, hd₁⟩ :=
      exists_turnLevel hy (X := fun x => 1 - X x) (ξ := 1 - ξ) (m := -mm)
        (contDiff_const.sub hX)
        (fun x hx => by rw [hd]; linarith [hleg₀ x hx])
        (fun x hx => by rw [hd]; linarith [hleg₁ x hx]) (by linarith [hlevel.1])
        (fun x hx => by linarith [hlevel.2 x hx])
    refine ⟨fun x => 1 - Z x, xc, w, hw, h1, h2, h3, h4, contDiff_const.sub hZ,
      fun x hx => ?_, fun x hx => ?_, fun x hx hxw => ?_, fun x hx => ?_, fun x hx hxw => ?_,
      fun x hx hxw => ?_⟩
    · change 1 - Z x = X x
      rw [hoff x hx]
      ring
    · change 1 - Z x = ξ + mm * ((x - xc) / w) ^ 2
      rw [hpar x hx]
      ring
    · change ξ + mm < 1 - Z x
      linarith [hfar x hx hxw]
    · change ξ ≤ 1 - Z x ∧ 1 - Z x ≤ X x
      exact ⟨by linarith [(hbtw x hx).2], by linarith [(hbtw x hx).1]⟩
    · rw [hd]
      linarith [hd₀ x hx hxw]
    · rw [hd]
      linarith [hd₁ x hx hxw]

/-! ### The weight of a window, made global -/

/-- The weight of a window `[x₁, x₂]` continued by constants before and after the window. -/
def clampWeight (x₁ x₂ : ℝ) (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  S (max x₁ (min x x₂))

/-- On the window the continued weight is the weight. -/
theorem clampWeight_of_mem {x₁ x₂ x : ℝ} (S : ℝ → ℝ) (hx : x ∈ Icc x₁ x₂) :
    clampWeight x₁ x₂ S x = S x := by
  rw [clampWeight, min_eq_left hx.2, max_eq_right hx.1]

/-- Before the window the continued weight is the weight at the start of the window. -/
theorem clampWeight_of_le {x₁ x₂ x : ℝ} (S : ℝ → ℝ) (h : x₁ ≤ x₂) (hx : x ≤ x₁) :
    clampWeight x₁ x₂ S x = S x₁ := by
  rw [clampWeight, min_eq_left (hx.trans h), max_eq_left hx]

/-- After the window the continued weight is the weight at the end of the window. -/
theorem clampWeight_of_ge {x₁ x₂ x : ℝ} (S : ℝ → ℝ) (h : x₁ ≤ x₂) (hx : x₂ ≤ x) :
    clampWeight x₁ x₂ S x = S x₂ := by
  rw [clampWeight, min_eq_right hx, max_eq_right h]

/-- The continued weight of a weight which is `0` on the first leg `[x₁, z₁]` of the window is
`0` up to `z₁`. -/
theorem clampWeight_eq_zero {x₁ x₂ z₁ : ℝ} {S : ℝ → ℝ} (h : x₁ ≤ z₁) (hz : z₁ ≤ x₂)
    (hS : ∀ x ∈ Icc x₁ z₁, S x = 0) {x : ℝ} (hx : x ≤ z₁) : clampWeight x₁ x₂ S x = 0 := by
  rcases le_total x x₁ with h' | h'
  · rw [clampWeight_of_le S (h.trans hz) h']
    exact hS x₁ ⟨le_rfl, h⟩
  · rw [clampWeight_of_mem S ⟨h', hx.trans hz⟩]
    exact hS x ⟨h', hx⟩

/-- The continued weight of a weight which is `1` on the second leg `[z₂, x₂]` of the window is
`1` from `z₂` on. -/
theorem clampWeight_eq_one {x₁ x₂ z₂ : ℝ} {S : ℝ → ℝ} (h : z₂ ≤ x₂) (hz : x₁ ≤ z₂)
    (hS : ∀ x ∈ Icc z₂ x₂, S x = 1) {x : ℝ} (hx : z₂ ≤ x) : clampWeight x₁ x₂ S x = 1 := by
  rcases le_total x₂ x with h' | h'
  · rw [clampWeight_of_ge S (hz.trans h) h']
    exact hS x₂ ⟨h, le_rfl⟩
  · rw [clampWeight_of_mem S ⟨hz.trans hx, h'⟩]
    exact hS x ⟨hx, h'⟩

/-- Near each point the continued weight of a weight which is constant on the two legs of the
window is `0`, the weight, or `1`. -/
theorem clampWeight_eventuallyEq {x₁ x₂ z₁ z₂ : ℝ} {S : ℝ → ℝ} (h₁ : x₁ < z₁) (h₂ : z₁ < z₂)
    (h₃ : z₂ < x₂) (hS₀ : ∀ x ∈ Icc x₁ z₁, S x = 0) (hS₁ : ∀ x ∈ Icc z₂ x₂, S x = 1) (x : ℝ) :
    (x < z₁ ∧ clampWeight x₁ x₂ S =ᶠ[𝓝 x] fun _ => 0) ∨
      (x ∈ Ioo x₁ x₂ ∧ clampWeight x₁ x₂ S =ᶠ[𝓝 x] S) ∨
      (z₂ < x ∧ clampWeight x₁ x₂ S =ᶠ[𝓝 x] fun _ => 1) := by
  rcases lt_or_ge x z₁ with h | h
  · exact Or.inl ⟨h, Filter.mem_of_superset (Iio_mem_nhds h) fun y hy =>
      clampWeight_eq_zero h₁.le (by linarith) hS₀ (le_of_lt hy)⟩
  rcases lt_or_ge x x₂ with h' | h'
  · exact Or.inr (Or.inl ⟨⟨by linarith, h'⟩,
      Filter.mem_of_superset (Ioo_mem_nhds (by linarith : x₁ < x) h') fun y hy =>
        clampWeight_of_mem S ⟨hy.1.le, hy.2.le⟩⟩)
  · exact Or.inr (Or.inr ⟨by linarith, Filter.mem_of_superset
      (Ioi_mem_nhds (by linarith : z₂ < x)) fun y hy =>
        clampWeight_eq_one h₃.le (by linarith) hS₁ (le_of_lt hy)⟩)

/-- The continued weight of a smooth weight which is constant on the two legs of the window is
smooth. -/
theorem contDiff_clampWeight {x₁ x₂ z₁ z₂ : ℝ} {S : ℝ → ℝ} (h₁ : x₁ < z₁) (h₂ : z₁ < z₂)
    (h₃ : z₂ < x₂) (hS : ContDiff ℝ ∞ S) (hS₀ : ∀ x ∈ Icc x₁ z₁, S x = 0)
    (hS₁ : ∀ x ∈ Icc z₂ x₂, S x = 1) : ContDiff ℝ ∞ (clampWeight x₁ x₂ S) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases clampWeight_eventuallyEq h₁ h₂ h₃ hS₀ hS₁ x with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact contDiffAt_const.congr_of_eventuallyEq h
  · exact hS.contDiffAt.congr_of_eventuallyEq h
  · exact contDiffAt_const.congr_of_eventuallyEq h

/-- The derivative of the continued weight is `0` or the derivative of the weight at a point
of the open window. -/
theorem deriv_clampWeight {x₁ x₂ z₁ z₂ : ℝ} {S : ℝ → ℝ} (h₁ : x₁ < z₁) (h₂ : z₁ < z₂)
    (h₃ : z₂ < x₂) (hS₀ : ∀ x ∈ Icc x₁ z₁, S x = 0) (hS₁ : ∀ x ∈ Icc z₂ x₂, S x = 1) (x : ℝ) :
    ((x < z₁ ∨ z₂ < x) ∧ deriv (clampWeight x₁ x₂ S) x = 0) ∨
      (x ∈ Ioo x₁ x₂ ∧ deriv (clampWeight x₁ x₂ S) x = deriv S x) := by
  rcases clampWeight_eventuallyEq h₁ h₂ h₃ hS₀ hS₁ x with ⟨hx, h⟩ | ⟨hx, h⟩ | ⟨hx, h⟩
  · exact Or.inl ⟨Or.inl hx, by rw [h.deriv_eq, deriv_const]⟩
  · exact Or.inr ⟨hx, h.deriv_eq⟩
  · exact Or.inl ⟨Or.inr hx, by rw [h.deriv_eq, deriv_const]⟩

/-! ### The turn of the strip -/

/-- **The turn of the strip.**  Let a window `x ∈ [x₁, x₂]` of the component `k₀` of a tangle
germ in the thickened strip be, at the parameters `s₀ + ℓ x`, in the ruled form of the bigon:
its point of level `X x`, second coordinate `e₀.1 + Sr x (e₁.1 - e₀.1)` and height
`(1 - Sr x) h₀ t + Sr x h₁ t`, where the weight `Sr` is `0` on the first leg `[x₁, z₁]`, `1` on
the second leg `[z₂, x₂]` and monotone, the level goes strictly towards the wall (the right
wall for `r = true`, the left wall for `r = false`) on the first leg and strictly away from it
on the second, the level is regular where the weight is stationary, and the levels of the
window lie between the level `X x₁` and the parabola of tip `ξ` and coefficient `mm` up to its
parameter `2`.  Suppose that the cores of the germ meet the slab of the levels between `X x₁`
and `ξ` over the segment from `e₀` to `e₁` only in the window.  Then an isotopy of tangle
germs starting at the germ, equal to it off the arc of the inner window `(y₁, y₂)`, ends at a
germ whose window has, for heights `|t| ≤ ρ / 3`, the same ruled form with new levels `X'` and
the weight `smoothTransition (((x - xc) / w + 1) / 2)`: the new levels are `X` off the inner
window, the parabola `ξ + mm θ²`, `θ = (x - xc) / w`, for `|θ| ≤ 1`, beyond the level
`ξ + mm` of its feet elsewhere on the window, and on the side of `X x₁` away from the wall
throughout. -/
theorem exists_stripTurn_family (r : Bool)
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {k₀ : Fin n ⊕ Fin m}
    {s₀ ℓ x₁ x₂ y₁ y₂ z₁ z₂ ρ : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hρ : 0 < ρ)
    (hy : x₁ < y₁ ∧ y₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    {e₀ e₁ : ℝ × ℝ} (he : e₀.1 ≠ e₁.1) {h₀ h₁ : ℝ → ℝ} (hh₀ : ContDiff ℝ ∞ h₀)
    (hh₁ : ContDiff ℝ ∞ h₁) (h₀0 : h₀ 0 = e₀.2) (h₁0 : h₁ 0 = e₁.2) (hd₀ : 0 < deriv h₀ 0)
    (hd₁ : 0 < deriv h₁ 0) {X Sr : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hS : ContDiff ℝ ∞ Sr)
    (hform : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ ρ → Sum.elim c a k₀ (s₀ + ℓ * x, t) =
      stripPt (X x) (e₀.1 + Sr x * (e₁.1 - e₀.1)) ((1 - Sr x) * h₀ t + Sr x * h₁ t))
    (hS₀ : ∀ x ∈ Icc x₁ z₁, Sr x = 0) (hS₁ : ∀ x ∈ Icc z₂ x₂, Sr x = 1)
    (hSm : ∀ x ∈ Icc x₁ x₂, 0 ≤ deriv Sr x)
    (hreg : ∀ x ∈ Icc x₁ x₂, deriv Sr x = 0 → deriv X x ≠ 0)
    (hleg₀ : ∀ x ∈ Icc x₁ z₁, cond r (0 < deriv X x) (deriv X x < 0))
    (hleg₁ : ∀ x ∈ Icc z₂ x₂, cond r (deriv X x < 0) (0 < deriv X x))
    (hX01 : X x₁ ∈ Ioo (0 : ℝ) 1)
    (hlo : ∀ x ∈ Icc x₁ x₂, cond r (X x₁ ≤ X x) (X x ≤ X x₁)) {ξ mm : ℝ}
    (hlevel : cond r (mm < 0 ∧ ξ < 1 ∧ ∀ x ∈ Icc x₁ x₂, X x < ξ + 4 * mm)
      (0 < mm ∧ 0 < ξ ∧ ∀ x ∈ Icc x₁ x₂, ξ + 4 * mm < X x))
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ v S' : ℝ, S' ∈ Icc (0 : ℝ) 1 →
      cond r (X x₁ ≤ v ∧ v ≤ ξ) (ξ ≤ v ∧ v ≤ X x₁) →
      core c a k s = stripPt v (e₀.1 + S' * (e₁.1 - e₀.1)) ((1 - S') * e₀.2 + S' * e₁.2) →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x)) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ),
      IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A ∧ C 0 = c ∧ A 0 = a ∧
      (∀ u ∈ Icc (0 : ℝ) 1, EqOffArc (C u) c (A u) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂)) ∧
      ∃ (X' : ℝ → ℝ) (xc w : ℝ), 0 < w ∧ y₁ < xc - w ∧ xc + w < y₂ ∧ ContDiff ℝ ∞ X' ∧
        (∀ x, x ∉ Ioo y₁ y₂ → X' x = X x) ∧
        (∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ ρ / 3 → Sum.elim (C 1) (A 1) k₀ (s₀ + ℓ * x, t) =
          stripPt (X' x)
            (e₀.1 + Real.smoothTransition (((x - xc) / w + 1) / 2) * (e₁.1 - e₀.1))
            ((1 - Real.smoothTransition (((x - xc) / w + 1) / 2)) * h₀ t +
              Real.smoothTransition (((x - xc) / w + 1) / 2) * h₁ t)) ∧
        (∀ x, |x - xc| ≤ w → X' x = ξ + mm * ((x - xc) / w) ^ 2) ∧
        (∀ x ∈ Icc x₁ x₂, w < |x - xc| → cond r (X' x < ξ + mm) (ξ + mm < X' x)) ∧
        ∀ x ∈ Icc x₁ x₂, cond r (X x₁ ≤ X' x) (X' x ≤ X x₁) := by
  obtain ⟨hx₁y₁, hy₁z₁, hz₁z₂, hz₂y₂, hy₂x₂⟩ := hy
  -- the new levels
  obtain ⟨X', xc, w, hw, hyw, hwz, hzw, hwy, hX', hX'off, hX'par, hX'far, hX'btw, hX'd₀,
      hX'd₁⟩ := exists_turnLevel_cond r ⟨hx₁y₁, hy₁z₁, hz₁z₂, hz₂y₂, hy₂x₂⟩ hX hleg₀ hleg₁
    (ξ := ξ) (mm := mm) (by
      cases r
      · exact ⟨hlevel.1, hlevel.2.2⟩
      · exact ⟨hlevel.1, hlevel.2.2⟩)
  -- the levels between the ends of the window and the tip
  have hPX : ∀ x ∈ Icc x₁ x₂, cond r (X x₁ ≤ X x ∧ X x ≤ ξ) (ξ ≤ X x ∧ X x ≤ X x₁) := by
    intro x hx
    have h1 := hlo x hx
    have h2 := hX'btw x hx
    cases r
    · exact ⟨h2.1.trans h2.2, h1⟩
    · exact ⟨h1, h2.1.trans h2.2⟩
  have hPX' : ∀ x ∈ Icc x₁ x₂, cond r (X x₁ ≤ X' x ∧ X' x ≤ ξ) (ξ ≤ X' x ∧ X' x ≤ X x₁) := by
    intro x hx
    have h1 := hlo x hx
    have h2 := hX'btw x hx
    cases r
    · exact ⟨h2.1, h2.2.trans h1⟩
    · exact ⟨h1.trans h2.1, h2.2⟩
  have hPconv : ∀ v₀ v₁ u : ℝ, u ∈ Icc (0 : ℝ) 1 →
      cond r (X x₁ ≤ v₀ ∧ v₀ ≤ ξ) (ξ ≤ v₀ ∧ v₀ ≤ X x₁) →
      cond r (X x₁ ≤ v₁ ∧ v₁ ≤ ξ) (ξ ≤ v₁ ∧ v₁ ≤ X x₁) →
      cond r (X x₁ ≤ (1 - u) * v₀ + u * v₁ ∧ (1 - u) * v₀ + u * v₁ ≤ ξ)
        (ξ ≤ (1 - u) * v₀ + u * v₁ ∧ (1 - u) * v₀ + u * v₁ ≤ X x₁) := by
    intro v₀ v₁ u hu h0 h1
    have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
    cases r
    · exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h0.1 hu1, mul_le_mul_of_nonneg_left h1.1 hu.1],
        by nlinarith [mul_le_mul_of_nonneg_left h0.2 hu1, mul_le_mul_of_nonneg_left h1.2 hu.1]⟩
    · exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h0.1 hu1, mul_le_mul_of_nonneg_left h1.1 hu.1],
        by nlinarith [mul_le_mul_of_nonneg_left h0.2 hu1, mul_le_mul_of_nonneg_left h1.2 hu.1]⟩
  -- these levels stay away from the walls
  obtain ⟨ε, hε, hε2, hlev⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      ∀ v, cond r (X x₁ ≤ v ∧ v ≤ ξ) (ξ ≤ v ∧ v ≤ X x₁) → v ∈ Icc ε (1 - ε) := by
    cases r
    · refine ⟨min (min ξ (1 - X x₁)) (1 / 4), lt_min (lt_min hlevel.2.1 (by linarith [hX01.2]))
        (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun v hv => ⟨?_, ?_⟩⟩
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans hv.1
      · have h1 : min (min ξ (1 - X x₁)) (1 / 4) ≤ 1 - X x₁ :=
          (min_le_left _ _).trans (min_le_right _ _)
        linarith [hv.2]
    · refine ⟨min (min (X x₁) (1 - ξ)) (1 / 4), lt_min (lt_min hX01.1 (by linarith [hlevel.2.1]))
        (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun v hv => ⟨?_, ?_⟩⟩
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans hv.1
      · have h1 : min (min (X x₁) (1 - ξ)) (1 / 4) ≤ 1 - ξ :=
          (min_le_left _ _).trans (min_le_right _ _)
        linarith [hv.2]
  obtain ⟨W, e, hψ, -, -⟩ := exists_isWallChart_stripMid hε hε2
  -- the derivatives of the levels on the two legs
  have hlegX₀ : ∀ x ∈ Icc x₁ x₂, x ≤ xc - w → 0 < deriv X x * deriv X' x := by
    intro x hx hxw
    have h1 := hleg₀ x ⟨hx.1, by linarith⟩
    have h2 := hX'd₀ x hx hxw
    cases r
    · exact mul_pos_of_neg_of_neg h1 h2
    · exact mul_pos h1 h2
  have hlegX₁ : ∀ x ∈ Icc x₁ x₂, xc + w ≤ x → 0 < deriv X x * deriv X' x := by
    intro x hx hxw
    have h1 := hleg₁ x ⟨by linarith, hx.2⟩
    have h2 := hX'd₁ x hx hxw
    cases r
    · exact mul_pos h1 h2
    · exact mul_pos_of_neg_of_neg h1 h2
  have hlegne₀ : ∀ x ∈ Icc x₁ z₁, deriv X x ≠ 0 := by
    intro x hx
    have h1 := hleg₀ x hx
    cases r
    · exact h1.ne
    · exact h1.ne'
  have hlegne₁ : ∀ x ∈ Icc z₂ x₂, deriv X x ≠ 0 := by
    intro x hx
    have h1 := hleg₁ x hx
    cases r
    · exact h1.ne'
    · exact h1.ne
  -- the weight of the window, made global
  have hScsm : ContDiff ℝ ∞ (clampWeight x₁ x₂ Sr) :=
    contDiff_clampWeight (hx₁y₁.trans hy₁z₁) hz₁z₂ (hz₂y₂.trans hy₂x₂) hS hS₀ hS₁
  have hSr01 : ∀ x ∈ Icc x₁ x₂, Sr x ∈ Icc (0 : ℝ) 1 := by
    have hmono : MonotoneOn Sr (Icc x₁ x₂) :=
      monotoneOn_of_deriv_nonneg (convex_Icc x₁ x₂) hS.continuous.continuousOn
        (hS.differentiable (by simp)).differentiableOn fun x hx => hSm x (interior_subset hx)
    have hx₁ : x₁ ∈ Icc x₁ x₂ := ⟨le_rfl, by linarith⟩
    have hx₂ : x₂ ∈ Icc x₁ x₂ := ⟨by linarith, le_rfl⟩
    intro x hx
    have h0 := hmono hx₁ hx hx.1
    have h1 := hmono hx hx₂ hx.2
    rw [hS₀ x₁ ⟨le_rfl, by linarith⟩] at h0
    rw [hS₁ x₂ ⟨by linarith, le_rfl⟩] at h1
    exact ⟨h0, h1⟩
  -- the new weight
  have hθ : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((x - xc) / w + 1) / 2) (1 / (2 * w)) x := by
    intro x
    have h := ((((hasDerivAt_id x).sub_const xc).div_const w).add_const 1).div_const 2
    have e : (1 : ℝ) / (2 * w) = 1 / w / 2 := by rw [div_div, mul_comm]
    rw [e]
    exact h
  have hS₁sm : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (((x - xc) / w + 1) / 2) :=
    Real.smoothTransition.contDiff.comp
      ((((contDiff_id.sub contDiff_const).div_const w).add contDiff_const).div_const 2)
  have hS₁zero : ∀ x, x ≤ xc - w → Real.smoothTransition (((x - xc) / w + 1) / 2) = 0 := by
    intro x hx
    have h1 : (x - xc) / w ≤ -1 := by
      rw [div_le_iff₀ hw]
      linarith
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hS₁one : ∀ x, xc + w ≤ x → Real.smoothTransition (((x - xc) / w + 1) / 2) = 1 := by
    intro x hx
    have h1 : 1 ≤ (x - xc) / w := by
      rw [le_div_iff₀ hw]
      linarith
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hS₁mono : ∀ x,
      0 ≤ deriv (fun x : ℝ => Real.smoothTransition (((x - xc) / w + 1) / 2)) x := by
    intro x
    refine Monotone.deriv_nonneg (Real.smoothTransition.monotone.comp fun p q hpq => ?_)
    have h1 : (p - xc) / w ≤ (q - xc) / w := div_le_div_of_nonneg_right (by linarith) hw.le
    change ((p - xc) / w + 1) / 2 ≤ ((q - xc) / w + 1) / 2
    linarith
  have hS₁stat : ∀ x, deriv (fun x : ℝ => Real.smoothTransition (((x - xc) / w + 1) / 2)) x = 0 →
      x ≤ xc - w ∨ xc + w ≤ x := by
    intro x hx
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have h1 : -1 < (x - xc) / w := by
      rw [lt_div_iff₀ hw]
      linarith [hcon.1]
    have h2 : (x - xc) / w < 1 := by
      rw [div_lt_iff₀ hw]
      linarith [hcon.2]
    have hpos := Real.deriv_smoothTransition_pos (t := ((x - xc) / w + 1) / 2) (by linarith)
      (by linarith)
    have hd : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (((x - xc) / w + 1) / 2)) (((x - xc) / w + 1) / 2) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
    have hcomp := (hd.comp x (hθ x)).deriv
    have hcomp' : deriv (fun x : ℝ => Real.smoothTransition (((x - xc) / w + 1) / 2)) x =
        deriv Real.smoothTransition (((x - xc) / w + 1) / 2) * (1 / (2 * w)) := hcomp
    rw [hcomp'] at hx
    have : 0 < deriv Real.smoothTransition (((x - xc) / w + 1) / 2) * (1 / (2 * w)) := by
      positivity
    linarith
  -- the implant
  obtain ⟨C, A, hfam, hC0, hA0, hoffArc, hwinEq⟩ :=
    exists_implant_ruledBand (k₀ := k₀) (b₀ := e₀.1) (b₁ := e₁.1) (G₀ := X)
      (S₀ := clampWeight x₁ x₂ Sr) (G₁ := X')
      (S₁ := fun x : ℝ => Real.smoothTransition (((x - xc) / w + 1) / 2))
      (Q := {q | cond r (X x₁ ≤ q 0 ∧ q 0 ≤ ξ) (ξ ≤ q 0 ∧ q 0 ≤ X x₁) ∧ ∃ S' ∈ Icc (0 : ℝ) 1,
        q 1 = e₀.1 + S' * (e₁.1 - e₀.1) ∧ q 2 = (1 - S') * e₀.2 + S' * e₁.2})
      hψ hg hℓ hlt hρ ⟨hx₁y₁, hy₁z₁.trans (hz₁z₂.trans hz₂y₂), hy₂x₂⟩ hwin he hh₀ hh₁ hd₀ hd₁ hX
      hScsm hX' hS₁sm
      (fun x hx t ht => by
        simp only [ruledBand]
        rw [stripChart_stripMid_mk hε (hlev _ (hPX x hx)), clampWeight_of_mem Sr hx]
        exact hform x hx t ht)
      (fun x hx => by
        refine ⟨hX'off x hx, ?_⟩
        rcases le_or_gt x y₁ with h | h
        · rw [hS₁zero x (by linarith),
            clampWeight_eq_zero (hx₁y₁.trans hy₁z₁).le (by linarith) hS₀ (by linarith)]
        · have h' : y₂ ≤ x := not_lt.1 fun h' => hx ⟨h, h'⟩
          rw [hS₁one x (by linarith),
            clampWeight_eq_one (hz₂y₂.trans hy₂x₂).le (by linarith) hS₁ (by linarith)])
      (fun x hx => ⟨by rw [clampWeight_of_mem Sr hx]; exact hSr01 x hx,
        Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      (fun x hx => by
        refine ⟨?_, hS₁mono x⟩
        rcases deriv_clampWeight (hx₁y₁.trans hy₁z₁) hz₁z₂ (hz₂y₂.trans hy₂x₂) hS₀ hS₁ x with
          ⟨-, h⟩ | ⟨-, h⟩
        · rw [h]
        · rw [h]
          exact hSm x hx)
      (fun x hx => by
        refine ⟨fun h0 => ?_, fun h0 => ?_, fun _ h0 => ?_⟩
        · rcases le_or_gt x z₁ with h | h
          · exact hlegne₀ x ⟨hx.1, h⟩
          rcases le_or_gt z₂ x with h' | h'
          · exact hlegne₁ x ⟨h', hx.2⟩
          rcases deriv_clampWeight (hx₁y₁.trans hy₁z₁) hz₁z₂ (hz₂y₂.trans hy₂x₂) hS₀ hS₁ x with
            ⟨h'' | h'', -⟩ | ⟨-, h''⟩
          · linarith
          · linarith
          · rw [h''] at h0
            exact hreg x hx h0
        · rcases hS₁stat x h0 with h | h
          · exact (right_ne_zero_of_mul (hlegX₀ x hx h).ne')
          · exact (right_ne_zero_of_mul (hlegX₁ x hx h).ne')
        · rcases hS₁stat x h0 with h | h
          · exact hlegX₀ x hx h
          · exact hlegX₁ x hx h)
      (fun k s hs hmem => by
        obtain ⟨q, ⟨hP, S', hS', h1, h2⟩, hq⟩ := hmem
        rw [stripChart_stripMid_of_mem hε (hlev _ hP), h1, h2] at hq
        exact hfree k s hs (q 0) S' hS' hP hq.symm)
      (fun u hu x hx => by
        refine ⟨hPconv (X x) (X' x) u hu (hPX x hx) (hPX' x hx),
          profileLine (clampWeight x₁ x₂ Sr)
            (fun x : ℝ => Real.smoothTransition (((x - xc) / w + 1) / 2)) u x, ⟨?_, ?_⟩, rfl, ?_⟩
        · have h1 : 0 ≤ clampWeight x₁ x₂ Sr x := by
            rw [clampWeight_of_mem Sr hx]
            exact (hSr01 x hx).1
          exact add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) h1)
            (mul_nonneg hu.1 (Real.smoothTransition.nonneg _))
        · have h1 : clampWeight x₁ x₂ Sr x ≤ 1 := by
            rw [clampWeight_of_mem Sr hx]
            exact (hSr01 x hx).2
          have h2 : Real.smoothTransition (((x - xc) / w + 1) / 2) ≤ 1 :=
            Real.smoothTransition.le_one _
          have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hu.2)
          have h4 := mul_le_mul_of_nonneg_left h2 hu.1
          change (1 - u) * clampWeight x₁ x₂ Sr x +
            u * Real.smoothTransition (((x - xc) / w + 1) / 2) ≤ 1
          linarith
        · simp only [ruledBand_apply_two, h₀0, h₁0])
  refine ⟨C, A, hfam, hC0, hA0, fun u _ => hoffArc u, X', xc, w, hw, hyw, hwy, hX', hX'off,
    fun x hx t ht => ?_, hX'par, hX'far, fun x hx => ?_⟩
  · rw [hwinEq x hx t ht]
    simp only [ruledBand]
    exact stripChart_stripMid_mk hε (hlev _ (hPX' x hx)) _ _
  · have h := hPX' x hx
    cases r
    · exact h.2
    · exact h.1

end Skein.Bigon
