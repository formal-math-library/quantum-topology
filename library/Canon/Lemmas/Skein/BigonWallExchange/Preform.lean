/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Form
import Canon.Lemmas.Skein.BigonWallExchange.ThinGermFamily
import Canon.Lemmas.Skein.Wall.OffWall

/-!
# The normal form of an exchange at a wall, before the bands are made thinner

The moves which bring a pair of germs of tangles of the strip into the normal form of an
exchange of states at a wall (`Skein.Bigon.IsWallExchangeForm`) control the bands of the germs
only up to some width `ρ` across the cores.  This file states the normal form with this width:
every clause on transversals is a clause on the bands at the parameters of the cores, for the
transversal parameters `|t| ≤ ρ`.  The thinner bands `Skein.thinBand η`, for `η ≤ 2 ρ`, of a
pair of germs in this form are in the normal form.

## Main definitions and statements

* `Skein.Bigon.IsWallExchangePreform`: the normal form up to the width `ρ`.
* `Skein.Bigon.IsWallExchangePreform.thinBand`: the thinner bands are in the normal form.
* `Skein.Bigon.isWallExchangePreform_of_legs`: the normal form up to a width, from a region
  off which the two germs have the same bands and a set of leg transversals which carries their
  bands in the region.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- **The normal form of an exchange at a wall, up to the width `ρ`.**  The clauses of
`Skein.Bigon.IsWallExchangeForm`, those on transversals being asked of the bands at the
parameters of the cores and for the transversal parameters `|t| ≤ ρ` only: a band of one germ
through a core point outside the zone, off the walls, is a band of the other germ up to this
width, and the bands of the second germ through the points of the turn are vertical up to this
width. -/
structure IsWallExchangePreform (r : Bool) {n₁ m₁ n₃ m₃ : ℕ}
    (c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (ju jl : Fin m₁) (eu el : Bool)
    (e₀ e₁ : ℝ × ℝ) (ξ m ε ρ : ℝ) : Prop where
  /-- The first system of bands is a germ of a tangle of the strip. -/
  germ₁ : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₁ a₁
  /-- The second system of bands is a germ of a tangle of the strip. -/
  germ₃ : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃
  /-- The first germ is straight near the walls. -/
  straight : IsStraightEnded c₁ a₁
  /-- The lower end of the picture. -/
  lower : a₁ jl (Skein.endParam el, 0) = segPt e₀ (wallX r)
  /-- The upper end of the picture. -/
  upper : a₁ ju (Skein.endParam eu, 0) = segPt e₁ (wallX r)
  /-- The end over `e₀` is the lower one. -/
  height_lt : e₀.2 < e₁.2
  /-- The positive order of the two ends. -/
  positive : cond r (e₀.1 < e₁.1) (e₁.1 < e₀.1)
  /-- The turn lies in the zone of the straight legs, its tip towards the wall. -/
  level : cond r (m < 0 ∧ 5 / 6 < ξ + m ∧ ξ < 1) (0 < m ∧ ξ + m < 1 / 6 ∧ 0 < ξ)
  /-- The distance from the ends up to which the two germs have the same arcs. -/
  pos : 0 < ε
  /-- The width up to which the bands are controlled. -/
  width : 0 < ρ
  /-- Every end of `a₃` is identically an end of `a₁`. -/
  ends₃ : SameEndGerms a₁ a₃ ε
  /-- Every end of `a₁`, except the two of the picture, is identically an end of `a₃`. -/
  ends₁ : ∀ (j : Fin m₁) (e : Bool), (j, e) ≠ (ju, eu) → (j, e) ≠ (jl, el) →
    ∃ (j' : Fin m₃) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
      a₁ j (endAt e τ, s) = a₃ j' (endAt e' τ, s)
  /-- The band of the first germ through a core point outside the zone, off the walls, is up to
  the width `ρ` a band of the second. -/
  trans₁ : ∀ k, ∀ s ∈ coreDom (n := n₁) (m := m₁) k,
    core c₁ a₁ k s ∉ exchangeZone r e₀ e₁ ξ m →
    (core c₁ a₁ k s).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
    ∃ k', ∃ s' ∈ coreDom (n := n₃) (m := m₃) k', ∀ t, |t| ≤ ρ →
      Sum.elim c₁ a₁ k (s, t) = Sum.elim c₃ a₃ k' (s', t)
  /-- The band of the second germ through a core point outside the zone, off the walls, is up
  to the width `ρ` a band of the first. -/
  trans₃ : ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
    core c₃ a₃ k s ∉ exchangeZone r e₀ e₁ ξ m →
    (core c₃ a₃ k s).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
    ∃ k', ∃ s' ∈ coreDom (n := n₁) (m := m₁) k', ∀ t, |t| ≤ ρ →
      Sum.elim c₃ a₃ k (s, t) = Sum.elim c₁ a₁ k' (s', t)
  /-- In the zone the cores of the first germ are the two legs. -/
  core₁ : ∀ k, ∀ s ∈ coreDom (n := n₁) (m := m₁) k,
    core c₁ a₁ k s ∈ exchangeZone r e₀ e₁ ξ m →
    core c₁ a₁ k s = segPt e₀ (core c₁ a₁ k s).1.1 ∨
      core c₁ a₁ k s = segPt e₁ (core c₁ a₁ k s).1.1
  /-- In the zone the cores of the second germ are points of the turn. -/
  core₃ : ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
    core c₃ a₃ k s ∈ exchangeZone r e₀ e₁ ξ m →
    core c₃ a₃ k s ∈ range (stripTurnPt e₀ e₁ ξ m)
  /-- The turn is made of cores of the second germ, whose bands are vertical up to the width
  `ρ` and run through upwards. -/
  turnCore : ∀ τ ∈ Icc (-1 : ℝ) 1, ∃ k, ∃ s ∈ coreDom (n := n₃) (m := m₃) k,
    core c₃ a₃ k s = stripTurnPt e₀ e₁ ξ m τ ∧
    (∀ t, |t| ≤ ρ → (Sum.elim c₃ a₃ k (s, t)).1 = (core c₃ a₃ k s).1) ∧
    0 < deriv (fun t => (Sum.elim c₃ a₃ k (s, t)).2) 0
  /-- The ends of the second germ on the wall are in order. -/
  ordered : IsWallOrdered a₃ (wallX r)
  /-- Each end of the second germ on the wall is below and before the two ends of the picture,
  or above and after them. -/
  gap : ∀ (j : Fin m₃) (b : Bool), ((a₃ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r →
    ((a₃ j (Skein.endParam b, 0)).2 < e₀.2 ∧ (a₃ j (Skein.endParam b, 0)).1.2 < min e₀.1 e₁.1) ∨
      (e₁.2 < (a₃ j (Skein.endParam b, 0)).2 ∧ max e₀.1 e₁.1 < (a₃ j (Skein.endParam b, 0)).1.2)

variable {r : Bool} {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {e₀ e₁ : ℝ × ℝ} {ξ m ε ρ : ℝ}

/-- **The thinner bands of a pair of germs in the normal form up to a width are in the normal
form.**  If the pair `(c₁, a₁)`, `(c₃, a₃)` is in the normal form of an exchange at a wall up
to the width `ρ`, the bands made thinner by a factor `η ≤ 2 ρ` are in the normal form: their
transversals, read for the parameters of `[-1/2, 1/2]`, lie within the width `ρ` of the
cores. -/
theorem IsWallExchangePreform.thinBand
    (h : IsWallExchangePreform r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε ρ) {η : ℝ} (hη : 0 < η)
    (hηρ : η ≤ 2 * ρ) :
    IsWallExchangeForm r (Skein.thinBand η c₁) (Skein.thinBand η a₁) (Skein.thinBand η c₃)
      (Skein.thinBand η a₃) ju jl eu el e₀ e₁ ξ m ε := by
  -- a transversal parameter of the thinner bands lies within the width
  have hwid : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |η * t| ≤ ρ := by
    intro t ht
    rw [abs_le]
    constructor
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]
  have h0 : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  refine
    { germ₁ := h.germ₁.thinBand hη
      germ₃ := h.germ₃.thinBand hη
      straight := h.straight.thinBand η
      lower := by rw [thinBand_apply_zero]; exact h.lower
      upper := by rw [thinBand_apply_zero]; exact h.upper
      height_lt := h.height_lt
      positive := h.positive
      level := h.level
      pos := h.pos
      ends₃ := h.ends₃.thinBand η
      ends₁ := ?_
      trans₁ := ?_
      trans₃ := ?_
      core₁ := ?_
      core₃ := ?_
      turnCore := ?_
      ordered := isWallOrdered_thinBand_iff.2 h.ordered
      gap := ?_ }
  · intro j e hu hl
    obtain ⟨j', e', hje⟩ := h.ends₁ j e hu hl
    refine ⟨j', e', fun τ hτ s => ?_⟩
    rw [thinBand_apply, thinBand_apply]
    exact hje τ hτ (η * s)
  · intro f hf hz hbd
    obtain ⟨k, s, hs, hk⟩ := isTransversal_thinBand_iff.1 hf
    have hc : core c₁ a₁ k s = f 0 := by
      have := hk 0 h0
      rwa [mul_zero, ← core_eq_elim] at this
    obtain ⟨k', s', hs', heq⟩ := h.trans₁ k s hs (hc ▸ hz) (hc ▸ hbd)
    exact isTransversal_thinBand_iff.2
      ⟨k', s', hs', fun t ht => (heq (η * t) (hwid t ht)).symm.trans (hk t ht)⟩
  · intro f hf hz hbd
    obtain ⟨k, s, hs, hk⟩ := isTransversal_thinBand_iff.1 hf
    have hc : core c₃ a₃ k s = f 0 := by
      have := hk 0 h0
      rwa [mul_zero, ← core_eq_elim] at this
    obtain ⟨k', s', hs', heq⟩ := h.trans₃ k s hs (hc ▸ hz) (hc ▸ hbd)
    exact isTransversal_thinBand_iff.2
      ⟨k', s', hs', fun t ht => (heq (η * t) (hwid t ht)).symm.trans (hk t ht)⟩
  · intro f hf hz
    obtain ⟨k, s, hs, hk⟩ := isTransversal_thinBand_iff.1 hf
    have hc : core c₁ a₁ k s = f 0 := by
      have := hk 0 h0
      rwa [mul_zero, ← core_eq_elim] at this
    have := h.core₁ k s hs (hc ▸ hz)
    rwa [hc] at this
  · intro f hf hz
    obtain ⟨k, s, hs, hk⟩ := isTransversal_thinBand_iff.1 hf
    have hc : core c₃ a₃ k s = f 0 := by
      have := hk 0 h0
      rwa [mul_zero, ← core_eq_elim] at this
    have := h.core₃ k s hs (hc ▸ hz)
    rwa [hc] at this
  · intro τ hτ
    obtain ⟨k, s, hs, hcore, hvert, hder⟩ := h.turnCore τ hτ
    refine ⟨fun t => ((core c₃ a₃ k s).1, (Sum.elim c₃ a₃ k (s, η * t)).2), ?_, ?_, fun t => rfl,
      ?_⟩
    · exact isTransversal_thinBand_iff.2
        ⟨k, s, hs, fun t ht => Prod.ext (hvert (η * t) (hwid t ht)) rfl⟩
    · rw [← hcore]
      refine Prod.ext rfl ?_
      change (Sum.elim c₃ a₃ k (s, η * 0)).2 = (core c₃ a₃ k s).2
      rw [mul_zero, ← core_eq_elim]
    · have e := deriv_comp_mul_left η (fun t' => (Sum.elim c₃ a₃ k (s, t')).2) 0
      rw [mul_zero, smul_eq_mul] at e
      change 0 < deriv (fun t => (Sum.elim c₃ a₃ k (s, η * t)).2) 0
      rw [e]
      exact mul_pos hη hder
  · intro j b hb
    rw [thinBand_apply_zero] at hb ⊢
    exact h.gap j b hb

/-- **The normal form up to a width, from the legs of the two germs.**  Let `P` be a region of
the thickened strip which contains the zone of the picture except for its points on the wall,
and `𝓛` a set of maps of the line, the *leg transversals*.  Suppose that

* a band of one germ through a core point outside `P`, off the walls, is up to the width `ρ` a
  band of the other germ;
* the band of the first germ through a core point in `P` is a leg transversal, and the band of
  the second germ through a core point in `P` is a leg transversal through a point outside the
  zone, unless its core point is a point of the turn;
* every leg transversal through a point outside the zone, off the walls, is a band of each of
  the two germs, and a leg transversal through a point of the zone passes through a point of
  one of the two legs;
* the points of the turn are core points of the second germ, whose bands there are vertical up
  to the width `ρ` and run through upwards, and the two end points of the picture are not core
  points of the second germ.

Then the pair is in the normal form of an exchange up to the width `ρ`, provided it has the
other properties of this form: those of the ends. -/
theorem isWallExchangePreform_of_legs
    (hg₁ : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₁ a₁)
    (hg₃ : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃)
    (hstr : IsStraightEnded c₁ a₁) (hlow : a₁ jl (Skein.endParam el, 0) = segPt e₀ (wallX r))
    (hup : a₁ ju (Skein.endParam eu, 0) = segPt e₁ (wallX r)) (hht : e₀.2 < e₁.2)
    (hpos : cond r (e₀.1 < e₁.1) (e₁.1 < e₀.1))
    (hlev : cond r (m < 0 ∧ 5 / 6 < ξ + m ∧ ξ < 1) (0 < m ∧ ξ + m < 1 / 6 ∧ 0 < ξ))
    (hε : 0 < ε) (hρ : 0 < ρ) (hends₃ : SameEndGerms a₁ a₃ ε)
    (hends₁ : ∀ (j : Fin m₁) (e : Bool), (j, e) ≠ (ju, eu) → (j, e) ≠ (jl, el) →
      ∃ (j' : Fin m₃) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
        a₁ j (endAt e τ, s) = a₃ j' (endAt e' τ, s))
    (hord : IsWallOrdered a₃ (wallX r))
    (hgap : ∀ (j : Fin m₃) (b : Bool), ((a₃ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r →
      ((a₃ j (Skein.endParam b, 0)).2 < e₀.2 ∧
          (a₃ j (Skein.endParam b, 0)).1.2 < min e₀.1 e₁.1) ∨
        (e₁.2 < (a₃ j (Skein.endParam b, 0)).2 ∧
          max e₀.1 e₁.1 < (a₃ j (Skein.endParam b, 0)).1.2))
    {P : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {𝓛 : Set (ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)}
    (hZP : ∀ p ∈ exchangeZone r e₀ e₁ ξ m, p ∈ P ∨ (p.1.1 : ℝ) = wallX r)
    (hoff₁ : ∀ k, ∀ s ∈ coreDom (n := n₁) (m := m₁) k, core c₁ a₁ k s ∉ P →
      (core c₁ a₁ k s).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      ∃ k', ∃ s' ∈ coreDom (n := n₃) (m := m₃) k', ∀ t, |t| ≤ ρ →
        Sum.elim c₁ a₁ k (s, t) = Sum.elim c₃ a₃ k' (s', t))
    (hoff₃ : ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k, core c₃ a₃ k s ∉ P →
      (core c₃ a₃ k s).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      ∃ k', ∃ s' ∈ coreDom (n := n₁) (m := m₁) k', ∀ t, |t| ≤ ρ →
        Sum.elim c₃ a₃ k (s, t) = Sum.elim c₁ a₁ k' (s', t))
    (hin₁ : ∀ k, ∀ s ∈ coreDom (n := n₁) (m := m₁) k, core c₁ a₁ k s ∈ P →
      ∃ g ∈ 𝓛, ∀ t, |t| ≤ ρ → Sum.elim c₁ a₁ k (s, t) = g t)
    (hin₃ : ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k, core c₃ a₃ k s ∈ P →
      (∃ τ ∈ Icc (-1 : ℝ) 1, core c₃ a₃ k s = stripTurnPt e₀ e₁ ξ m τ) ∨
        ∃ g ∈ 𝓛, g 0 ∉ exchangeZone r e₀ e₁ ξ m ∧
          ∀ t, |t| ≤ ρ → Sum.elim c₃ a₃ k (s, t) = g t)
    (hleg₁ : ∀ g ∈ 𝓛, g 0 ∉ exchangeZone r e₀ e₁ ξ m →
      (g 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      ∃ k, ∃ s ∈ coreDom (n := n₁) (m := m₁) k, ∀ t, |t| ≤ ρ → Sum.elim c₁ a₁ k (s, t) = g t)
    (hleg₃ : ∀ g ∈ 𝓛, g 0 ∉ exchangeZone r e₀ e₁ ξ m →
      (g 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      ∃ k, ∃ s ∈ coreDom (n := n₃) (m := m₃) k, ∀ t, |t| ≤ ρ → Sum.elim c₃ a₃ k (s, t) = g t)
    (hlegZ : ∀ g ∈ 𝓛, g 0 ∈ exchangeZone r e₀ e₁ ξ m →
      g 0 = segPt e₀ (g 0).1.1 ∨ g 0 = segPt e₁ (g 0).1.1)
    (hturn : ∀ τ ∈ Icc (-1 : ℝ) 1, ∃ k, ∃ s ∈ coreDom (n := n₃) (m := m₃) k,
      core c₃ a₃ k s = stripTurnPt e₀ e₁ ξ m τ ∧
      (∀ t, |t| ≤ ρ → (Sum.elim c₃ a₃ k (s, t)).1 = (core c₃ a₃ k s).1) ∧
      0 < deriv (fun t => (Sum.elim c₃ a₃ k (s, t)).2) 0)
    (hwall₃ : ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
      core c₃ a₃ k s ≠ segPt e₀ (wallX r) ∧ core c₃ a₃ k s ≠ segPt e₁ (wallX r)) :
    IsWallExchangePreform r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε ρ := by
  have hρ0 : |(0 : ℝ)| ≤ ρ := by rw [abs_zero]; exact hρ.le
  -- a point of the turn proper lies in the zone
  have hturnZ : ∀ τ ∈ Icc (-1 : ℝ) 1, stripTurnPt e₀ e₁ ξ m τ ∈ exchangeZone r e₀ e₁ ξ m := by
    intro τ hτ
    have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
    have hτ0 : 0 ≤ τ ^ 2 := sq_nonneg τ
    refine ⟨?_, Or.inr (Or.inr ⟨τ, rfl⟩)⟩
    cases r
    · obtain ⟨h1, h2, h3⟩ := hlev
      have hmem : ξ + m * τ ^ 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith, by nlinarith⟩
      have hl : ((stripTurnPt e₀ e₁ ξ m τ).1.1 : ℝ) = ξ + m * τ ^ 2 := by
        simp only [stripTurnPt, segPt, stripPt, projIcc_of_mem zero_le_one hmem]
      change ((stripTurnPt e₀ e₁ ξ m τ).1.1 : ℝ) ≤ ξ + m
      rw [hl]
      nlinarith
    · obtain ⟨h1, h2, h3⟩ := hlev
      have hmem : ξ + m * τ ^ 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith, by nlinarith⟩
      have hl : ((stripTurnPt e₀ e₁ ξ m τ).1.1 : ℝ) = ξ + m * τ ^ 2 := by
        simp only [stripTurnPt, segPt, stripPt, projIcc_of_mem zero_le_one hmem]
      change ξ + m ≤ ((stripTurnPt e₀ e₁ ξ m τ).1.1 : ℝ)
      rw [hl]
      nlinarith
  refine
    { germ₁ := hg₁
      germ₃ := hg₃
      straight := hstr
      lower := hlow
      upper := hup
      height_lt := hht
      positive := hpos
      level := hlev
      pos := hε
      width := hρ
      ends₃ := hends₃
      ends₁ := hends₁
      trans₁ := ?_
      trans₃ := ?_
      core₁ := ?_
      core₃ := ?_
      turnCore := hturn
      ordered := hord
      gap := hgap }
  · intro k s hs hz hbd
    by_cases hP : core c₁ a₁ k s ∈ P
    · obtain ⟨g, hg, heq⟩ := hin₁ k s hs hP
      have h0 : core c₁ a₁ k s = g 0 := by rw [core_eq_elim]; exact heq 0 hρ0
      obtain ⟨k', s', hs', heq'⟩ := hleg₃ g hg (h0 ▸ hz) (h0 ▸ hbd)
      exact ⟨k', s', hs', fun t ht => (heq t ht).trans (heq' t ht).symm⟩
    · exact hoff₁ k s hs hP hbd
  · intro k s hs hz hbd
    by_cases hP : core c₃ a₃ k s ∈ P
    · rcases hin₃ k s hs hP with ⟨τ, hτ, hcore⟩ | ⟨g, hg, -, heq⟩
      · exact absurd (hcore ▸ hturnZ τ hτ) hz
      · have h0 : core c₃ a₃ k s = g 0 := by rw [core_eq_elim]; exact heq 0 hρ0
        obtain ⟨k', s', hs', heq'⟩ := hleg₁ g hg (h0 ▸ hz) (h0 ▸ hbd)
        exact ⟨k', s', hs', fun t ht => (heq t ht).trans (heq' t ht).symm⟩
    · exact hoff₃ k s hs hP hbd
  · intro k s hs hz
    rcases hz.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rcases hZP _ hz with hP | hw
      · obtain ⟨g, hg, heq⟩ := hin₁ k s hs hP
        have h0 : core c₁ a₁ k s = g 0 := by rw [core_eq_elim]; exact heq 0 hρ0
        have := hlegZ g hg (h0 ▸ hz)
        rwa [← h0] at this
      · -- a point of the turn is not on the wall
        exfalso
        obtain ⟨τ, hτ⟩ := h
        have hτ0 : 0 ≤ τ ^ 2 := sq_nonneg τ
        rw [← hτ] at hw
        cases r
        · obtain ⟨h1, h2, h3⟩ := hlev
          have hpos : 0 < ξ + m * τ ^ 2 := by nlinarith
          have hl : (0 : ℝ) < ((stripTurnPt e₀ e₁ ξ m τ).1.1 : ℝ) := by
            simp only [stripTurnPt, segPt, stripPt, coe_projIcc]
            exact lt_max_of_lt_right (lt_min zero_lt_one hpos)
          rw [hw] at hl
          exact lt_irrefl _ hl
        · obtain ⟨h1, h2, h3⟩ := hlev
          have hlt : ξ + m * τ ^ 2 < 1 := by nlinarith
          have hl : ((stripTurnPt e₀ e₁ ξ m τ).1.1 : ℝ) < 1 := by
            simp only [stripTurnPt, segPt, stripPt, coe_projIcc]
            exact max_lt zero_lt_one (lt_of_le_of_lt (min_le_right _ _) hlt)
          rw [hw] at hl
          exact lt_irrefl _ hl
  · intro k s hs hz
    rcases hZP _ hz with hP | hw
    · rcases hin₃ k s hs hP with ⟨τ, -, hcore⟩ | ⟨g, -, hgz, heq⟩
      · exact ⟨τ, hcore.symm⟩
      · have h0 : core c₃ a₃ k s = g 0 := by rw [core_eq_elim]; exact heq 0 hρ0
        exact absurd (h0 ▸ hz) hgz
    · rcases hz.2 with h | h | h
      · rw [hw] at h
        exact absurd h (hwall₃ k s hs).1
      · rw [hw] at h
        exact absurd h (hwall₃ k s hs).2
      · exact h

end Skein.Bigon
