/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.ParamExists
import Canon.Lemmas.Skein.BigonWallExchange.FormExists
import Canon.Lemmas.Skein.BigonWallExchange.Picture
import Canon.Lemmas.Skein.BigonRules.Value

/-!
# The normal form of an exchange of states of the strip, in the box

The members `T₁`, `T₂`, `T₃` of an exchange of states of the thickened strip
(`Skein.StatedTangle.IsStateExchange`) have values of a bracket which are read from framed
tangles of the unit box of a very special kind.  At the right wall: the tangle of `T₁` and
`T₂` is, above a level, legs in order, and the tangle of `T₃` is the same legs without the two
of the exchange, and a cap between the lower parts of these two.  At the left wall: the same
below a level, with a cup between the upper parts of the two legs.

The proof has three layers.  The members of the exchange are the stated tangles of an exchange
parametrisation (`Skein.Bigon.exists_isExchangeParam_of_isStateExchange`); an exchange
parametrisation gives a pair of germs in the normal form of an exchange, with the values
transported (`Skein.Bigon.IsExchangeParam.exists_wallExchangeForm`); and the box models of the
collars of such a pair are legs, resp. legs and a turn
(`Skein.Bigon.IsWallExchangeForm.exists_pictureAbove`, `.exists_pictureBelow`).  This file
assembles them.

## Main statements

* `Skein.Bigon.IsBracket.exists_wallExchangeForm`: the values of a bracket on the members of an
  exchange are values of a pair of germs in the normal form of an exchange at a wall.
* `Skein.Bigon.IsBracket.exists_wallPicture_of_isStateExchange`: the normal form of an exchange
  in the box.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {R : Type*} [CommRing R] {w : Rˣ}
  {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}

/-- **The members of an exchange of states in normal form, as germs.**  The members of an
exchange of states have values of a bracket which are the values of a pair of germs in the
normal form of an exchange at a wall; `T₁`, `T₂` have the first germ, with the two states of
the picture exchanged, and `T₃` the second.  The lists `E₀`, `E₁` are the ends of the third
germ on the wall, below and above the picture; with the two ends of the picture between them
the points are in order (at the left wall: after the exchange of the second coordinates of the
two). -/
theorem IsBracket.exists_wallExchangeForm (h : IsBracket w false kb) {μ ν : ℤˣ}
    {T₁ T₂ T₃ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : StatedTangle.IsStateExchange orientation μ ν T₁ T₂ T₃) :
    ∃ (r : Bool) (n₁ m₁ n₃ m₃ : ℕ) (c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (ju jl : Fin m₁) (eu el : Bool)
      (e₀ e₁ : ℝ × ℝ) (ξ m ε : ℝ) (E₀ E₁ : List (ℝ × ℝ)) (u p q : List ℤˣ),
      IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε ∧
      E₀.length = p.length ∧ E₁.length = q.length ∧
      (∀ e : ℝ × ℝ, e ∈ E₀ ++ E₁ ↔ ∃ (j : Fin m₃) (b : Bool),
        ((a₃ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r ∧
          e = ((a₃ j (Skein.endParam b, 0)).1.2, (a₃ j (Skein.endParam b, 0)).2)) ∧
      cond r (IsOrdered (E₀ ++ e₀ :: e₁ :: E₁))
        (IsOrdered (E₀ ++ (e₁.1, e₀.2) :: (e₀.1, e₁.2) :: E₁) ∧ e₁.1 < e₀.1) ∧
      cond r
        (IsGermValue w false c₁ a₁ u (p ++ ν :: μ :: q) (kb T₁) ∧
          IsGermValue w false c₁ a₁ u (p ++ μ :: ν :: q) (kb T₂) ∧
          IsGermValue w false c₃ a₃ u (p ++ q) (kb T₃))
        (IsGermValue w false c₁ a₁ (p ++ ν :: μ :: q) u (kb T₁) ∧
          IsGermValue w false c₁ a₁ (p ++ μ :: ν :: q) u (kb T₂) ∧
          IsGermValue w false c₃ a₃ (p ++ q) u (kb T₃)) := by
  obtain ⟨r, ψ, f, g, n₁, m₁, n₃, m₃, c₁, a₁, c₃, a₃, ju, jl, eu, el, μu, μl, k₃, s₀, v, hx,
    σ₁, σ₂, σ₃, u, p, q, E₀, E₁, hi₁, hi₂, hi₃, hE₀, hE₁, hw⟩ :=
    exists_isExchangeParam_of_isStateExchange hT
  obtain ⟨C₁, A₁, C₃, A₃, e₀, e₁, ξ, m, ε, hF, hv₁, hv₃, hends, he₀, he₁⟩ :=
    hx.exists_wallExchangeForm w
  -- the values of the bracket are values of the clamped germs of the parametrisations
  have h1 := hv₁ _ _ _ (h.isGermValue_ofParam hx.strand.param σ₁)
  have h2 := hv₁ _ _ _ (h.isGermValue_ofParam hx.strand.param σ₂)
  have h3 := hv₃ _ _ _ (h.isGermValue_ofParam hx.param₃ σ₃)
  rw [← h.1 _ _ hi₁] at h1
  rw [← h.1 _ _ hi₂] at h2
  rw [← h.1 _ _ hi₃] at h3
  refine ⟨r, n₁, m₁, n₃, m₃, C₁, A₁, C₃, A₃, ju, jl, eu, el, e₀, e₁, ξ, m, ε, E₀, E₁, u, p, q,
    hF, hE₀, hE₁, ?_⟩
  subst he₀ he₁
  cases r
  · -- the left wall
    obtain ⟨hr₁, hr₂, hr₃, hl₁, hl₂, hl₃, hE, hord, hlt⟩ := hw
    rw [hl₁, hr₁] at h1
    rw [hl₂, hr₂] at h2
    rw [hl₃, hr₃] at h3
    refine ⟨fun e => ?_, ⟨hord, hlt⟩, h1, h2, h3⟩
    rw [← hE, List.mem_map]
    constructor
    · rintro ⟨⟨j, b⟩, hjb, rfl⟩
      exact ⟨j, b, by rw [hends]; exact mem_leftEnds.1 hjb, by rw [hends]; rfl⟩
    · rintro ⟨j, b, hjb, rfl⟩
      rw [hends] at hjb ⊢
      exact ⟨(j, b), mem_leftEnds.2 hjb, rfl⟩
  · -- the right wall
    obtain ⟨hl₁, hl₂, hl₃, hr₁, hr₂, hr₃, hE, hord⟩ := hw
    rw [hl₁, hr₁] at h1
    rw [hl₂, hr₂] at h2
    rw [hl₃, hr₃] at h3
    refine ⟨fun e => ?_, hord, h1, h2, h3⟩
    rw [← hE, List.mem_map]
    constructor
    · rintro ⟨⟨j, b⟩, hjb, rfl⟩
      exact ⟨j, b, by rw [hends]; exact mem_rightEnds.1 hjb, by rw [hends]; rfl⟩
    · rintro ⟨j, b, hjb, rfl⟩
      rw [hends] at hjb ⊢
      exact ⟨(j, b), mem_rightEnds.2 hjb, rfl⟩

/-- **The normal form of an exchange of states, in the box.**  The members of an exchange of
states have values of a bracket which are the values of framed tangles of the unit box of the
following kind.  At the right wall: `B`, for `T₁` and `T₂`, is legs in order above a level `ζ`,
and `B'`, for `T₃`, is the legs without the two of the exchange and a cap between the lower
parts of these two.  At the left wall: below a level `ζ`, `B` is legs of which the two of the
exchange cross once, and `B'` is the other legs and a cup between the upper parts of these
two. -/
theorem IsBracket.exists_wallPicture_of_isStateExchange (h : IsBracket w false kb)
    {μ ν : ℤˣ} {T₁ T₂ T₃ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : StatedTangle.IsStateExchange orientation μ ν T₁ T₂ T₃) :
    (∃ (s p q : List ℤˣ) (n m n' m' : ℕ) (B : FramedTangleB n m) (B' : FramedTangleB n' m')
      (E₀ E₁ : List (ℝ × ℝ)) (e₀ e₁ : ℝ × ℝ) (ζ z₀ d : ℝ),
      kb T₁ = boxValue w false B s (p ++ ν :: μ :: q) ∧
      kb T₂ = boxValue w false B s (p ++ μ :: ν :: q) ∧ kb T₃ = boxValue w false B' s (p ++ q) ∧
      E₀.length = p.length ∧ E₁.length = q.length ∧ IsOrdered (E₀ ++ e₀ :: e₁ :: E₁) ∧
      1 / 9 ≤ ζ ∧ d < 0 ∧ ζ < z₀ + d ∧ z₀ ≤ 8 / 9 ∧
      IsPictureAbove ζ (legs (E₀ ++ e₀ :: e₁ :: E₁)) B ∧
      IsPictureAbove ζ (legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ d) B' ∧
      EqOff B B' {x | z₀ + d ≤ x.2.2 ∧ (x ∈ legs [e₀, e₁] ∨ x ∈ turn e₀ e₁ z₀ d)}) ∨
    ∃ (t p q : List ℤˣ) (n m n' m' : ℕ) (B : FramedTangleB n m) (B' : FramedTangleB n' m')
      (E₀ E₁ : List (ℝ × ℝ)) (e₀ e₁ : ℝ × ℝ) (ζ z₀ d : ℝ),
      kb T₁ = boxValue w false B (p ++ ν :: μ :: q) t ∧
      kb T₂ = boxValue w false B (p ++ μ :: ν :: q) t ∧ kb T₃ = boxValue w false B' (p ++ q) t ∧
      E₀.length = p.length ∧ E₁.length = q.length ∧
      IsOrdered (E₀ ++ (e₁.1, e₀.2) :: (e₀.1, e₁.2) :: E₁) ∧ e₁.1 < e₀.1 ∧
      ζ ≤ 8 / 9 ∧ 0 < d ∧ z₀ + d < ζ ∧ 1 / 9 ≤ z₀ ∧
      IsPictureBelow ζ (legs (E₀ ++ e₀ :: e₁ :: E₁)) B ∧
      IsPictureBelow ζ (legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ d) B' ∧
      EqOff B B' {x | x.2.2 ≤ z₀ + d ∧ (x ∈ legs [e₀, e₁] ∨ x ∈ turn e₀ e₁ z₀ d)} := by
  obtain ⟨r, n₁, m₁, n₃, m₃, c₁, a₁, c₃, a₃, ju, jl, eu, el, e₀, e₁, ξ, m, ε, E₀, E₁, u, p, q,
    hF, hE₀, hE₁, hmem, hord, hval⟩ := h.exists_wallExchangeForm hT
  have hlegs : legs (E₀ ++ e₀ :: e₁ :: E₁) = legs (e₀ :: e₁ :: (E₀ ++ E₁)) := by
    rw [show e₀ :: e₁ :: E₁ = [e₀, e₁] ++ E₁ from rfl,
      show e₀ :: e₁ :: (E₀ ++ E₁) = [e₀, e₁] ++ (E₀ ++ E₁) from rfl, legs_append E₀,
      legs_append [e₀, e₁] E₁, legs_append [e₀, e₁] (E₀ ++ E₁), legs_append E₀ E₁,
      union_left_comm]
  cases r
  · -- the left wall: the picture below the level `7/18`
    obtain ⟨δ, B, B', hw₁, hw₃, hB, hB', hP, hP', heq⟩ := hF.exists_pictureBelow hmem
    obtain ⟨hm, hξm, hξ⟩ := hF.level
    obtain ⟨hv₁, hv₂, hv₃⟩ := hval
    exact Or.inr ⟨u, p, q, m₁, n₁, m₃, n₃, B, B', E₀, E₁, e₀, e₁, 7 / 18, (ξ + 1) / 3, m / 3,
      hv₁.eq_boxValue hF.germ₁ hw₁ hB, hv₂.eq_boxValue hF.germ₁ hw₁ hB,
      hv₃.eq_boxValue hF.germ₃ hw₃ hB', hE₀, hE₁, hord.1, hord.2, by norm_num, by linarith,
      by linarith, by linarith, hlegs ▸ hP, hP', heq⟩
  · -- the right wall: the picture above the level `11/18`
    obtain ⟨δ, B, B', hw₁, hw₃, hB, hB', hP, hP', heq⟩ := hF.exists_pictureAbove hmem
    obtain ⟨hm, hξm, hξ⟩ := hF.level
    obtain ⟨hv₁, hv₂, hv₃⟩ := hval
    exact Or.inl ⟨u, p, q, m₁, n₁, m₃, n₃, B, B', E₀, E₁, e₀, e₁, 11 / 18, (ξ + 1) / 3, m / 3,
      hv₁.eq_boxValue hF.germ₁ hw₁ hB, hv₂.eq_boxValue hF.germ₁ hw₁ hB,
      hv₃.eq_boxValue hF.germ₃ hw₃ hB', hE₀, hE₁, hord, by norm_num, by linarith,
      by linarith, by linarith, hlegs ▸ hP, hP', heq⟩

end Skein.Bigon
