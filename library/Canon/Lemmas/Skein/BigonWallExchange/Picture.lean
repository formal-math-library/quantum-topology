/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Agree
import Canon.Lemmas.Skein.BigonWallExchange.Ends
import Canon.Lemmas.Skein.BigonWallExchange.Sub
import Canon.Lemmas.Skein.BigonWallExchange.Sup
import Canon.Lemmas.Skein.BigonWallArc.Legs
import Canon.Lemmas.Skein.BigonGermValue
import Canon.Lemmas.Skein.BigonPictureColumn
import Canon.Lemmas.Skein.BigonRightEnds
import Canon.Lemmas.Skein.BigonLeftWord

/-!
# The pictures in the box of an exchange of states in normal form

A pair of germs of tangles of the thickened strip in the normal form of an exchange at a wall
(`Skein.Bigon.IsWallExchangeForm`) has collars of one small width whose box models are, near
the face of the box of this wall, legs: the first is the legs over the ends of the first germ on
the wall, and the second is the legs over the ends of the second germ and a turn between the
two legs of the picture, a cap at the top of the box for the right wall and a cup at the bottom
for the left wall.  Off the two legs and the turn, beyond the feet of the turn, the two box
models are the same framed set.

## Main results

* `Skein.Bigon.IsWallExchangeForm.exists_width`: the widths of the collars.
* `Skein.Bigon.IsWallExchangeForm.exists_pictureAbove`: the pictures at the right wall.
* `Skein.Bigon.IsWallExchangeForm.exists_pictureBelow`: the pictures at the left wall.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {r : Bool} {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {e₀ e₁ : ℝ × ℝ} {ξ m ε : ℝ}

/-- The widths of the collars of the picture of an exchange: positive, at most `ε` and `1/8`,
and small against the distance from the feet of the turn to the wall. -/
theorem IsWallExchangeForm.exists_width
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 / 8 ∧ 4 * δ / 3 ≤ |wallX r - (ξ + m)| ∧
      IsCollarWidth c₁ a₁ δ ∧ IsCollarWidth c₃ a₃ δ := by
  obtain ⟨δ₁, hδ₁⟩ := exists_isCollarWidth h.germ₁
  obtain ⟨δ₃, hδ₃⟩ := exists_isCollarWidth h.germ₃
  have hgap : 0 < |wallX r - (ξ + m)| := by
    rw [abs_pos]
    have hl := h.level
    cases r
    · simp only [cond_false] at hl
      simp only [wallX, cond_false]
      linarith [hl.1, hl.2.2]
    · simp only [cond_true] at hl
      simp only [wallX, cond_true]
      linarith [hl.1, hl.2.2]
  have hpos : 0 < min (min δ₁ δ₃) (min (min ε (1 / 8)) (3 * |wallX r - (ξ + m)| / 4)) :=
    lt_min (lt_min hδ₁.1 hδ₃.1) (lt_min (lt_min h.pos (by norm_num)) (by positivity))
  refine ⟨_, hpos, ?_, ?_, ?_, hδ₁.mono hpos ((min_le_left _ _).trans (min_le_left _ _)),
    hδ₃.mono hpos ((min_le_left _ _).trans (min_le_right _ _))⟩
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  · have := (min_le_right (min δ₁ δ₃) (min (min ε (1 / 8)) (3 * |wallX r - (ξ + m)| / 4))).trans
      (min_le_right _ _)
    linarith

/-- **The picture of an exchange at the right wall.**  For a pair of germs in the normal form
of an exchange at the right wall, the collars of one small width have box models `B`, `B'`
which are, above the level `11/18`, the legs over the right ends of the first germ, resp. the
legs over the right ends of the second germ and the cap between the lower parts of the legs over
`e₀`, `e₁`; off these two legs and the cap, above the feet of the cap, the two are the same
framed set. -/
theorem IsWallExchangeForm.exists_pictureAbove
    (h : IsWallExchangeForm true c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {E : List (ℝ × ℝ)}
    (hE : ∀ e : ℝ × ℝ, e ∈ E ↔ ∃ (j : Fin m₃) (b : Bool),
      ((a₃ j (Skein.endParam b, 0)).1.1 : ℝ) = 1 ∧
        e = ((a₃ j (Skein.endParam b, 0)).1.2, (a₃ j (Skein.endParam b, 0)).2)) :
    ∃ (δ : ℝ) (B : FramedTangleB m₁ n₁) (B' : FramedTangleB m₃ n₃),
      IsCollarWidth c₁ a₁ δ ∧ IsCollarWidth c₃ a₃ δ ∧
      IsBoxModel (fun i => collarClosed 1 (c₁ i)) (fun j => collarArc δ 1 (a₁ j)) B ∧
      IsBoxModel (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃ j)) B' ∧
      IsPictureAbove (11 / 18) (legs (e₀ :: e₁ :: E)) B ∧
      IsPictureAbove (11 / 18) (legs E ∪ turn e₀ e₁ ((ξ + 1) / 3) (m / 3)) B' ∧
      EqOff B B' {x | (ξ + 1) / 3 + m / 3 ≤ x.2.2 ∧
        (x ∈ legs [e₀, e₁] ∨ x ∈ turn e₀ e₁ ((ξ + 1) / 3) (m / 3))} := by
  obtain ⟨δ, hδ, hδε, hδ8, hδz, hw₁, hw₃⟩ := h.exists_width
  obtain ⟨B, hB⟩ := hw₁.exists_isBoxModel h.germ₁
  obtain ⟨B', hB'⟩ := hw₃.exists_isBoxModel h.germ₃
  obtain ⟨hla, hlb⟩ := germFraming_collar_above h.germ₁ h.straight hδ hδ8
  have hfr := hB.framing_eq
  have hfr' := hB'.framing_eq
  -- the points of the wall of the right ends of the first germ
  have hends : ∀ e : ℝ × ℝ, (∃ x ∈ rightEnds a₁, e = endPt a₁ x) ↔ e ∈ e₀ :: e₁ :: E := by
    intro e
    rw [List.mem_cons, List.mem_cons, hE e]
    refine Iff.trans ?_ (h.exists_wallEnd_iff e)
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, x.2, mem_rightEnds.1 hx, rfl⟩
    · rintro ⟨j, b, hb, rfl⟩
      exact ⟨(j, b), mem_rightEnds.2 hb, rfl⟩
  refine ⟨δ, B, B', hw₁, hw₃, hB, hB', ⟨hB.1, hB.2.1, fun p hp hp1 => ?_, fun x hx hxz => ?_⟩,
    ⟨hB'.1, hB'.2.1, fun p hp hp1 => ?_, fun x hx hxz => ?_⟩,
    hB.1.trans hB'.1.symm, hB.2.1.trans hB'.2.1.symm, fun x hx => ?_⟩
  · rw [B.mem_carrier_iff_exists_mem_framing, hfr]
    constructor
    · rintro ⟨ν, hq⟩
      obtain ⟨⟨x, hx, hpx⟩, -⟩ := hla (p, ν) hq hp
      exact ⟨endPt a₁ x, (hends _).1 ⟨x, hx, rfl⟩, hpx⟩
    · rintro ⟨e, he, hpe⟩
      obtain ⟨x, hx, rfl⟩ := (hends e).2 he
      obtain ⟨q, hq, hq1⟩ := hlb x hx p.2.2 ⟨hp, hp1⟩
      refine ⟨q.2, ?_⟩
      rw [hpe, ← hq1]
      exact hq
  · rw [hfr] at hx
    exact (hla x hx hxz).2
  · rw [B'.mem_carrier_iff_exists_mem_framing, hfr']
    constructor
    · rintro ⟨ν, hq⟩
      rcases (h.mem_turn_or_leg_of_mem_germFraming hδ hδε hδ8 hδz hq hp).1 with
        ht | ⟨j, b, hb, hpb⟩
      · exact Or.inr ht
      · exact Or.inl ⟨_, (hE _).2 ⟨j, b, hb, rfl⟩, hpb⟩
    · rintro (⟨e, he, hpe⟩ | ht)
      · obtain ⟨j, b, hb, rfl⟩ := (hE e).1 he
        obtain ⟨ν, hν⟩ := h.exists_mem_germFraming_of_wallEnd hδ hδε hδ8 hδz (j := j) (b := b)
          hb (z := p.2.2) ⟨hp, hp1⟩
        refine ⟨ν, ?_⟩
        rw [hpe]
        exact hν
      · exact h.exists_mem_germFraming_of_mem_turn hδ hδε hδ8 hδz ht ⟨hp, hp1⟩
  · rw [hfr'] at hx
    exact (h.mem_turn_or_leg_of_mem_germFraming hδ hδε hδ8 hδz hx hxz).2
  · rw [hfr, hfr']
    exact h.germFraming_collar_iff hδ hδε hδ8 hδz x hx

/-- **The picture of an exchange at the left wall.**  For a pair of germs in the normal form
of an exchange at the left wall, the collars of one small width have box models `B`, `B'` which
are, below the level `7/18`, the legs over the left ends of the first germ, resp. the legs over
the left ends of the second germ and the cup between the upper parts of the legs over `e₀`,
`e₁`; off these two legs and the cup, below the feet of the cup, the two are the same framed
set. -/
theorem IsWallExchangeForm.exists_pictureBelow
    (h : IsWallExchangeForm false c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {E : List (ℝ × ℝ)}
    (hE : ∀ e : ℝ × ℝ, e ∈ E ↔ ∃ (j : Fin m₃) (b : Bool),
      ((a₃ j (Skein.endParam b, 0)).1.1 : ℝ) = 0 ∧
        e = ((a₃ j (Skein.endParam b, 0)).1.2, (a₃ j (Skein.endParam b, 0)).2)) :
    ∃ (δ : ℝ) (B : FramedTangleB m₁ n₁) (B' : FramedTangleB m₃ n₃),
      IsCollarWidth c₁ a₁ δ ∧ IsCollarWidth c₃ a₃ δ ∧
      IsBoxModel (fun i => collarClosed 1 (c₁ i)) (fun j => collarArc δ 1 (a₁ j)) B ∧
      IsBoxModel (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃ j)) B' ∧
      IsPictureBelow (7 / 18) (legs (e₀ :: e₁ :: E)) B ∧
      IsPictureBelow (7 / 18) (legs E ∪ turn e₀ e₁ ((ξ + 1) / 3) (m / 3)) B' ∧
      EqOff B B' {x | x.2.2 ≤ (ξ + 1) / 3 + m / 3 ∧
        (x ∈ legs [e₀, e₁] ∨ x ∈ turn e₀ e₁ ((ξ + 1) / 3) (m / 3))} := by
  obtain ⟨δ, hδ, hδε, hδ8, hδz, hw₁, hw₃⟩ := h.exists_width
  obtain ⟨B, hB⟩ := hw₁.exists_isBoxModel h.germ₁
  obtain ⟨B', hB'⟩ := hw₃.exists_isBoxModel h.germ₃
  obtain ⟨hla, hlb⟩ := germFraming_collar_below h.germ₁ h.straight hδ hδ8
  have hfr := hB.framing_eq
  have hfr' := hB'.framing_eq
  -- the points of the wall of the left ends of the first germ
  have hends : ∀ e : ℝ × ℝ, (∃ x ∈ leftEnds a₁, e = endPt a₁ x) ↔ e ∈ e₀ :: e₁ :: E := by
    intro e
    rw [List.mem_cons, List.mem_cons, hE e]
    refine Iff.trans ?_ (h.exists_wallEnd_iff e)
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, x.2, mem_leftEnds.1 hx, rfl⟩
    · rintro ⟨j, b, hb, rfl⟩
      exact ⟨(j, b), mem_leftEnds.2 hb, rfl⟩
  refine ⟨δ, B, B', hw₁, hw₃, hB, hB', ⟨hB.1, hB.2.1, fun p hp hp1 => ?_, fun x hx hxz => ?_⟩,
    ⟨hB'.1, hB'.2.1, fun p hp hp1 => ?_, fun x hx hxz => ?_⟩,
    hB.1.trans hB'.1.symm, hB.2.1.trans hB'.2.1.symm, fun x hx => ?_⟩
  · rw [B.mem_carrier_iff_exists_mem_framing, hfr]
    constructor
    · rintro ⟨ν, hq⟩
      obtain ⟨⟨x, hx, hpx⟩, -⟩ := hla (p, ν) hq hp1
      exact ⟨endPt a₁ x, (hends _).1 ⟨x, hx, rfl⟩, hpx⟩
    · rintro ⟨e, he, hpe⟩
      obtain ⟨x, hx, rfl⟩ := (hends e).2 he
      obtain ⟨q, hq, hq1⟩ := hlb x hx p.2.2 ⟨hp, hp1⟩
      refine ⟨q.2, ?_⟩
      rw [hpe, ← hq1]
      exact hq
  · rw [hfr] at hx
    exact (hla x hx hxz).2
  · rw [B'.mem_carrier_iff_exists_mem_framing, hfr']
    constructor
    · rintro ⟨ν, hq⟩
      rcases (h.mem_turn_or_leg_of_mem_germFraming hδ hδε hδ8 hδz hq hp1).1 with
        ht | ⟨j, b, hb, hpb⟩
      · exact Or.inr ht
      · exact Or.inl ⟨_, (hE _).2 ⟨j, b, hb, rfl⟩, hpb⟩
    · rintro (⟨e, he, hpe⟩ | ht)
      · obtain ⟨j, b, hb, rfl⟩ := (hE e).1 he
        obtain ⟨ν, hν⟩ := h.exists_mem_germFraming_of_wallEnd hδ hδε hδ8 hδz (j := j) (b := b)
          hb (z := p.2.2) ⟨hp, hp1⟩
        refine ⟨ν, ?_⟩
        rw [hpe]
        exact hν
      · exact h.exists_mem_germFraming_of_mem_turn hδ hδε hδ8 hδz ht ⟨hp, hp1⟩
  · rw [hfr'] at hx
    exact (h.mem_turn_or_leg_of_mem_germFraming hδ hδε hδ8 hδz hx hxz).2
  · rw [hfr, hfr']
    exact h.germFraming_collar_iff hδ hδε hδ8 hδz x hx

end Skein.Bigon
