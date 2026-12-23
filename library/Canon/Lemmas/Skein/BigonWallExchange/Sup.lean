/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Agree
import Canon.Lemmas.Skein.BigonWallExchange.Ends
import Canon.Lemmas.Skein.BigonWallExchange.ZoneTurn
import Canon.Lemmas.Skein.BigonWallPicture.Turn
import Canon.Lemmas.Skein.BigonRightEnds
import Canon.Lemmas.Skein.BigonLeftWord

/-!
# The turn and the legs lie in the collar of the second germ of an exchange

For a pair of germs in the normal form of an exchange at a wall of the strip
(`Skein.Bigon.IsWallExchangeForm`) and a small width, the collar of the second germ contains,
near the face of the wall in the box, the turn from the leg over `e₀` to the leg over `e₁` and
the legs over its ends on the wall.

Between its feet the turn is made of cores of the second germ.  Beyond the feet it runs on the
legs over `e₀` and `e₁`, and these, like the legs over the ends of the second germ on the wall,
are legs over ends of the first germ, which is straight near the walls: they lie in its collar,
and off the zone of the picture the two collars have the same framed points.

## Main results

* `Skein.Bigon.IsWallExchangeForm.exists_mem_germFraming_of_mem_turn`: the points of the turn
  near the face of the wall are points of the collar of the second germ.
* `Skein.Bigon.IsWallExchangeForm.exists_mem_germFraming_of_wallEnd`: so are the points of the
  legs over the ends of the second germ on the wall.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {r : Bool} {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {e₀ e₁ : ℝ × ℝ} {ξ m ε : ℝ}

/-- A point of the leg over an end of the first germ on the wall of the picture, at a level near
the face of the wall and off the zone of the picture, is a point of the collar of the second
germ: it is a point of the collar of the first germ, which is straight near the walls, and off
the zone the two collars have the same framed points. -/
private theorem IsWallExchangeForm.exists_mem_germFraming_of_legPt
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) (hδ' : δ ≤ 1 / 8) (hδ'' : 4 * δ / 3 ≤ |wallX r - (ξ + m)|)
    {j₁ : Fin m₁} {b₁ : Bool} (hb₁ : ((a₁ j₁ (Skein.endParam b₁, 0)).1.1 : ℝ) = wallX r)
    {z : ℝ} (hz : z ∈ legLevels r)
    (hzone : legPt (endPt a₁ (j₁, b₁)) z ∉ exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3)) :
    ∃ ν, (legPt (endPt a₁ (j₁, b₁)) z, ν) ∈
      germFraming (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃ j)) := by
  have hq : ∃ q ∈ germFraming (fun i => collarClosed 1 (c₁ i))
      (fun j => collarArc δ 1 (a₁ j)), q.1 = legPt (endPt a₁ (j₁, b₁)) z := by
    cases r
    · exact (germFraming_collar_below h.germ₁ h.straight hδ hδ').2 (j₁, b₁)
        (mem_leftEnds.2 hb₁) z hz
    · exact (germFraming_collar_above h.germ₁ h.straight hδ hδ').2 (j₁, b₁)
        (mem_rightEnds.2 hb₁) z hz
  obtain ⟨q, hq, hq1⟩ := hq
  refine ⟨q.2, ?_⟩
  rw [← hq1]
  exact (h.germFraming_collar_iff hδ hδε hδ' hδ'' q (hq1 ▸ hzone)).1 hq

/-- **Near the face of the wall of the picture the points of the turn are points of the collar
of the second germ.**  Between its feet the turn is made of cores of the second germ; beyond
them it runs on the legs over `e₀` and `e₁`, off the zone of the picture. -/
theorem IsWallExchangeForm.exists_mem_germFraming_of_mem_turn
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) (hδ' : δ ≤ 1 / 8) (hδ'' : 4 * δ / 3 ≤ |wallX r - (ξ + m)|)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ turn e₀ e₁ ((ξ + 1) / 3) (m / 3)) (hz : p.2.2 ∈ legLevels r) :
    ∃ ν, (p, ν) ∈
      germFraming (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃ j)) := by
  obtain ⟨τ, rfl⟩ := hp
  by_cases hτ : τ ∈ Icc (-1 : ℝ) 1
  · exact h.exists_mem_germFraming_turnPt hδ hδε hδ' hτ
  · -- beyond the feet the point is on the leg over `e₀` or over `e₁`
    have hcase : (turnPt e₀ e₁ ((ξ + 1) / 3) (m / 3) τ =
          legPt e₀ ((ξ + 1) / 3 + m / 3 * τ ^ 2) ∧ τ < -1) ∨
        (turnPt e₀ e₁ ((ξ + 1) / 3) (m / 3) τ =
          legPt e₁ ((ξ + 1) / 3 + m / 3 * τ ^ 2) ∧ 1 < τ) := by
      rcases lt_or_ge τ (-1) with h1 | h1
      · exact Or.inl ⟨turnPt_of_le_neg_one _ _ _ _ h1.le, h1⟩
      · have h2 : 1 < τ := by
          by_contra h2
          exact hτ ⟨h1, not_lt.1 h2⟩
        exact Or.inr ⟨turnPt_of_one_le _ _ _ _ h2.le, h2⟩
    have hτ2 : 1 < τ ^ 2 := by
      rcases hcase with ⟨-, h1⟩ | ⟨-, h1⟩ <;> nlinarith
    -- which is the leg over an end of the first germ on the wall
    have hend : ∃ (j₁ : Fin m₁) (b₁ : Bool),
        ((a₁ j₁ (Skein.endParam b₁, 0)).1.1 : ℝ) = wallX r ∧
          turnPt e₀ e₁ ((ξ + 1) / 3) (m / 3) τ =
            legPt (endPt a₁ (j₁, b₁)) ((ξ + 1) / 3 + m / 3 * τ ^ 2) := by
      rcases hcase with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact ⟨jl, el, h.endPt_lower.1, by rw [h.endPt_lower.2]; exact h1⟩
      · exact ⟨ju, eu, h.endPt_upper.1, by rw [h.endPt_upper.2]; exact h1⟩
    obtain ⟨j₁, b₁, hb₁, hpt⟩ := hend
    -- off the zone of the picture, by the level
    have hzone : turnPt e₀ e₁ ((ξ + 1) / 3) (m / 3) τ ∉
        exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3) := by
      rintro ⟨hlev, -⟩
      have hl := h.level
      rw [turnPt_height] at hlev
      cases r
      · simp only [cond_false] at hlev hl
        nlinarith [hl.1]
      · simp only [cond_true] at hlev hl
        nlinarith [hl.1]
    rw [hpt] at hzone ⊢
    exact h.exists_mem_germFraming_of_legPt hδ hδε hδ' hδ'' hb₁ hz hzone

/-- **Near the face of the wall of the picture the points of the legs over the ends of the
second germ on the wall are points of its collar.**  Such an end is an end of the first germ,
and its leg does not meet the zone of the picture. -/
theorem IsWallExchangeForm.exists_mem_germFraming_of_wallEnd
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) (hδ' : δ ≤ 1 / 8) (hδ'' : 4 * δ / 3 ≤ |wallX r - (ξ + m)|)
    {j : Fin m₃} {b : Bool} (hb : ((a₃ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r) {z : ℝ}
    (hz : z ∈ legLevels r) :
    ∃ ν, (legPt (endPt a₃ (j, b)) z, ν) ∈
      germFraming (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃ j)) := by
  obtain ⟨j₁, b₁, hb₁, he⟩ := (h.exists_wallEnd_iff (endPt a₃ (j, b))).2
    (Or.inr (Or.inr ⟨j, b, hb, rfl⟩))
  have hzone : legPt (endPt a₃ (j, b)) z ∉ exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3) := by
    rintro ⟨-, hl | ht⟩
    · exact (h.legPt_notMem_exchangeBoxZone hb ((ξ + 1) / 3) (m / 3) z).1 hl
    · exact (h.legPt_notMem_exchangeBoxZone hb ((ξ + 1) / 3) (m / 3) z).2 ht
  rw [he] at hzone ⊢
  exact h.exists_mem_germFraming_of_legPt hδ hδε hδ' hδ'' hb₁ hz hzone

end Skein.Bigon
