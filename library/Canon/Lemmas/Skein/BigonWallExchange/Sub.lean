/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Agree
import Canon.Lemmas.Skein.BigonWallExchange.ZoneTurn
import Canon.Lemmas.Skein.BigonWallPicture.Turn

/-!
# The collar of the second germ of an exchange in normal form lies on the turn and the legs

For a pair of germs in the normal form of an exchange at a wall of the strip
(`Skein.Bigon.IsWallExchangeForm`), the collar of a small width of the second germ is read in
the unit box near the face of the wall of the exchange: every framed point there is a point of
the turn between the legs over `e₀` and `e₁`, or a point of the leg over an end of the second
germ on the wall, and its vector points towards the viewer.

In the zone of the picture of the box the collar of the second germ is the turn
(`Skein.Bigon.IsWallExchangeForm.mem_turn_of_mem_exchangeBoxZone`).  Off the zone the two
collars have the same framed points, and those of the first germ, which is straight near the
walls, lie on the legs over its ends on the wall; these ends are the two ends of the picture
and the ends of the second germ, and the legs over `e₀` and `e₁` beyond the feet of the turn
are part of the turn.

## Main statement

* `Skein.Bigon.IsWallExchangeForm.mem_turn_or_leg_of_mem_germFraming`: near the face of the wall
  a framed point of the collar of the second germ lies on the turn or on a leg over one of its
  ends on the wall, with its vector towards the viewer.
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

/-- A point of the leg over `e₀` or over `e₁` at a level beyond the feet of a turn from `e₀` to
`e₁` is a point of the turn. -/
private theorem legPt_mem_turn {e₀ e₁ : ℝ × ℝ} {z₀ d z : ℝ} (hd : d ≠ 0)
    (h : 1 ≤ (z - z₀) / d) :
    legPt e₀ z ∈ turn e₀ e₁ z₀ d ∧ legPt e₁ z ∈ turn e₀ e₁ z₀ d := by
  have hsq : Real.sqrt ((z - z₀) / d) ^ 2 = (z - z₀) / d := Real.sq_sqrt (by linarith)
  have h1 : 1 ≤ Real.sqrt ((z - z₀) / d) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h
  have hz : z₀ + d * ((z - z₀) / d) = z := by
    field_simp
    ring
  constructor
  · refine ⟨-Real.sqrt ((z - z₀) / d), ?_⟩
    rw [turnPt_of_le_neg_one _ _ _ _ (by linarith), neg_sq, hsq, hz]
  · refine ⟨Real.sqrt ((z - z₀) / d), ?_⟩
    rw [turnPt_of_one_le _ _ _ _ h1, hsq, hz]

/-- A point of the leg over `e₀` or over `e₁` which is not in the zone of the box is a point of
the turn. -/
private theorem legPt_mem_turn_of_notMem {r : Bool} {e₀ e₁ e : ℝ × ℝ} {z₀ d z : ℝ}
    (hd : cond r (d < 0) (0 < d)) (he : e = e₀ ∨ e = e₁)
    (hz : legPt e z ∉ exchangeBoxZone r e₀ e₁ z₀ d) : legPt e z ∈ turn e₀ e₁ z₀ d := by
  have hlegs : legPt e z ∈ legs [e₀, e₁] := by
    refine legPt_mem_legs ?_ z
    rcases he with rfl | rfl <;> simp
  have hlev : ¬ cond r (z₀ + d ≤ z) (z ≤ z₀ + d) := fun hc =>
    hz ⟨by rwa [legPt_snd_snd], Or.inl hlegs⟩
  have key : d ≠ 0 ∧ 1 ≤ (z - z₀) / d := by
    cases r
    · simp only [cond_false, not_le] at hlev hd
      exact ⟨hd.ne', (one_le_div hd).2 (by linarith)⟩
    · simp only [cond_true, not_le] at hlev hd
      exact ⟨hd.ne, (one_le_div_of_neg hd).2 (by linarith)⟩
  rcases he with rfl | rfl
  · exact (legPt_mem_turn key.1 key.2).1
  · exact (legPt_mem_turn key.1 key.2).2

/-- Near the face of a wall, a framed point of the collar of a germ which is straight near the
walls is a point of the leg over an end of the germ on this wall, and its vector points towards
the viewer. -/
private theorem exists_wallEnd_of_mem_germFraming {N M : ℕ}
    {C : Fin N → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {A : Fin M → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) (hs : IsStraightEnded C A)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ germFraming (fun i => collarClosed 1 (C i)) (fun j => collarArc δ 1 (A j)))
    {r : Bool} (hz : cond r (11 / 18 ≤ q.1.2.2) (q.1.2.2 ≤ 7 / 18)) :
    (∃ (j : Fin M) (b : Bool), ((A j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r ∧
        q.1 = legPt (endPt A (j, b)) q.1.2.2) ∧
      ∃ l : ℝ, 0 < l ∧ q.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  cases r
  · obtain ⟨⟨e, he, hpt⟩, hfr⟩ := (germFraming_collar_below hg hs hδ hδ').1 q hq hz
    exact ⟨⟨e.1, e.2, mem_leftEnds.1 he, hpt⟩, hfr⟩
  · obtain ⟨⟨e, he, hpt⟩, hfr⟩ := (germFraming_collar_above hg hs hδ hδ').1 q hq hz
    exact ⟨⟨e.1, e.2, mem_rightEnds.1 he, hpt⟩, hfr⟩

/-- Near the face of the wall of the picture, a framed point of the
collar of the second germ is a point of the turn or of the leg over an end of the second germ on
the wall, and its vector points towards the viewer. -/
theorem IsWallExchangeForm.mem_turn_or_leg_of_mem_germFraming
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) (hδ' : δ ≤ 1 / 8) (hδ'' : 4 * δ / 3 ≤ |wallX r - (ξ + m)|)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ germFraming (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃ j)))
    (hz : cond r (11 / 18 ≤ q.1.2.2) (q.1.2.2 ≤ 7 / 18)) :
    (q.1 ∈ turn e₀ e₁ ((ξ + 1) / 3) (m / 3) ∨ ∃ (j : Fin m₃) (b : Bool),
        ((a₃ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r ∧
          q.1 = legPt (endPt a₃ (j, b)) q.1.2.2) ∧
      ∃ l : ℝ, 0 < l ∧ q.2 = l • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  by_cases hbz : q.1 ∈ exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3)
  · -- in the zone of the box: a point of the turn
    obtain ⟨hturn, hfr⟩ := h.mem_turn_of_mem_exchangeBoxZone hδ hδε hδ' hq hbz
    exact ⟨Or.inl hturn, hfr⟩
  · -- off the zone: a framed point of the collar of the first germ
    have hd : cond r (m / 3 < 0) (0 < m / 3) := by
      have := h.level
      cases r
      · simp only [cond_false] at this ⊢
        linarith [this.1]
      · simp only [cond_true] at this ⊢
        linarith [this.1]
    have hq₁ := (h.germFraming_collar_iff hδ hδε hδ' hδ'' q hbz).2 hq
    obtain ⟨⟨j₁, b₁, hb₁, hpt⟩, hfr⟩ :=
      exists_wallEnd_of_mem_germFraming h.germ₁ h.straight hδ hδ' hq₁ hz
    refine ⟨?_, hfr⟩
    rcases (h.exists_wallEnd_iff (endPt a₁ (j₁, b₁))).1 ⟨j₁, b₁, hb₁, rfl⟩ with
      he | he | ⟨j, b, hb, he⟩
    · rw [hpt] at hbz ⊢
      exact Or.inl (legPt_mem_turn_of_notMem hd (Or.inl he) hbz)
    · rw [hpt] at hbz ⊢
      exact Or.inl (legPt_mem_turn_of_notMem hd (Or.inr he) hbz)
    · exact Or.inr ⟨j, b, hb, by rw [← he]; exact hpt⟩

end Skein.Bigon
