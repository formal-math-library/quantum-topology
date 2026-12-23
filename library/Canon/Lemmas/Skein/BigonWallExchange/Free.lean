/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Zone
import Canon.Lemmas.Skein.BigonWallArc.Legs

/-!
# The two free ends of an exchange in normal form

In a pair of germs in the normal form of an exchange at a wall of the strip
(`Skein.Bigon.IsWallExchangeForm`) the first germ has two ends which are not ends of the
second: the ends of the picture, over the points `e₀` and `e₁` of the wall.  The first germ is
straight near the walls, so near these two ends its cores run on the segments orthogonal to the
wall through `e₀` and `e₁`.

* `Skein.Bigon.IsWallExchangeForm.free_mem_exchangeZone`: up to a small distance from the two
  ends the cores lie in the zone of the picture.
* `Skein.Bigon.IsWallExchangeForm.free_collar_mem_exchangeBoxZone`: for a small width the end
  zones of the collars of the two arcs lie, in the box, in the zone of the picture.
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

/-- The first coordinate of a wall lies in `[0, 1]`. -/
theorem wallX_mem (r : Bool) : wallX r ∈ Icc (0 : ℝ) 1 := by
  cases r
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- The distance from the wall of the level of the feet of the turn: inside the strip the
levels up to this distance from the wall are beyond the feet. -/
theorem wallX_level_iff
    (hl : cond r (m < 0 ∧ 5 / 6 < ξ + m ∧ ξ < 1) (0 < m ∧ ξ + m < 1 / 6 ∧ 0 < ξ)) (v : ℝ) :
    cond r (ξ + m ≤ wallX r + (1 - 2 * wallX r) * v) (wallX r + (1 - 2 * wallX r) * v ≤ ξ + m) ↔
      v ≤ |wallX r - (ξ + m)| := by
  cases r
  · obtain ⟨h1, h2, h3⟩ := hl
    simp only [wallX, cond_false]
    rw [abs_of_neg (by linarith)]
    constructor <;> intro h <;> linarith
  · obtain ⟨h1, h2, h3⟩ := hl
    simp only [wallX, cond_true]
    rw [abs_of_pos (by linarith)]
    constructor <;> intro h <;> linarith

/-- An end of a germ which is straight near the walls, at the wall of the picture over one of
the two points `e₀`, `e₁`: up to a small distance from the end the core lies in the zone of the
picture. -/
private theorem mem_exchangeZone_of_straight (hs : IsStraightEnded c₁ a₁)
    (hl : cond r (m < 0 ∧ 5 / 6 < ξ + m ∧ ξ < 1) (0 < m ∧ ξ + m < 1 / 6 ∧ 0 < ξ))
    {j : Fin m₁} {b : Bool} {e : ℝ × ℝ} (he : e = e₀ ∨ e = e₁)
    (hend : a₁ j (Skein.endParam b, 0) = segPt e (wallX r)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (1 / 8)) (hτ' : 4 * τ / 3 ≤ |wallX r - (ξ + m)|) :
    a₁ j (endAt b τ, 0) ∈ exchangeZone r e₀ e₁ ξ m := by
  have hpar : endAt b τ = if b then 1 - τ else τ := by cases b <;> rfl
  have hx0 : ((a₁ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r := by
    rw [hend]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one (wallX_mem r))
  obtain ⟨h1, h2, h3⟩ := hs.apply_revParam j b hτ 0
  rw [← hpar, hx0] at h1
  rw [← hpar, hend] at h2 h3
  have hpt : a₁ j (endAt b τ, 0) = segPt e (a₁ j (endAt b τ, 0)).1.1 := by
    refine Prod.ext (Prod.ext ?_ h2) h3
    exact (projIcc_val zero_le_one _).symm
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact (wallX_level_iff hl _).2 hτ'
  · rcases he with rfl | rfl
    · exact Or.inl hpt
    · exact Or.inr (Or.inl hpt)

/-- The end zone of the collar of an arc of a germ which is straight near the walls, at an end
at the wall of the picture over one of the two points `e₀`, `e₁`: for a small width it lies, in
the box, in the zone of the picture. -/
private theorem collar_mem_exchangeBoxZone_of_straight
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₁ a₁)
    (hs : IsStraightEnded c₁ a₁)
    (hl : cond r (m < 0 ∧ 5 / 6 < ξ + m ∧ ξ < 1) (0 < m ∧ ξ + m < 1 / 6 ∧ 0 < ξ))
    {j : Fin m₁} {b : Bool} {e : ℝ × ℝ} (he : e = e₀ ∨ e = e₁)
    (hend : a₁ j (Skein.endParam b, 0) = segPt e (wallX r)) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) (hδ'' : 4 * δ / 3 ≤ |wallX r - (ξ + m)|) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    boxMap (collarArc δ 1 (a₁ j) (endAt b t, 0)) ∈
      exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3) := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, by linarith⟩
  have hpar : endAt b t = if b then 1 - t else t := by cases b <;> rfl
  have hx0 : ((a₁ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r := by
    rw [hend]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one (wallX_mem r))
  have hept : endPt a₁ (j, b) = e := by
    rw [endPt, hend]
    rfl
  have hκ : collarParam δ 1 t ≤ δ := collarParam_le_of_le hδI (by norm_num) ht.1 ht.2
  have hsh := collarShift_mem ht.1
  obtain ⟨hpt, -⟩ := hs.boxMap_collarArc hg.end_upward hδI (j, b) (τ := t)
    ⟨ht.1, by linarith [ht.2]⟩ (hκ.trans hδ')
  simp only [← hpar, hx0, hept] at hpt
  rw [hpt]
  refine ⟨?_, Or.inl ?_⟩
  · rw [legPt_snd_snd]
    have hv := (wallX_level_iff hl (4 * collarParam δ 1 t / 3 - collarShift t)).2
      (by linarith [hsh.1])
    cases r
    · simp only [cond_false] at hv ⊢
      linarith
    · simp only [cond_true] at hv ⊢
      linarith
  · rcases he with rfl | rfl
    · exact legPt_mem_legs (List.mem_cons_self ..) _
    · exact legPt_mem_legs (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _

/-- **The free ends lie in the zone.**  Up to a small distance from the two ends of the picture
the cores of the two legs of the first germ lie in the zone of the picture. -/
theorem IsWallExchangeForm.free_mem_exchangeZone
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (1 / 8)) (hτ' : 4 * τ / 3 ≤ |wallX r - (ξ + m)|) :
    a₁ ju (endAt eu τ, 0) ∈ exchangeZone r e₀ e₁ ξ m ∧
      a₁ jl (endAt el τ, 0) ∈ exchangeZone r e₀ e₁ ξ m :=
  ⟨mem_exchangeZone_of_straight h.straight h.level (Or.inr rfl) h.upper hτ hτ',
    mem_exchangeZone_of_straight h.straight h.level (Or.inl rfl) h.lower hτ hτ'⟩

/-- **The collars of the free ends lie in the zone of the box.**  For a small width the end
zones of the collars of the two legs of the picture lie, in the box, in the zone of the
picture. -/
theorem IsWallExchangeForm.free_collar_mem_exchangeBoxZone
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) (hδ'' : 4 * δ / 3 ≤ |wallX r - (ξ + m)|) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    boxMap (collarArc δ 1 (a₁ ju) (endAt eu t, 0)) ∈
        exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3) ∧
      boxMap (collarArc δ 1 (a₁ jl) (endAt el t, 0)) ∈
        exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3) :=
  ⟨collar_mem_exchangeBoxZone_of_straight h.germ₁ h.straight h.level (Or.inr rfl) h.upper hδ
      hδ' hδ'' ht,
    collar_mem_exchangeBoxZone_of_straight h.germ₁ h.straight h.level (Or.inl rfl) h.lower hδ
      hδ' hδ'' ht⟩

end Skein.Bigon
