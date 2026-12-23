/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Zone
import Canon.Lemmas.Skein.BigonWallArc.Basic
import Canon.Lemmas.Skein.BigonWallPicture.Legs

/-!
# The ends on the wall of a pair of germs in the normal form of an exchange

For a pair of germs in the normal form of an exchange at a wall of the strip
(`Skein.Bigon.IsWallExchangeForm`), this file lists the ends of the first germ on the wall of
the exchange: the two ends of the picture, over the points `e₀` and `e₁`, and the ends of the
second germ.  The legs of the box over the latter do not meet the legs over `e₀`, `e₁` nor a
turn between them.

## Main results

* `Skein.Bigon.IsWallExchangeForm.endPt_lower`, `Skein.Bigon.IsWallExchangeForm.endPt_upper`:
  the two ends of the picture are on the wall, over `e₀` and `e₁`.
* `Skein.Bigon.IsWallExchangeForm.exists_wallEnd_iff`: the points of the ends of the first germ
  on the wall.
* `Skein.Bigon.IsWallExchangeForm.legPt_notMem_exchangeBoxZone`: a leg over an end of the second
  germ on the wall is disjoint from the legs over `e₀`, `e₁` and from the turns between them.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- The first coordinate of a point of a segment orthogonal to the walls at the level of a
wall. -/
private theorem segPt_wallX_fst (e : ℝ × ℝ) (r : Bool) :
    ((segPt e (wallX r)).1.1 : ℝ) = wallX r := by
  have h : wallX r ∈ Icc (0 : ℝ) 1 := by cases r <;> simp [wallX]
  simp [segPt, stripPt, projIcc_of_mem zero_le_one h]

/-- The parameter at the distance `0` from an end of an arc is the parameter of the end. -/
private theorem endAt_zero_eq (e : Bool) : endAt e 0 = Skein.endParam e := by
  cases e <;> simp [endAt, Skein.endParam]

/-- A point of the segment from `e₀` to `e₁` has its second coordinate between those of the two
points and its height between their heights. -/
private theorem between_of_smoothTransition {e₀ e₁ : ℝ × ℝ} (hh : e₀.2 < e₁.2) (x : ℝ) :
    (min e₀.1 e₁.1 ≤ (e₀ + Real.smoothTransition x • (e₁ - e₀)).1 ∧
        (e₀ + Real.smoothTransition x • (e₁ - e₀)).1 ≤ max e₀.1 e₁.1) ∧
      e₀.2 ≤ (e₀ + Real.smoothTransition x • (e₁ - e₀)).2 ∧
        (e₀ + Real.smoothTransition x • (e₁ - e₀)).2 ≤ e₁.2 := by
  have h0 := Real.smoothTransition.nonneg x
  have h1 := Real.smoothTransition.le_one x
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add, Prod.smul_snd,
    Prod.snd_sub, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rcases le_total e₀.1 e₁.1 with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith
  · rcases le_total e₀.1 e₁.1 with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  · nlinarith
  · nlinarith

variable {r : Bool} {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {e₀ e₁ : ℝ × ℝ} {ξ m ε : ℝ}

/-- The lower end of the picture of a pair of germs in the normal form of an exchange is on the
wall, over `e₀`. -/
theorem IsWallExchangeForm.endPt_lower
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) :
    ((a₁ jl (Skein.endParam el, 0)).1.1 : ℝ) = wallX r ∧ endPt a₁ (jl, el) = e₀ := by
  refine ⟨by rw [h.lower, segPt_wallX_fst], ?_⟩
  simp only [endPt, h.lower]
  rfl

/-- The upper end of the picture of a pair of germs in the normal form of an exchange is on the
wall, over `e₁`. -/
theorem IsWallExchangeForm.endPt_upper
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) :
    ((a₁ ju (Skein.endParam eu, 0)).1.1 : ℝ) = wallX r ∧ endPt a₁ (ju, eu) = e₁ := by
  refine ⟨by rw [h.upper, segPt_wallX_fst], ?_⟩
  simp only [endPt, h.upper]
  rfl

/-- The points of the wall of the ends of the first germ of a pair in the normal form of an
exchange which lie on the wall of the picture are `e₀`, `e₁` and the points of the ends of the
second germ on this wall. -/
theorem IsWallExchangeForm.exists_wallEnd_iff
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) (e : ℝ × ℝ) :
    (∃ (j : Fin m₁) (b : Bool), ((a₁ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r ∧
        e = endPt a₁ (j, b)) ↔
      e = e₀ ∨ e = e₁ ∨ ∃ (j : Fin m₃) (b : Bool),
        ((a₃ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r ∧ e = endPt a₃ (j, b) := by
  constructor
  · rintro ⟨j, b, hb, rfl⟩
    by_cases hl : (j, b) = (jl, el)
    · exact Or.inl (hl ▸ h.endPt_lower.2)
    by_cases hu : (j, b) = (ju, eu)
    · exact Or.inr (Or.inl (hu ▸ h.endPt_upper.2))
    obtain ⟨j', b', he⟩ := h.ends₁ j b hu hl
    have h0 := he 0 ⟨le_rfl, h.pos.le⟩ 0
    rw [endAt_zero_eq, endAt_zero_eq] at h0
    refine Or.inr (Or.inr ⟨j', b', by rw [← h0]; exact hb, ?_⟩)
    simp only [endPt, h0]
  · rintro (rfl | rfl | ⟨j, b, hb, rfl⟩)
    · exact ⟨jl, el, h.endPt_lower.1, h.endPt_lower.2.symm⟩
    · exact ⟨ju, eu, h.endPt_upper.1, h.endPt_upper.2.symm⟩
    · obtain ⟨j', b', he⟩ := h.ends₃ j b
      have h0 := he 0 ⟨le_rfl, h.pos.le⟩ 0
      rw [endAt_zero_eq, endAt_zero_eq] at h0
      refine ⟨j', b', by rw [← h0]; exact hb, ?_⟩
      simp only [endPt, h0]

/-- For a pair of germs in the normal form of an exchange, a leg of the box over an end of the
second germ on the wall of the picture does not meet the legs over `e₀`, `e₁` nor a turn between
them. -/
theorem IsWallExchangeForm.legPt_notMem_exchangeBoxZone
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {j : Fin m₃} {b : Bool}
    (hb : ((a₃ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r) (z₀ d z : ℝ) :
    legPt (endPt a₃ (j, b)) z ∉ legs [e₀, e₁] ∧ legPt (endPt a₃ (j, b)) z ∉ turn e₀ e₁ z₀ d := by
  have hgap : ∀ e : ℝ × ℝ, (min e₀.1 e₁.1 ≤ e.1 ∧ e.1 ≤ max e₀.1 e₁.1) ∧ e₀.2 ≤ e.2 ∧
      e.2 ≤ e₁.2 → legPt (endPt a₃ (j, b)) z ≠ legPt e z := by
    rintro e ⟨⟨h1, h2⟩, h3, h4⟩ heq
    have hfst := congrArg Prod.fst heq
    rcases h.gap j b hb with ⟨hg2, hg1⟩ | ⟨hg2, hg1⟩
    · exact (legPt_fst_lt (e := endPt a₃ (j, b)) (e' := e) (hg1.trans_le h1)
        (hg2.trans_le h3) z).ne hfst
    · exact (legPt_fst_lt (e := e) (e' := endPt a₃ (j, b)) (h2.trans_lt hg1)
        (h4.trans_lt hg2) z).ne' hfst
  constructor
  · rw [mem_legs_iff_of_level (legPt_snd_snd _ z)]
    rintro ⟨e, he, heq⟩
    have hle := h.height_lt.le
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hgap e ⟨⟨min_le_left _ _, le_max_left _ _⟩, le_rfl, hle⟩ heq
    · exact hgap e ⟨⟨min_le_right _ _, le_max_right _ _⟩, hle, le_rfl⟩ heq
  · rintro ⟨τ, hτ⟩
    have hz : z₀ + d * τ ^ 2 = z := by
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hτ
      simpa [turnPt] using this
    rw [turnPt, hz] at hτ
    exact hgap _ (between_of_smoothTransition h.height_lt _) hτ.symm

end Skein.Bigon
