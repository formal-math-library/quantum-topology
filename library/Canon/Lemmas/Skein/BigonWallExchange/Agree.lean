/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.CollarAgree
import Canon.Lemmas.Skein.BigonWallExchange.BoxZone
import Canon.Lemmas.Skein.BigonWallExchange.Free

/-!
# The collars of an exchange in normal form agree off the zone of the picture

For a pair of germs in the normal form of an exchange at a wall of the strip
(`Skein.Bigon.IsWallExchangeForm`), the collars of one small width have the same framed sets in
the box outside the zone of the picture (`Skein.Bigon.exchangeBoxZone`): the two germs have the
same ends, except for the two legs of the picture, whose end zones lie in the zone, and the
same transversals outside the zone of the strip.

## Main results

* `Skein.Bigon.IsWallExchangeForm.germFraming_collar_iff`: the framed sets in the box of the two
  collars agree off the zone of the picture.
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

/-- **The collars of a pair of germs in the normal form of an exchange agree off the zone.**  The
collars of a small width of a pair of germs in the normal form of an exchange at a wall have the
same framed sets in the box off the zone of the picture: the legs over the two ends of the
picture and the turn between them, from the feet of the turn to the face of the wall. -/
theorem IsWallExchangeForm.germFraming_collar_iff
    (h : IsWallExchangeForm r c₁ a₁ c₃ a₃ ju jl eu el e₀ e₁ ξ m ε) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) (hδ' : δ ≤ 1 / 8) (hδ'' : 4 * δ / 3 ≤ |wallX r - (ξ + m)|)
    (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))
    (hq : q.1 ∉ exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3)) :
    q ∈ germFraming (fun i => collarClosed 1 (c₁ i)) (fun j => collarArc δ 1 (a₁ j)) ↔
      q ∈ germFraming (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃ j)) := by
  have hsub : Icc (0 : ℝ) δ ⊆ Icc (0 : ℝ) ε := Icc_subset_Icc_right hδε
  -- the two legs of the picture are free up to the distance `δ` from their ends
  have hfree : ∀ τ ∈ Icc (0 : ℝ) δ, a₁ ju (endAt eu τ, 0) ∈ exchangeZone r e₀ e₁ ξ m ∧
      a₁ jl (endAt el τ, 0) ∈ exchangeZone r e₀ e₁ ξ m := fun τ hτ =>
    h.free_mem_exchangeZone ⟨hτ.1, hτ.2.trans hδ'⟩
      (le_trans (by have := hτ.2; linarith) hδ'')
  refine germFraming_collar_iff_of_ends h.germ₁ h.germ₃ (ε := δ) ⟨hδ, le_rfl⟩
    (hδ'.trans (by norm_num)) ?_ ?_ ?_ h.trans₁ h.trans₃ q hq
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact (boxMap_collarPt_mem_exchangeBoxZone_iff h.level g).2 hg
  · intro j' e'
    obtain ⟨j, e, hje⟩ := h.ends₃ j' e'
    exact ⟨j, e, fun τ hτ s => hje τ (hsub hτ) s⟩
  · intro j e
    by_cases hu : (j, e) = (ju, eu)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
      exact Or.inr ⟨fun τ hτ => (hfree τ hτ).1,
        fun t ht => (h.free_collar_mem_exchangeBoxZone hδ hδ' hδ'' ht).1⟩
    by_cases hl : (j, e) = (jl, el)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
      exact Or.inr ⟨fun τ hτ => (hfree τ hτ).2,
        fun t ht => (h.free_collar_mem_exchangeBoxZone hδ hδ' hδ'' ht).2⟩
    · obtain ⟨j', e', hje⟩ := h.ends₁ j e hu hl
      exact Or.inl ⟨j', e', fun τ hτ s => hje τ (hsub hτ) s⟩

end Skein.Bigon
