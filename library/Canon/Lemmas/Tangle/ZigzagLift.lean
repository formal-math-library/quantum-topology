/-
Pure braids pass through the bends of a zigzag of a band of strands.
-/
import Canon.Lemmas.Pivotal.ZigzagBend
import Canon.Lemmas.Tangle.BraidCables

/-!
# Pure braids pass through the bends of a zigzag

One more lower arc of a zigzag of a band of strands, together with the upper arc in the same place
or in the place before it, lets every pure braid pass.

## Main results

* `TangleB.FT.cables_cupAt`: the lower and the upper arc in one place.
* `TangleB.FT.cables_cupAt_succ`: a lower arc and the upper arc in the place before it.
-/

open CategoryTheory MonoidalCategory

namespace TangleB.FT

open Pivotal

variable (v : List Bool)

/-- The last lower arc and the last upper arc of a zigzag are a cable. -/
theorem cables_zigzagBend : ∀ k : ℕ,
    Cables (zigzagBend (of v) (of v)ᘁ k) (zigzagUnbend (of v) (of v)ᘁ k)
  | 0 => cables_bendL v
  | k + 1 => by
    have h := (((cables_bendL v).whiskerLeft (of v)ᘁ).comp (.of_isBraid
      (IsBraid.associator_inv (of v)ᘁ (of v) ((of v)ᘁ ⊗ of v)) (α_ _ _ _).inv_hom_id)).whiskerLeft
        (zigzagObj (of v) (of v)ᘁ k)
    have h' := h.comp (.of_isBraid (IsBraid.associator_inv (zigzagObj (of v) (of v)ᘁ k)
      ((of v)ᘁ ⊗ of v) ((of v)ᘁ ⊗ of v)) (α_ _ _ _).inv_hom_id)
    rw [← unbend_eq_unbendL] at h'
    exact h'

/-- The last lower arc of a zigzag and the upper arc before the last are a cable. -/
theorem cables_zigzagBend_succ (k : ℕ) :
    Cables (zigzagBend (of v) (of v)ᘁ (k + 1))
      (zigzagUnbend (of v) (of v)ᘁ k ▷ ((of v)ᘁ ⊗ of v)) := by
  have hb : IsBraid (bendShift (of v) (of v)ᘁ).hom := (IsBraid.associator_hom _ _ _).comp
    (((IsBraid.associator_hom _ _ _).whiskerLeft _).comp (IsBraid.associator_inv _ _ _))
  have h := (((cables_bendR v).whiskerRight (of v)).comp (.of_isBraid hb
    (bendShift _ _).hom_inv_id)).whiskerLeft (zigzagObj (of v) (of v)ᘁ k)
  have h' := h.comp (.of_isBraid (IsBraid.associator_inv (zigzagObj (of v) (of v)ᘁ k)
    ((of v)ᘁ ⊗ of v) ((of v)ᘁ ⊗ of v)) (α_ _ _ _).inv_hom_id)
  rw [← unbend_whiskerRight_eq_unbendR, ← bendL_eq_bendR] at h'
  exact h'

/-- The lower arc and the upper arc in one place of a zigzag are a cable. -/
theorem cables_cupAt (i : ℕ) : ∀ k : ℕ,
    Cables (cupAt (of v) (of v)ᘁ k i) (capAt (of v) (of v)ᘁ k i)
  | 0 => cables_zigzagBend v 0
  | k + 1 => by
    by_cases h : i ≤ k
    · have e₁ : cupAt (of v) (of v)ᘁ (k + 1) i = cupAt (of v) (of v)ᘁ k i ▷ ((of v)ᘁ ⊗ of v) :=
        if_pos h
      have e₂ : capAt (of v) (of v)ᘁ (k + 1) i = capAt (of v) (of v)ᘁ k i ▷ ((of v)ᘁ ⊗ of v) :=
        if_pos h
      rw [e₁, e₂]
      exact (cables_cupAt i k).whiskerRight _
    · have e₁ : cupAt (of v) (of v)ᘁ (k + 1) i = zigzagBend (of v) (of v)ᘁ (k + 1) := if_neg h
      have e₂ : capAt (of v) (of v)ᘁ (k + 1) i = zigzagUnbend (of v) (of v)ᘁ (k + 1) := if_neg h
      rw [e₁, e₂]
      exact cables_zigzagBend v (k + 1)

/-- A lower arc and the upper arc in the place before it are a cable. -/
theorem cables_cupAt_succ {i : ℕ} : ∀ {k : ℕ}, i < k →
    Cables (cupAt (of v) (of v)ᘁ k (i + 1)) (capAt (of v) (of v)ᘁ k i)
  | k + 1, hk => by
    have e₂ : capAt (of v) (of v)ᘁ (k + 1) i = capAt (of v) (of v)ᘁ k i ▷ ((of v)ᘁ ⊗ of v) :=
      if_pos (Nat.le_of_lt_succ hk)
    rw [e₂]
    by_cases h : i < k
    · have e₁ : cupAt (of v) (of v)ᘁ (k + 1) (i + 1) =
          cupAt (of v) (of v)ᘁ k (i + 1) ▷ ((of v)ᘁ ⊗ of v) := if_pos h
      rw [e₁]
      exact (cables_cupAt_succ h).whiskerRight _
    · obtain rfl : i = k := by omega
      have e₁ : cupAt (of v) (of v)ᘁ (i + 1) (i + 1) = zigzagBend (of v) (of v)ᘁ (i + 1) :=
        if_neg (Nat.not_succ_le_self i)
      rw [e₁, capAt_self]
      exact cables_zigzagBend_succ v i

end TangleB.FT
