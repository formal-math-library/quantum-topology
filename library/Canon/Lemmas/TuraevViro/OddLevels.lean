/-
The filter of the odd natural numbers tending to infinity.
-/
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Tendsto

/-!
# Odd numbers tending to infinity

Limits "as `r → ∞` through the odd integers" are limits along the filter
`atTop ⊓ 𝓟 {r : ℕ | Odd r}` on the natural numbers.  This file holds the facts about this filter
that the tests of the volume conjecture for the Turaev–Viro invariants use: what "eventually"
means for it, that it is not the trivial filter, and that the sequence `2 k + 1` tends to it.
-/

open Filter

namespace TuraevViro.OddLevels

/-- A property holds eventually along the odd numbers exactly when it holds for all odd numbers
from some number on. -/
theorem eventually_iff {p : ℕ → Prop} :
    (∀ᶠ r in atTop ⊓ 𝓟 {r : ℕ | Odd r}, p r) ↔ ∃ N, ∀ r, N ≤ r → Odd r → p r := by
  rw [eventually_inf_principal, eventually_atTop]
  rfl

/-- The sequence of the odd numbers `2 k + 1` tends to infinity through the odd numbers. -/
theorem tendsto_two_mul_add_one :
    Tendsto (fun k : ℕ => 2 * k + 1) atTop (atTop ⊓ 𝓟 {r : ℕ | Odd r}) :=
  tendsto_inf.2 ⟨tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id,
    tendsto_principal.2 (Eventually.of_forall fun k => odd_two_mul_add_one k)⟩

/-- There are arbitrarily large odd numbers: the filter is not trivial. -/
theorem neBot : (atTop ⊓ 𝓟 {r : ℕ | Odd r}).NeBot :=
  (atTop_neBot.map _).mono tendsto_two_mul_add_one

end TuraevViro.OddLevels
