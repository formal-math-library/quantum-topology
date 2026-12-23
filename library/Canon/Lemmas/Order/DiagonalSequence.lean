/-
Diagonal sequences.
-/
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Diagonal sequences

Properties that hold eventually, for each index, hold eventually along indices that tend to infinity
slowly.

## Main result

* `Filter.exists_tendsto_diagonal`
-/

namespace Filter

/-- **Diagonal sequences**: properties that hold eventually for each index hold eventually along
indices that tend to infinity. -/
theorem exists_tendsto_diagonal {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ ∀ᶠ n in atTop, P (s n) n := by
  choose N hN using fun k => eventually_atTop.1 (h k)
  refine ⟨fun n => Nat.findGreatest (fun k => N k ≤ n) n, tendsto_atTop.2 fun m => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (N m)] with n h1 h2 using
      Nat.le_findGreatest h1 h2
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn using
      hN _ n (Nat.findGreatest_spec (P := fun k => N k ≤ n) n.zero_le hn)

end Filter
