import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.Order.Bounds.Basic

/-!
# The integers `d_β` of a root pairing

For a root pairing `P` over `ℤ`, `RootPairing.symmetrizers P` is the set of the families `d` of
positive integers on the roots with `d_α ⟨β, α^∨⟩ = d_β ⟨α, β^∨⟩` for all roots `α` and `β`. The
squares of the lengths of the roots for an invariant form are such a family, and so are their
multiples on each component. The least family consists of the integers `d_β` that enter the
quantum group of `P`: `1` on the short roots of each component and `2` or `3` on the long ones.
-/

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The families of positive integers `d` on the roots of `P` that symmetrise the pairing:
`d_α ⟨β, α^∨⟩ = d_β ⟨α, β^∨⟩` for all roots `α` and `β`. -/
def symmetrizers (P : RootPairing ι ℤ M N) : Set (ι → ℕ) :=
  {d | (∀ α, 0 < d α) ∧ ∀ α β, (d α : ℤ) * P.pairing β α = d β * P.pairing α β}

variable {P : RootPairing ι ℤ M N}

/-- A root pairing has at most one least symmetrising family. -/
theorem eq_of_isLeast_symmetrizers {d d' : ι → ℕ} (h : IsLeast P.symmetrizers d)
    (h' : IsLeast P.symmetrizers d') : d = d' :=
  h.unique h'

/-- When the pairing of roots with coroots is symmetric, the least symmetrising family is the
constant `1`. -/
theorem isLeast_symmetrizers_one (h : ∀ α β, P.pairing α β = P.pairing β α) :
    IsLeast P.symmetrizers fun _ => 1 :=
  ⟨⟨fun _ => Nat.one_pos, fun α β => by rw [h α β]⟩, fun _ hd α => hd.1 α⟩

end RootPairing
