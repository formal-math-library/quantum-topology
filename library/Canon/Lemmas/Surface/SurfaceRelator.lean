/-
The relator of the fundamental group of a closed orientable surface.
-/
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The surface relator

The fundamental group of the closed orientable surface of genus `g` has the presentation
`⟨a₁, b₁, …, a_g, b_g | [a₁, b₁] ⋯ [a_g, b_g]⟩`.  This file defines the relator, as an element of
the free group on `Fin g ⊕ Fin g`: the generator `aᵢ` is `Sum.inl i` and `bᵢ` is `Sum.inr i`.

## Main definitions

* `Surface.surfaceRelator g`: the word `∏ᵢ aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹`, the factors in increasing order.
-/

namespace Surface

/-- The relator `[a₀, b₀] ⋯ [a_{g-1}, b_{g-1}]` of the closed orientable surface of genus `g`, a
word in the free group on the generators `aᵢ = Sum.inl i` and `bᵢ = Sum.inr i`. -/
def surfaceRelator (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.ofFn fun i : Fin g =>
    FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) * (FreeGroup.of (Sum.inl i))⁻¹ *
      (FreeGroup.of (Sum.inr i))⁻¹).prod

/-- The relator of the sphere is trivial. -/
@[simp]
theorem surfaceRelator_zero : surfaceRelator 0 = 1 := by
  simp [surfaceRelator]

/-- The relator of the surface of genus `g + 1` is the commutator of the first handle times the
relator of the other handles. -/
theorem surfaceRelator_succ (g : ℕ) :
    surfaceRelator (g + 1) =
      FreeGroup.of (Sum.inl 0) * FreeGroup.of (Sum.inr 0) * (FreeGroup.of (Sum.inl 0))⁻¹ *
          (FreeGroup.of (Sum.inr 0))⁻¹ *
        (List.ofFn fun i : Fin g =>
          (FreeGroup.of (Sum.inl i.succ) : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1))) *
            FreeGroup.of (Sum.inr i.succ) * (FreeGroup.of (Sum.inl i.succ))⁻¹ *
            (FreeGroup.of (Sum.inr i.succ))⁻¹).prod := by
  simp [surfaceRelator, List.ofFn_succ]

end Surface
