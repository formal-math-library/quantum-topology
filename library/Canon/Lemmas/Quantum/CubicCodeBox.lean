import Canon.Quantum.CubicCode.Lattice
import Mathlib.Data.Set.Card

/-!
# The boxes of the cubic lattice

The box of width `w` with least corner `v` is the translate by `v` of the cube `{0, …, w - 1}³`, so
it has `w ^ 3` sites.

## Main results

* `Quantum.CubicCode.box_eq_range`, `Quantum.CubicCode.ncard_box`
-/

namespace Quantum.CubicCode

/-- The sites of a box are the sums of its least corner with the points of `{0, …, w - 1}³`. -/
theorem box_eq_range (v : Fin 3 → ℤ) (w : ℕ) :
    box v w = Set.range fun (a : Fin 3 → Fin w) i => v i + (a i : ℕ) := by
  ext u
  refine ⟨fun h => ⟨fun i => ⟨(u i - v i).toNat, by have := h i; omega⟩, ?_⟩, ?_⟩
  · funext i
    have := h i
    simp only
    omega
  · rintro ⟨a, rfl⟩ i
    have := (a i).isLt
    simp only
    omega

/-- A box of width `w` has `w ^ 3` sites. -/
theorem ncard_box (v : Fin 3 → ℤ) (w : ℕ) : (box v w).ncard = w ^ 3 := by
  rw [box_eq_range, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ]
  · simp
  · intro a b h
    funext i
    exact Fin.ext (by simpa using congrFun h i)

end Quantum.CubicCode
