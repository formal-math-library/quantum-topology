/-
Maps between contractible spaces.
-/
import Mathlib.Topology.Homotopy.Contractible

/-!
# Maps between contractible spaces

## Main results

* `Published3.exists_homotopyEquiv_of_contractibleSpace`: such a map is a homotopy equivalence.
-/

namespace Published3

open ContinuousMap

/-- A map of contractible spaces is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_contractibleSpace {X Y : Type*} [TopologicalSpace X]
    [ContractibleSpace X] [TopologicalSpace Y] [ContractibleSpace Y] (f : C(X, Y)) :
    ∃ e : X ≃ₕ Y, ⇑e = f := by
  obtain ⟨x, hx⟩ := id_nullhomotopic X
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have h (g : C(Y, Y)) : g.Homotopic (const Y y) := by simpa using hy.comp (.refl g)
  exact ⟨⟨f, const Y x, hx.symm, (h _).trans hy.symm⟩, rfl⟩

end Published3
