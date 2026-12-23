/-
Compact orientable surfaces, written as finite unions of pieces, are the spaces with a complexity.
-/
import Canon.Surface.ChiMinus

/-!
# Pieces of finite type and the complexity `χ₋`

A space which is the disjoint union of finitely many open pieces, each a connected surface of
some type `(g, n, 0)`, has a complexity `χ₋`, and conversely.

## Main result

* `Surface.exists_hasChiMinus_iff`: the two conditions are equivalent.
-/

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- A space has some complexity `χ₋` exactly when it is cut into finitely many pairwise disjoint
open pieces, each a connected orientable surface of some type `(g, n, 0)`. -/
theorem exists_hasChiMinus_iff :
    (∃ c : ℕ, HasChiMinus S c) ↔
      ∃ (k : ℕ) (C : Fin k → Set S), (∀ j, IsOpen (C j)) ∧
        Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ⋃ j, C j = Set.univ ∧
          ∀ j, ∃ g n : ℕ, IsOfType ↥(C j) g n 0 := by
  constructor
  · rintro ⟨-, k, C, g, n, hopen, hdisj, hcover, htype, -⟩
    exact ⟨k, C, hopen, hdisj, hcover, fun j => ⟨g j, n j, htype j⟩⟩
  · rintro ⟨k, C, hopen, hdisj, hcover, htype⟩
    choose g n htype using htype
    exact ⟨_, k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩

end Surface
