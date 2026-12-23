import Canon.Lemmas.Port.Notions.TQFT.Bordism

/-!
# The ends of a bordism

The boundary of the carrier of a bordism is the union of its incoming and its outgoing boundary.
-/

open Set
open scoped Manifold

namespace Port.Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- The two ends of a bordism make up its boundary. -/
theorem boundary_eq_union (W : Bordism X Y) :
    (collarModel d).boundary W.carrier = W.inBoundary ∪ W.outBoundary := by
  rw [W.boundary_eq]
  congr 1 <;> ext q <;> exact
    ⟨fun ⟨⟨x, t⟩, ht, h⟩ ↦ ⟨x, by cases ht; exact h⟩, fun ⟨x, h⟩ ↦ ⟨(x, 0), rfl, h⟩⟩

end Port.Bordism
