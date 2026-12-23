/-
Surfaces that are unions of discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Classification

/-!
# Unions of discs

A union of discs is determined by the order of the open boundaries along the discs and by the branes
of the discs without open boundaries.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsDiscs`: the surface is such a union.
-/

open ChainFactorization Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- A union of discs: `π` is the next open boundary along the discs, `s` are the branes of the discs
without open boundaries. -/
structure IsDiscs (X : SurfaceFamily α β 0) (π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen))
    (s : Multiset L) : Prop where
  simplyConnectedSpace : ∀ x : X.carrier, SimplyConnectedSpace (connectedComponent x)
  next_eq : X.next = π
  exists_free : ∃ (n : ℕ) (x : Fin n → (𝓡∂ 2).boundary X.carrier),
    (∀ k l, (x l).1 ∈ connectedComponent (x k).1 → k = l) ∧
      (∀ y, X.endsAt y = ∅ ↔ ∃ k, y ∈ connectedComponent (x k).1) ∧
        s = Finset.univ.val.map fun k => X.label (x k)

end StatementNotions.OpenModuli.SurfaceFamily

end
