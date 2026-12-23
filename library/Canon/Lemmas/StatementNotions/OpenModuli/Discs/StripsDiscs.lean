/-
Strips and discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Classification

/-!
# Strips and discs

A filling system cuts a surface into discs, between which there are strips.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.AreStripsDiscs`: the conditions on the two surfaces.
-/

open ChainFactorization

universe u

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}

/-- The surfaces of `B` are strips, those of `D` are discs, and a disc with at most two ends has no
strip to another disc. -/
structure AreStripsDiscs (B : SurfaceFamily α γ n) (D : SurfaceFamily γ β n) : Prop where
  left : ∀ x : B.carrier, SimplyConnectedSpace (connectedComponent x) ∧ (B.endsAt x).Nonempty
  right : ∀ x : D.carrier, SimplyConnectedSpace (connectedComponent x)
  next_next : ∀ e, B.next (B.next e) = e
  next_ne : ∀ e, B.next e ≠ e
  isRight_next : ∀ o, (B.next (.inl o)).isRight
  stable : ∀ s t, D.next (D.next (.inl s)) = .inl s → B.next (.inr s) = .inr t →
    D.next (.inl s) = .inl t

end StatementNotions.OpenModuli.SurfaceFamily
