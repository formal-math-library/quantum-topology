/-
Surfaces with incoming intervals that are alone on their boundary circles.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Next
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.ModuliParts

/-!
# Entries

An *entry* of a surface is an incoming interval that is alone on its boundary circle.  Cutting off
an annulus at an entry makes it a closed boundary.  Surfaces with given entries form a union of
components of the moduli space.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.HasEntries`: the incoming intervals in a set are entries.
* `StatementNotions.OpenModuli.entriesPart`: the surfaces with given entries.
-/

open ChainFactorization

universe u

namespace StatementNotions.OpenModuli

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ}

namespace SurfaceFamily

/-- The incoming intervals in `I` are alone on their boundary circles. -/
def HasEntries (X : SurfaceFamily α β n) (I : Set (Fin α.numOpen)) : Prop :=
  ∀ k ∈ I, X.next (.inl k) = .inl k

variable {X Y : SurfaceFamily α β n} {I : Set (Fin α.numOpen)}

/-- Entries do not depend on the parameter. -/
theorem hasEntries_comap_iff (θ : Fin (m + 1) → Fin (n + 1)) :
    (X.comap θ).HasEntries I ↔ X.HasEntries I := by
  rw [HasEntries, next_comap, HasEntries]

/-- Isomorphic surfaces have the same entries. -/
theorem IsSmoothIso.hasEntries {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    (h : IsSmoothIso X Y φ) (hY : Y.HasEntries I) : X.HasEntries I := by
  rwa [HasEntries, ← h.next_eq]

end SurfaceFamily

/-- The surfaces that have given entries. -/
def entriesPart (β : OpenClosedBoundary L) (I : Set (Fin α.numOpen)) : ModuliPart α β where
  mem X := X.HasEntries I
  mem_of_isSmoothIso := SurfaceFamily.IsSmoothIso.hasEntries
  mem_comap_iff θ _ := SurfaceFamily.hasEntries_comap_iff θ

end StatementNotions.OpenModuli
