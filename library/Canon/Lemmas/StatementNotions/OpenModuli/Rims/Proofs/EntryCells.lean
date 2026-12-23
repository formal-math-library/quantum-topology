/-
The functor of the system of discs respects entries.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Entries
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Entries
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Cells

/-!
# Entries and the functor of the system of discs

Surfaces have the same entries as the lists that say how they are glued.  So the functor of the
system of discs respects the parts of surfaces with given entries.

## Main results

* `StatementNotions.OpenModuli.functor_map_entriesProj`: the projection to the lists with given
  entries corresponds to the projection to the surfaces with these entries.
-/

open CategoryTheory ChainFactorization

universe u

namespace StatementNotions.OpenModuli

open FurtherNotions.CircleCap (entriesProj isInvariant_hasEntries)
open SurfaceFamily (orientationTheory)

variable {L : Type u}

/-- **A surface has the same entries** as its list. -/
theorem SurfaceFamily.HasShape.hasEntries_iff {α β : OpenClosedBoundary L} {n : ℕ}
    {X : SurfaceFamily α β n} {l : CellList α β} {q} (h : X.HasShape l q) (hl : l.IsNodal)
    {I : Set (Fin α.numOpen)} : X.HasEntries I ↔ FurtherNotions.CircleCap.HasEntries l I := by
  refine ⟨fun H k hk s hs => (h.next_eq_self_iff hl (k := .inl k) hs).1 (H k hk), fun H k hk => ?_⟩
  obtain ⟨s, hs⟩ := hl.exists_hasEnd (.inl k)
  exact (h.next_eq_self_iff hl hs).2 (H k hk s hs)

/-- **The functor of the system of discs respects entries.** -/
theorem functor_map_entriesProj {K : Type u} [Field K] [CharZero K] {d : ℤ} {X Y : Open K d L}
    (I : Set (Fin X.obj.boundary.numOpen)) (φ : X ⟶ Y) :
    (Universal.contraction L K d).discSystem.functor.map
        (ObjectProperty.homMk (entriesProj I φ.hom) : X ⟶ Y) =
      ((entriesPart Y.obj.boundary I).fillingClasses (α := boundaryType X) (β := boundaryType Y)
        (orientationTheory L)).proj K d
          ((Universal.contraction L K d).discSystem.functor.map φ) :=
  functor_map_proj (entriesPart _ I) (isInvariant_hasEntries I) (fun hl h => h.hasEntries_iff hl) φ

end StatementNotions.OpenModuli
