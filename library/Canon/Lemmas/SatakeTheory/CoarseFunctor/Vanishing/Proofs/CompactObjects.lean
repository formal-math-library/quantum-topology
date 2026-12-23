import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums

/-!
# Compact objects of a stable infinity-category

An object of a cocomplete stable infinity-category is compact when it is so in the homotopy
category: every map to a coproduct factors through a finite part.

See more: Lurie, *Higher Algebra*, 1.4.4.1.

## Main results

* `SatakeTheory.StableHomotopy.isCardinalCompact_iff`: the comparison.
-/

universe w u

open CategoryTheory Limits Simplicial SSet InfinityCat
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.StableHomotopy

variable [UnivLE.{w, u}] [Small.{w} (ULift.{u} ℕ)] {C : SSet.{u}} {hC : IsStableCategory C}

/-- Compact objects of a stable infinity-category are those of its homotopy category. -/
theorem isCardinalCompact_iff (h : SSet.IsCocomplete.{w} C) (x : C _⦋0⦌) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x ↔
      factorsFiniteSums.{w} (StableHomotopy hC) (hoObj x) :=
  letI := hoPreadditive hC
  letI := suspensionHasShift hC
  have := hC.quasicategory
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  letI := cofiberPretriangulated hC (suspensionShiftIso hC)
  isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hC h x

end SatakeTheory.StableHomotopy

end
