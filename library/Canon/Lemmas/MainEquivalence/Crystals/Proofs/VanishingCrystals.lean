import Canon.Lemmas.MainEquivalence.Crystals.Proofs.OpenCover
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted

/-!
# Half-twisted crystals that vanish on a part of a prestack

The half-twisted crystals that vanish over a class of points closed under maps have shifts that do.

## Main definition

* `SatakeTheory.MainEquivalence.vanishingHalfTwisted`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **The half-twisted crystals that vanish on a class of points.** -/
def vanishingHalfTwisted (L : StackLine X) (U : ObjectProperty X.obj) :
    ObjectProperty (StableHomotopy (isStableCategory_halfTwisted L)) :=
  fun F => ZeroOver {a | U (SquareRootPoint.point a)} ((ofHalfTwisted L).obj F)

/-- Their shifts vanish there if the class is closed under maps. -/
theorem isStableUnderShift_vanishingHalfTwisted (L : StackLine X) {U : ObjectProperty X.obj}
    (hU : ∀ {a b : X.obj}, (a ⟶ b) → U a → U b) :
    (vanishingHalfTwisted L U).IsStableUnderShift ℤ := by
  let R := restrictCrystals (X := squareRootGerbe L) (fun a => U (SquareRootPoint.point (L := L) a))
    fun f => hU (SquareRootPoint.Hom.point f)
  obtain ⟨_, _⟩ : ∃ _ : R.CommShift ℤ, R.IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  exact ⟨fun n => ⟨fun F hF => (isZero_restrictCrystals_iff _).1 (((shiftFunctor _ n).map_isZero
    ((isZero_restrictCrystals_iff _).2 hF)).of_iso
      (((ofHalfTwisted L ⋙ R).commShiftIso n).app F))⟩⟩

end SatakeTheory.MainEquivalence

end
