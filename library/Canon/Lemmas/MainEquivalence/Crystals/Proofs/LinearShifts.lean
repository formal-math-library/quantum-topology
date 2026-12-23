import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Families.Proofs.LinearShifts

/-!
# Shifts of sheaves are linear over the ground field

The triangulated category of sheaves on a prestack and that of half-twisted crystals are linear over
the ground field, and so are their shifts.

## Main results

* `CategoryTheory.Functor.linear_shiftFunctor`: categories with a faithful linear functor.
* Instances: the shifts of sheaves and of half-twisted crystals are linear.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsStatement SSet InfinityCat
  LanglandsSpectral.RankOne

noncomputable section

/-- A faithful linear functor that commutes with the shifts detects whether they are linear. -/
theorem CategoryTheory.Functor.linear_shiftFunctor {R C D : Type*} [Semiring R] [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.Faithful]
    [F.CommShift ℤ] [F.Linear R] (n : ℤ) [(shiftFunctor D n).Linear R] :
    (shiftFunctor C n).Linear R where
  map_smul {X Y} f r := F.map_injective (by
    rw [← cancel_mono ((F.commShiftIso n).hom.app Y), F.commShiftIso_hom_naturality, F.map_smul,
      F.map_smul, Functor.map_smul, Linear.comp_smul, Linear.smul_comp,
      F.commShiftIso_hom_naturality])

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

namespace CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours linearColours

/-- **The shifts of sheaves are linear** over the ground field. -/
instance (Y : Prestack k) (n : ℤ) :
    (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) n).Linear k := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have : (shiftFunctor (ColoursQCoh hm Y) n).Linear k :=
    { map_smul := fun f r => (Functor.map_comp _ (unitScalar (scalars hm Y r) _) f).trans
        (congrArg (· ≫ _) (map_unitScalar_shift _ _ n)) }
  let : (toColours hm Y).CommShift ℤ := (chosenColours hm Y).commShift
  exact (toColours hm Y).linear_shiftFunctor n

end CoarseFunctor

/-- **The shifts of half-twisted crystals are linear** over the ground field. -/
instance {X : ClassicalPrestack k} (L : StackLine X) (n : ℤ) :
    (shiftFunctor (StableHomotopy (isStableCategory_halfTwisted L)) n).Linear k :=
  (MainEquivalence.ofHalfTwisted L).linear_shiftFunctor n

end SatakeTheory
