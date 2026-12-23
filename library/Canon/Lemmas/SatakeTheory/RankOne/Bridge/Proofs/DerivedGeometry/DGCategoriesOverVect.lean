import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.DGCategories.Assembly

/-!
# DG categories are modules over complexes, assembled

Over a field of characteristic zero the modules over a semifree algebra are presentable, stable
and compatible with small colimits, and base change is left adjoint to restriction, so `Vect` is
rigid and the modules over every algebra are a DG category.  As dg algebras model the animated
algebras, this is the whole of the step on DG categories, granted that exterior products of affine
schemes are tensor products over `Vect`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.1.9-10.

## Main results

* `DerivedGeometry.isPresentable_moduleCategory`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- The modules over a semifree algebra are presentable. -/
theorem isPresentable_moduleCategory (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ h : SSet.Quasicategory (moduleCategory R),
      @InfinityCat.IsPresentable.{u} (moduleCategory R) h :=
  isPresentable_moduleCategory_of_compact_unitShifts R (isCardinalCompact_shift_unit R)

end SatakeTheory.RankOne.DerivedGeometry
