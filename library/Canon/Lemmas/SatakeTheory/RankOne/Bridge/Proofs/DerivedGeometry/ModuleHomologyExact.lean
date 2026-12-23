import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientHomology
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyNerve
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Stable.ExactImage
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Homology of modules is exact on null pushout squares

A null pushout square of modules over a semifree algebra has, up to an isomorphism of cofibre
diagrams, the inclusion and the projection of a quotient by cells as upper and right edge.  So
homology in degree zero is exact at its upper right corner: it is a homological functor.

## Main results

* `DerivedGeometry.moduleHomologyHo R`: homology of degree zero on the homotopy category;
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityFoundations
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open SSet.Truncated (HomotopyCategory)

attribute [local instance 2000] Preorder.smallCategory

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open DerivedGeometry.DGModule (homCycles homCycleOfHom homologyMap cycleHomologyMap)

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
/-- Homology of degree zero, on the homotopy category of modules. -/
noncomputable abbrev moduleHomologyHo :
    hoFunctor.obj (moduleCategory R) ⥤ ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) :=
  homotopyLift (moduleHomology R)

end SatakeTheory.RankOne.DerivedGeometry
