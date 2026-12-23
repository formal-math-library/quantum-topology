import Canon.DerivedGeometry.ConnectiveComplexes
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.FreeModels
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModulePowers
import Canon.Lemmas.InfinityCat.CoCartesianTargets
import Canon.Lemmas.InfinityCat.FullSubfamily

/-!
# The tensor product of connective complexes is connective

Over a field a connective complex is quasi-isomorphic to one free on generators of degree at least
zero, so a connective tuple is equivalent to one of those; its transport along a map of pointed
finite sets consists of complexes with generators in degree at least zero.  So the connective
tuples are closed under the ends of coCartesian edges of `Vect`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat Limits

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k]

variable [CharZero k]

/-- The edge of a quasi-isomorphism of semifree modules is invertible. -/
theorem isInvertibleEdge_chainMapEdge {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {P Q : SemifreeModule R.1.obj} {g : P.toDGModule ⟶ Q.toDGModule}
    (hg : DGModule.quasiIsomorphisms R.1.obj g) :
    InfinityCat.IsInvertibleEdge (chainMapEdge (R := R) (DGModule.homCycleOfHom g)) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  exact InfinityCat.isInvertibleEdge_of_edge_eq
    (show ((SSet.Edge.mk' _).map (toModuleCategory R)).edge = _ from toModuleCategory_edge g)
    (InfinityCat.IsInvertibleEdge.map (invertsEdge_of_moduleQuasiIsos (R := R)
      (f := moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g)
      ((moduleQuasiIsos_moduleHom_iff g).2 hg)) (toModuleCategory R))

end SatakeTheory.RankOne.DerivedGeometry
