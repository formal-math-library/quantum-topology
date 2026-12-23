import Canon.DerivedGeometry.AffineLinePrestack
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.DerivedGeometry.Covectors.Basic
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates

/-!
# Nilpotent covectors of the stack of bundles

A covector of the stack of bundles is a Higgs field.  It is nilpotent if it vanishes on the
deformations of a reduction of the bundle to a parabolic subgroup, and irregular if this can be a
larger subgroup than a Borel subgroup.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.Covector.VanishesAlong`
* `DerivedGeometry.ClassicalPrestack.Covector.IsDifferentialAlong`
* `SatakeTheory.MainEquivalence.IsNilpotent`, `SatakeTheory.MainEquivalence.IsIrregular`

See more: Ginzburg, *The global nilpotent variety is Lagrangian*, Section 2.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k} {x : X.obj} (ξ : Covector x)
  (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)

namespace Covector

/-- A covector vanishes along a map of prestacks if it vanishes on the tangent vectors that come
from some point over its point. -/
def VanishesAlong : Prop :=
  ∃ (z : Y.obj) (m : F.obj z ⟶ x), IsIso m ∧ ∀ ⦃w : Y.obj⦄ (g : w ⟶ z)
    (D : tangentVectors (X.p.map (F.map g ≫ m)).hom), ξ.toFun (F.map g ≫ m) D = 0

/-- A covector is the differential of a function on the source of a map of prestacks, at some point
over its point. -/
def IsDifferentialAlong (χ : Y.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory) : Prop :=
  ∃ (z : Y.obj) (m : F.obj z ⟶ x), IsIso m ∧ ∀ ⦃w : Y.obj⦄ (g : w ⟶ z)
    (D : tangentVectors (X.p.map (F.map g ≫ m)).hom), ξ.toFun (F.map g ≫ m) D =
      D.1 ((eqToHom ((χ.w_obj w).trans (F.w_obj w).symm)).hom (affineLine.coord k (χ.obj w)))

end Covector

end DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.ClassicalPrestack Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {L : StackLine (bunStack X (hopfGroup k H))} {x : (squareRootGerbe L).obj} (ξ : Covector x)

/-- A covector vanishes on the deformations of a reduction of its bundle to a subgroup. -/
def VanishesOnReduction {H' : Type u} [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') : Prop :=
  ξ.VanishesAlong (fiberProductSnd (bunHopfMap X π) (squareRootGerbeProj L))

/-- A covector of the stack of bundles is nilpotent if it vanishes on the deformations of a
reduction to a parabolic subgroup. -/
def IsNilpotent : Prop :=
  ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H'),
    IsParabolic π ∧ VanishesOnReduction ξ π

/-- A nilpotent covector of the stack of bundles is irregular if the parabolic subgroup can be
chosen larger than a Borel subgroup. -/
def IsIrregular : Prop :=
  ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H'),
    IsParabolic π ∧ ¬ Group.IsSolvable (Points k H' k) ∧ VanishesOnReduction ξ π

end SatakeTheory.MainEquivalence

end
