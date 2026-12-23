import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.ClassicalLanglands.TorusGrassmannian.Points
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroups.Representable

/-!
# The points of the multiplicative and of the general linear group

The multiplicative group has the units of an algebra as points, the general linear group the
invertible matrices.

## Main definitions

* `SatakeTheory.DerivedFoundations.affineGroupFunctorTorusIso`: the multiplicative group.
* `SatakeTheory.DerivedFoundations.affineGroupFunctorGeneralLinearIso`: the general linear group.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace SatakeTheory.DerivedFoundations

variable (k : Type u) [CommRing k]

/-- The units of algebras, as a functor to groups. -/
def unitsFunctor : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of Rˣ
  map f := GrpCat.ofHom (Units.map (f.hom : _ →* _))

/-- **The functor of points of the multiplicative group** takes an algebra to its units. -/
def affineGroupFunctorTorusIso :
    affineGroupFunctor k (AddMonoidAlgebra k ℤ) ≅ unitsFunctor k :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso
    ((MulEquiv.ofBijective _ (HopfAlgebra.charactersEval_bijective k ℤ R)).trans
      (zpowersMulHom Rˣ).symm)) fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)

/-- **The functor of points of the general linear group** takes an algebra to its invertible
matrices. -/
def affineGroupFunctorGeneralLinearIso (n : ℕ) :
    affineGroupFunctor k (Module.GeneralLinearBasis.CoordRing k n) ≅
      Module.GeneralLinearBasis.matrixUnits k n :=
  NatIso.ofComponents
    (fun R => (Module.GeneralLinearBasis.groupPointsEquiv k n R).toGrpIso)
    fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (Matrix.ext fun _ _ => rfl))

end SatakeTheory.DerivedFoundations
