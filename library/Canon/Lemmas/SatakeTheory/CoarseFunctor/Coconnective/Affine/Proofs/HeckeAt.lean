import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ChainRoots
import Canon.Lemmas.SatakeTheory.ModuleFibre.CurveFunctors

/-!
# The Hecke stack at constant points

The chains with roots over an operation whose points of the curve are given rational points form a
prestack in groupoids over the bundles with roots.  With one Hecke colour that acts, it is the
Hecke stack at a point, with the first and the last bundle.

## Main definitions

* `SatakeTheory.CoarseFunctor.heckeAt L ρ x`: the chains at the points `x`.
* `SatakeTheory.CoarseFunctor.firstBundle`, `SatakeTheory.CoarseFunctor.lastBundle`.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- Rational points as a point of the tuples. -/
abbrev groundPoint {ι : Type u} (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) :
    (pointsStack X ι).obj :=
  ⟨CommAlgCat.of k k, x⟩

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (L : StackLine (bunStack X G)) (ρ : ModuleOperation.{u + 1})

/-- The tuple of points of the chains with roots. -/
abbrev rootedPoints : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
    (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).toBasedCategory :=
  (forgetCurveRoots L ρ).comp (tupleFunctor X G ρ)

variable (x : ULift.{u} (Fin ρ.tgt.size) → (testScheme (CommAlgCat.of k k) ⟶ X))

/-- **The Hecke stack at constant points**: the chains with roots at these points. -/
abbrev heckeAt : ClassicalPrestack k :=
  sliceTotal (rootedPoints L ρ) (groundPoint x)

/-- The first bundle of a chain at constant points, with its root. -/
abbrev firstBundle : (heckeAt L ρ x).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  (ClassicalPrestack.elementsProj _ _).comp (rootFunctor L (GlobalCut.start ρ))

/-- The last bundle of a chain at constant points, with its root. -/
abbrev lastBundle : (heckeAt L ρ x).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  (ClassicalPrestack.elementsProj _ _).comp (rootFunctor L (finish ρ))

end SatakeTheory.CoarseFunctor

end
