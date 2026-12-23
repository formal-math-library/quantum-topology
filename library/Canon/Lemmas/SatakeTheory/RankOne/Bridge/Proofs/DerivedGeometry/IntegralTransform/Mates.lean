import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ExistenceOfAdjunction
import Canon.Lemmas.DerivedGeometry.IntegralTransform.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSections
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# The mates of an integral transform

For `f : X ⟶ V` and `g : U ⟶ V` write `B`, `C` and `T` for the sheaves on `X`, on the path
replacement of `g` and on the fibre product, and `p₁`, `p₂` for the pullbacks to `T`.  From base
change for `g` along `f`, and for `f` along the projection of the path replacement, the strict
square over `V` has invertible exchange maps on homotopy categories; with the projection formula
this gives `x ⊗ f^* g_* w ≅ p₁_* (p₁ x ⊗ p₂ w)` and `g^* f_* w ⊗ c ≅ p₂_* (p₁ w ⊗ p₂ c)`
(Ben-Zvi, Francis and Nadler, proof of Theorem 4.7).
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open CategoryTheory.Functor.OplaxMonoidal (δ)

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Pullback of sheaves, as a symmetric monoidal functor. -/
theorem isSymmetricMonoidalFunctor_pullback {X Y : Prestack k} (f : X ⟶ Y) :
    SymmetricMonoidalInfinityCategory.IsSymmetricMonoidalFunctor (qcohMonoidal hq Y)
      (qcohMonoidal hq X) (pullback f) :=
  isSymMonFunctor_pullback hq f

/-- The functor of homotopy categories of colours of pullback of sheaves. -/
noncomputable abbrev colourPullback {X Y : Prestack k} (f : X ⟶ Y) :=
  colourMap (isSymmetricMonoidalFunctor_pullback hq f)

end SatakeTheory.RankOne.DerivedGeometry.Prestack
