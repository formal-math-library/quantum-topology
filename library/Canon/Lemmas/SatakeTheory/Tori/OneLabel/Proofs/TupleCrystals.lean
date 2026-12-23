import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleSections
import Canon.Lemmas.SatakeTheory.Tori.Fibres.GerbeProduct

/-!
# Half-twisted crystals on bundles with a tuple of points

A half-twisted crystal on bundles with a tuple of points is a crystal on the bundles with a root and
the tuple.  If the line of the twist is trivialised, it has a class on the bundles without a root.

## Main definitions

* `SatakeTheory.Tori.tupleCrystal`: the crystal.
* `SatakeTheory.Tori.tupleClass`: the class after untwisting.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry ClassicalLanglands
  LanglandsStatement SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (pullbackClass sheafClass SheafClasses)

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))} {s : ℕ}

/-- The crystal on bundles with a root and a tuple of points beneath a half-twisted one. -/
def tupleCrystal (M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}) _⦋0⦌ :=
  M.1

/-- The class of a half-twisted crystal on bundles with a tuple of points after untwisting. -/
def tupleClass (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
    (M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌) :
    SheafClasses ((bunStack X (hopfGroup k H)).prod (pointsStack X (ULift.{u} (Fin s)))).deRham :=
  pullbackClass (ClassicalPrestack.deRhamMap (prodSection _ t)) (sheafClass M.1)

end SatakeTheory.Tori

end
