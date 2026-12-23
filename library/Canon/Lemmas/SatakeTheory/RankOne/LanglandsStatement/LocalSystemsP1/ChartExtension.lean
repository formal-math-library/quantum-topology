import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.ProductUniversal
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartConnection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.GluedMap

/-!
# The family of local systems of the universal connection

Let `F` be a functor of points with a natural unit on reduced algebras, whose de Rham prestack is
the extension of a diagram of points over discrete algebras.  The universal connection extends
from the points of `[g/G]` to the stack quotient and, transposed, gives a family of local systems
on `F` parametrised by it.  Along the origin this family is trivial, as it is so on the points of
the classifying prestack.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry InfinityCat
open Simplicial Opposite SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.mappingFibration

open _root_.InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W T T' : Over S}

/-- The adjunct of a map restricted in the source is the restricted adjunct. -/
theorem uncurry_comp_left (g : T' ⟶ T) (f : T ⟶ mappingFibration N W) :
    (uncurry (g ≫ f)).left = pairsMap g.left (Over.w g) N.hom ≫ (uncurry f).left := by
  rw [← constTriple_adjunctMap, ← constTriple_adjunctMap, adjunctMap_comp, ← Category.assoc,
    constTriple_naturality, Category.assoc]

end SatakeTheory.RankOne.InfinityCat.mappingFibration
