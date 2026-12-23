import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartGluing
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystemUnique

/-!
# The map from the self-intersection of the origin to glued local systems

Let a scheme be covered by two opens and let `c` be a family of local systems on their
intersection, parametrised by a prestack `Q`, that is trivial along `z : Z ⟶ Q`.  A trivial local
system on the whole scheme restricts to the two opens, and the triviality moves the paths of the
self-intersection of `z` to paths on the intersection, constant on the diagonal.  By gluing this is
a map from the self-intersection to the local systems, under which the diagonal is a trivial local
system.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

variable {S : SSet.{u}}

/-- The adjunct of a map restricted along `j` is the restricted adjunct. -/
theorem mappingFibration.uncurry_precomp_left {N N' W T : Over S} (j : N' ⟶ N)
    (f : T ⟶ mappingFibration N W) :
    (mappingFibration.uncurry (f ≫ mappingFibration.precomp j W)).left =
    mappingFibration.pairsEnd j T ≫ (mappingFibration.uncurry f).left := by
  rw [← mappingFibration.constTriple_adjunctMap, ← mappingFibration.constTriple_adjunctMap,
    mappingFibration.adjunctMap_precomp, ← Category.assoc,
    mappingFibration.constTriple_endMap, Category.assoc]

end SatakeTheory.RankOne.InfinityCat
