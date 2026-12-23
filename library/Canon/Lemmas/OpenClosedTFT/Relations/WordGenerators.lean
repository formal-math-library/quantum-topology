/-
The generators of the category of words are planar generators.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.GeneratorData
import Canon.Lemmas.OpenClosedTFT.Relations.Knowledgeable

/-!
# The generators of `2Cob^ext` as planar generators

The disc, the pair of pants, the half disc, the merging strip, the zipper and their reverses have
the data required of planar generators, so that the interval and the circle form a knowledgeable
Frobenius object with these morphisms.

## Main definitions

* `OpenClosedWord.planarGenerators`: the ten generators.
-/

open CategoryTheory OpenClosedTFT

noncomputable section

namespace OpenClosedWord

/-- The ten generators of `2Cob^ext` as planar generators. -/
def planarGenerators : PlanarGenerators where
  mulA := mergeHom
  oneA := halfDiscHom
  comulA := splitHom
  counitA := halfDiscCapHom
  mulC := pantsHom
  oneC := discHom
  comulC := copantsHom
  counitC := capHom
  ι := zipperHom
  ιStar := cozipperHom
  isPlanar_mulA := isPlanar_mergeHom
  isPlanar_oneA := isPlanar_halfDiscHom
  isPlanar_comulA := isPlanar_mergeHom.split
  isPlanar_counitA := isPlanar_halfDiscHom.halfDiscCap
  isPlanar_mulC := isPlanar_pantsHom
  isPlanar_oneC := isPlanar_discHom
  isPlanar_comulC := isPlanar_pantsHom.copants
  isPlanar_counitC := isPlanar_discHom.cap
  isPlanar_ι := isPlanar_zipperHom
  isPlanar_ιStar := isPlanar_zipperHom.cozipper

end OpenClosedWord
