/-
The knowledgeable Frobenius object of the category of words.
-/
import Canon.Lemmas.OpenClosedTFT.Relations.Zipper
import Canon.CategoryTheory.Monoidal.Frobenius.Knowledgeable

/-!
# The interval and the circle form a knowledgeable Frobenius object

Morphisms of `2Cob^ext` with the data of the generators make the interval a symmetric and the
circle a commutative Frobenius object, joined by the zipper and the cozipper.

## Main definitions

* `OpenClosedWord.PlanarGenerators.knowledgeable`: the knowledgeable Frobenius object.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT

noncomputable section

namespace OpenClosedWord.PlanarGenerators

variable (G : PlanarGenerators)

/-- The Frobenius structure of the interval. -/
@[instance_reducible]
def frobeniusInterval : FrobeniusObj interval where
  one := G.oneA
  mul := G.mulA
  one_mul := G.one_mulA
  mul_one := G.mul_oneA
  mul_assoc := G.mul_assocA
  counit := G.counitA
  comul := G.comulA
  counit_comul := G.counit_comulA
  comul_counit := G.comul_counitA
  comul_assoc := G.comul_assocA
  mul_comul := G.mul_comulA
  mul_comul' := G.mul_comulA'

/-- The Frobenius structure of the circle. -/
@[instance_reducible]
def frobeniusCircle : FrobeniusObj circle where
  one := G.oneC
  mul := G.mulC
  one_mul := G.one_mulC
  mul_one := G.mul_oneC
  mul_assoc := G.mul_assocC
  counit := G.counitC
  comul := G.comulC
  counit_comul := G.counit_comulC
  comul_counit := G.comul_counitC
  comul_assoc := G.comul_assocC
  mul_comul := G.mul_comulC
  mul_comul' := G.mul_comulC'

/-- **The knowledgeable Frobenius object of `2Cob^ext`**: the interval and the circle, with the
zipper and the cozipper. -/
def knowledgeable : KnowledgeableFrobenius OpenClosedWord :=
  letI := G.frobeniusInterval
  letI := G.frobeniusCircle
  haveI : IsSymmetricFrobeniusObj interval := ⟨G.braiding_mul_counitA⟩
  haveI : IsCommMonObj circle := ⟨G.mul_commC⟩
  haveI : IsKnowledgeable interval circle G.ι G.ιStar :=
    { one_hom := G.one_ι
      mul_hom := G.mul_ι
      knowledge := G.knowledge
      duality := G.duality
      cardy := G.cardy }
  { A := interval, C := circle, ι := G.ι, ιStar := G.ιStar }

end OpenClosedWord.PlanarGenerators
