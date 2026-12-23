import Canon.Lemmas.InfinityCat.PresheafElements
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Classes
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.VariablePower

/-!
# The spaces of tuples with a bundle for each class of labels

Over a tuple of moving points with values in an animated algebra `A` the space has a point of `W`
over `A` for each class of linked labels.  For `W = pt/G` these spaces carry the kernels of the
Satake functor; sheaves on them are compared with those on the spaces of bundles on the formal
neighbourhoods of the tuples.

## Main definitions

* `SatakeTheory.classesOver X`: the classes of labels, over the tuples.
* `SatakeTheory.spectralSpace X W`: the spaces.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The tuple of points of a simplex of the tuples over the operations. -/
abbrev tupleNerve : (operationTuples X).left ⟶ nerve (operationTupleFunctor X).Elements :=
  pullback.snd _ _

/-- The classes of linked labels, over the tuples. -/
abbrev classesOver : Over (operationTuples X).left :=
  Over.mk (pullback.fst (tupleNerve X) (nerveMap (PresheafElements.proj (labelClasses X))))

/-- A class of labels of a tuple restricts uniquely along every map to the tuple. -/
theorem isDiscreteRightFibration_classesOver : IsDiscreteRightFibration (classesOver X).hom :=
  isDiscreteRightFibration_pullback_fst
    (isDiscreteRightFibration_nerveMap_proj.{u, u + 1} (labelClasses X)) _

variable (W : Prestack k)

/-- The spaces of tuples with a point of `W` for each class of linked labels. -/
def spectralSpace : Over (operationTuples X).left :=
  Over.mk (variablePower.hom (classesOver X).hom (operationTuples.toAlgebras X) W.proj)

/-- The spaces form a left fibration over the tuples. -/
theorem leftFibrations_spectralSpace : SSet.leftFibrations (spectralSpace X W).hom :=
  variablePower.leftFibrations_hom (isDiscreteRightFibration_classesOver X) W.property

/-- The operation of a point. -/
def spectralSpace.toOperation : (spectralSpace X W).left ⟶ nerve FactorisationOperation.{u + 1} :=
  (spectralSpace X W).hom ≫ (operationTuples X).hom ≫ fst _ _

/-- The algebra of a point. -/
def spectralSpace.toAlgebras : (spectralSpace X W).left ⟶ animatedAlgebras k :=
  (spectralSpace X W).hom ≫ operationTuples.toAlgebras X

/-- The point of `W` at a class of labels. -/
def spectralSpace.value : pullback (spectralSpace X W).hom (classesOver X).hom ⟶ W.points :=
  variablePower.ev (classesOver X).hom (operationTuples.toAlgebras X) W.proj

/-- The point at a class is over the algebra. -/
theorem spectralSpace.value_proj : spectralSpace.value X W ≫ W.proj =
    pullback.fst _ _ ≫ spectralSpace.toAlgebras X W :=
  variablePower.ev_comp

end SatakeTheory
