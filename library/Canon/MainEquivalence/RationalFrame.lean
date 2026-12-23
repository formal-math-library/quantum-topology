import Canon.ClassicalLanglands.BunStack
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Residue

/-!
# Rational functions on a curve and rational frames

Let `X` be a smooth projective curve over an algebraically closed field. Rational functions have
places at the rational points, and expansions there in powers of a uniformiser. A rational frame of
a bundle is a section over the generic point.

## Main definitions

* `ClassicalLanglands.FunctionField`: the field of rational functions.
* `ClassicalLanglands.FunctionField.place`: the place of a rational point.
* `ClassicalLanglands.FunctionField.expansion`: expansions in powers of a uniformiser.
* `ClassicalLanglands.RationalFrame`: sections of a bundle over the generic point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
  CurveField Opposite
open LanglandsStatement (hopfGroup)
open scoped LaurentSeries

namespace ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

/-- The field of rational functions of a smooth projective curve. -/
def FunctionField : Type u :=
  haveI := CurveBridge.isIntegral X.hom
  X.left.functionField

/-- The generic point of a curve. -/
def genericOver : Over (Spec (CommRingCat.of k)) :=
  haveI := CurveBridge.isIntegral X.hom
  Over.mk (X.left.fromSpecStalk (genericPoint X.left) ≫ X.hom)

/-- The map of the generic point to the curve. -/
def genericMap : genericOver X ⟶ X :=
  haveI := CurveBridge.isIntegral X.hom
  Over.homMk (X.left.fromSpecStalk (genericPoint X.left))

namespace FunctionField

instance : Field (FunctionField X) :=
  haveI := CurveBridge.isIntegral X.hom
  inferInstanceAs (Field X.left.functionField)

instance : Algebra k (FunctionField X) :=
  haveI := CurveBridge.isIntegral X.hom
  functionFieldAlgebra X.hom

variable [IsAlgClosed k]

instance : IsCurveField k (FunctionField X) :=
  haveI := CurveBridge.isIntegral X.hom
  CurveBridge.isCurveField X.hom

variable {X} (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- The place of a rational point. -/
def place : Place k (FunctionField X) :=
  haveI := CurveBridge.isIntegral X.hom
  CurveBridge.toPlace X.hom ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩

variable {x}

/-- A germ at a rational point as a rational function. -/
def ofGerm : X.left.presheaf.stalk (ratPointImage x) →+* FunctionField X :=
  haveI := CurveBridge.isIntegral X.hom
  algebraMap _ X.left.functionField

/-- The expansions of rational functions in powers of a uniformiser. -/
def expansion {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) :
    FunctionField X →ₐ[k] k⸨X⸩ :=
  haveI := CurveBridge.isIntegral X.hom
  haveI := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  { ht.laurentExpansion with
    commutes' c := ((SatakeTheory.CoarseFunctor.isExpansion_laurentExpansion ht).2.1 c).trans
      (HahnSeries.ofPowerSeries_C c).symm }

end FunctionField

/-- A rational frame of a bundle on a curve: a section over the generic point. -/
structure RationalFrame {H : Type u} [CommRing H] [HopfAlgebra k H]
    (E : BunPoint X (hopfGroup k H)) where
  /-- The section. -/
  hom : genericOver X ⊗ (algSpec (.of k)).obj (op E.algebra) ⟶ E.torsor.tot
  hom_proj : hom ≫ E.torsor.proj = genericMap X ▷ _

end ClassicalLanglands

end
