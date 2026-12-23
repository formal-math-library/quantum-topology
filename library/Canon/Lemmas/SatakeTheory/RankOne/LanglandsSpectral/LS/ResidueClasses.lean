import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.ResidueDuality

/-!
# Classes of degree two as functionals on horizontal sections

The classes of degree two on two charts, one-forms on the overlap modulo the image of the complex
of the charts, are the forms on the overlap modulo the relations of the charts.  A duality of a
space of sections with such classes makes the classes with coefficients in a module the linear
maps from the sections to the module.

## Main definitions

* `LanglandsSpectral.chartClassesEquiv`: the two descriptions of the classes.

## Main results

* `LanglandsSpectral.range_chartSecond_covariantDerivative`.
-/

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
  SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

section Charts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
  (V : FDComod.{u, u} k H) (U₀ U₁ : (X ⊗ S).left.Opens)

/-- The image of the complex of two charts among the one-forms consists of the relations. -/
theorem range_chartSecond_covariantDerivative :
    LinearMap.range (chartSecond (c.covariantDerivative sA V) U₀ U₁) =
      (c.chartRelations sA V U₀ U₁).map ((formsIso P sA V).hom.hom.app (op (U₀ ⊓ U₁))).hom := by
  rw [map_chartRelations_formsIso, chartSecond, LinearMap.range_coprod, LinearMap.range_neg,
    chartDiff, LinearMap.range_coprod, LinearMap.range_neg, sup_comm]

/-- The classes of degree two on two charts among the one-forms and among the forms. -/
def chartClassesEquiv :
    ((oneForms P sA V).obj.obj (op (U₀ ⊓ U₁)) ⧸
        LinearMap.range (chartSecond (c.covariantDerivative sA V) U₀ U₁)) ≃ₗ[A]
      ((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (U₀ ⊓ U₁)) ⧸
        c.chartRelations sA V U₀ U₁ :=
  (Submodule.Quotient.equiv _ _
    (((sheafToPresheaf _ _).mapIso (formsIso P sA V)).app (op (U₀ ⊓ U₁))).toLinearEquiv
    (range_chartSecond_covariantDerivative c sA V U₀ U₁).symm).symm

end Charts

end SatakeTheory.RankOne.LanglandsSpectral

end
