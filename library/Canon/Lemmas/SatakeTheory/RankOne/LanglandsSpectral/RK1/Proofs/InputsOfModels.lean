import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.LocalSystemsModel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PoincareOfModel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.SplitLocalSystemsPerfect
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.JacobianBundle

/-!
# Multiplicative bundles from bundles on the Jacobian

A multiplicative bundle on a prestack times the de Rham stack of the Jacobian gives one on the
prestack times the de Rham Picard prestack, with the same restriction to the curve.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.exists_multiplicativeBundle_restricting`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Simplicial
  Opposite DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
open DGQuotient SquareZeroIdeals MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open ClassicalLanglands SatakeTheory.RankOne.LanglandsStatement.RankOne
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

open scoped MonObj in
/-- **A bundle restricting to a given one from one on the Jacobian**: a line bundle on
`S × J_dR`, multiplicative for the addition of the Jacobian and restricting to `c` along the map
of the curve, gives a multiplicative bundle on `S × Pic_dR` restricting to `c`. -/
theorem exists_multiplicativeBundle_restricting {S : Prestack k}
    {J : Over (Spec (CommRingCat.of k))}
    (C : ClassicalLanglands.Picard.TwoChartCover X.hom)
    {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
    (r : (picardDegreeFunctor x 0).RepresentableBy J)
    {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hf : HasPointValues f)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) {c : Prestack.SheafClasses (Prestack.prod S (schemeDeRham X))}
    {T : (Prestack.QCoh (Prestack.prod S (schemeDeRham J)) : SSet.{u + 1}) _⦋0⦌}
    (hT : Prestack.IsLineBundle _ T)
    (hTm : letI := jacobianGrpObj C x r
      pullbackClass (Prestack.prod.map (𝟙 S)
          (ClassicalPrestack.deRhamMap (schemePrestackMap μ[J]) :
            (schemePrestack (J ⊗ J)).deRham ⟶ schemeDeRham J)) (sheafClass T) =
        pullbackClass (Prestack.prod.map (𝟙 S)
            (ClassicalPrestack.deRhamMap (schemePrestackMap (fst J J)) :
              (schemePrestack (J ⊗ J)).deRham ⟶ schemeDeRham J)) (sheafClass T) *
          pullbackClass (Prestack.prod.map (𝟙 S)
            (ClassicalPrestack.deRhamMap (schemePrestackMap (snd J J)) :
              (schemePrestack (J ⊗ J)).deRham ⟶ schemeDeRham J)) (sheafClass T))
    (hc : pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (schemePrestackMap
        (Autoduality.curveMap r)) : schemeDeRham X ⟶ schemeDeRham J)) (sheafClass T) = c) :
    ∃ R, Prestack.IsLineBundle _ R ∧ IsMultiplicativeBundle m R ∧
      pullbackClass (Y := Prestack.prod S (schemeDeRham X)) (Prestack.prod.map (𝟙 S)
        (ClassicalPrestack.deRhamMap f : schemeDeRham X ⟶ _)) (sheafClass R) = c :=
  have ⟨R, hR, hRm, hRa⟩ := exists_multiplicativeBundle_of_jacobian C r hm hT hTm
  ⟨R, hR, hRm, (hRa f hf).trans hc⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
