import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ModuleActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.SpectralActions
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.TrivialColours

/-!
# Invertible sheaves act on modules by equivalences

In the family over the sources of a Satake map, an invertible sheaf on the spread prestack acts by
an equivalence on the modules that have the same labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main result

* `SatakeTheory.Tori.isEquivalence_act_satakeFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack SegalAction
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

open LabelledOperator

namespace Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {Λ : Type u} [AddCommGroup Λ] {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
  {D : ∀ s, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶
    (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})} {n : ℕ}

include hH in
/-- **Invertible sheaves act by equivalences** on the modules over the sources of a Satake map. -/
theorem isEquivalence_act_satakeFamily (h₁ : ActsAtPoints (hχ := hχ) hS hG ψ D)
    (hD : ∀ s, IsEquivalence (D s))
    {hcol : (pullback.fst (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke) ≫
        pullback.snd _ S) ≫ representationFamily.proj X BG =
      plainProj (satakeFamily.proj hχ S) ≫ nerveMap PlainOperator.colours}
    (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X BG)
        (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo (moduleColours hcol))
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (ForgetsColours n))
    {P : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG n ≫ (fibre _ _).ι)
    (ht : ForgetsColours n (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)))
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hO : IsUnit (sheafClass O)) : (act hten (((mapHo P ⋙ fibreToFiber _ _) ⋙
      fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht).obj (hoObj O))).IsEquivalence :=
  CoarseFunctor.isEquivalence_act_satakeFamily hH hS hG hten hP ht
    (carries_colourAction_of_isPair (hS := hS) (leftFibrations_chains hH).1
      (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ) h₁ hD
        (sheafClass_structureSheaf _)) hO

end Tori

end SatakeTheory
