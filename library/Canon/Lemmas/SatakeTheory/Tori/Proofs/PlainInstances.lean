import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.IdentifiesFibre
import Canon.Lemmas.SatakeTheory.Tori.Orbit.PlainFibres
import Canon.Lemmas.SatakeTheory.Tori.Proofs.SpectralIdentifies
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.KeptEdges

/-!
# The fibres of the two families over colours beside a module

Over colours beside a module, where nothing acts on it, the objects of the spectral family and of
the family over the sources of a Satake map are pairs of colours and an object over the module
alone.

See more: Gaitsgory's outline of geometric Langlands for GL(2), section 4.

## Main results

* `SatakeTheory.exists_value_spectralFamily`, `SatakeTheory.exists_value_satakeFamily`: the pairs.
* `SatakeTheory.isCoCartesianEdge_satakeFamily_colours`: the colours of coCartesian edges.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial SSet MonoidalCategory DerivedGeometry
  CartesianMonoidalCategory InfinityCat LanglandsStatement ClassicalLanglands LanglandsTheory

noncomputable section

namespace SatakeTheory

section Spectral

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The objects of the spectral family over colours beside a module are pairs of colours and an
object over the module alone. -/
theorem exists_value_spectralFamily {Y : PlainOperator.{u + 1}} {t : ℕ}
    (f : Y ⟶ PlainOperator.moduleObject t) (hact : ∀ a, HeckeActionOperad.Hom.act f a = none)
    (hlabel : Function.Bijective (HeckeActionOperad.Hom.label f))
    (hc : (pullback.fst (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke) ≫
        spectralFamily.keepColours X W) ≫ representationFamily.proj X W =
      pullback.snd (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke) ≫
        nerveMap PlainOperator.colours) :
    ∃ F : (fibre (pullback.snd (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke))
          (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke))
          (nerveEquiv.symm (PlainOperator.moduleObject t)),
      IsAssociatedFunctor (pullback.snd (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke))
          (nerve.edgeMk f) F ∧
        InfinityCat.IsEquivalence (lift (colourMap hc _) F) :=
  exists_value_of_identifiesFibre f
    (identifiesFibre_spectralFamily X W (PlainOperator.toHecke.map f) rfl hact hlabel) hc

end Spectral

section Satake

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hS hG hL hA

/-- The colours of a coCartesian edge of the family over the sources form a coCartesian edge. -/
theorem isCoCartesianEdge_satakeFamily_colours (e : (satakeFamily hχ S) _⦋1⦌)
    (he : IsCoCartesianEdge (satakeFamily.proj hχ S) e) :
    IsCoCartesianEdge (representationFamily.proj X BG)
      ((pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S).app _ e) :=
  (isCoCartesianEdge_iff_isLocallyCoCartesianEdge
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG) _).2
      (isLocallyCoCartesianEdge_satakeFamily_colour hχ hS hG hL hA e he)

/-- The objects of the family over the sources over colours beside a module are pairs of colours
and an object over the module alone. -/
theorem exists_value_satakeFamily {Y : PlainOperator.{u + 1}} {t : ℕ}
    (f : Y ⟶ PlainOperator.moduleObject t) (hact : ∀ a, HeckeActionOperad.Hom.act f a = none)
    (hlabel : Function.Bijective (HeckeActionOperad.Hom.label f))
    (hc : (pullback.fst (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke) ≫
        pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) ≫
          representationFamily.proj X BG =
      pullback.snd (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke) ≫
        nerveMap PlainOperator.colours) :
    ∃ F : (fibre (pullback.snd (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke))
          (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke))
          (nerveEquiv.symm (PlainOperator.moduleObject t)),
      IsAssociatedFunctor (pullback.snd (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke))
          (nerve.edgeMk f) F ∧
        InfinityCat.IsEquivalence (lift (colourMap hc _) F) :=
  exists_value_of_identifiesFibre (hc := satakeFamily_colours_proj hχ hS) f
    (identifiesFibre_satakeFamily hχ hS hG hL hA
      (identifiesFibre_forgetting hχ hG hL hA (PlainOperator.toHecke.map f) rfl hact hlabel)) hc

end Satake

end SatakeTheory

end
