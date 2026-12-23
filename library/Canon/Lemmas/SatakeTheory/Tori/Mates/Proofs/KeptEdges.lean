import Canon.Lemmas.SatakeTheory.Tori.Mates.OneColour
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.TrivialColours

/-!
# CoCartesian edges of the two families and one colour

The embeddings of the spectral family and of the family over the sources of a Satake map in the
sections of colours keep coCartesian edges if the universal colours do so for the actions of one
colour at all labels of a module.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.isCoCartesianEdge_map_spectralFamily_of_actOn`,
  `SatakeTheory.Tori.isCoCartesianEdge_map_satakeFamily_of_actOn`: the two families.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory

open LabelledOperator

section Spectral

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **The embedding of the spectral family keeps coCartesian edges** if the universal colours do for
the actions of one colour. -/
theorem isCoCartesianEdge_map_spectralFamily_of_actOn
    (Y : ColourEmbedding (plainProj (spectralFamily.proj X W)) (representationFamily.proj X W)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X W))
    (hact : ∀ m : ℕ, Y.Keeps (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m)) {e}
    (he : IsCoCartesianEdge (plainProj (spectralFamily.proj X W)) e) :
    IsCoCartesianEdge (SectionFamily.proj _ _) (Y.map.app _ e) := by
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have hR := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have hcol := plainPart_colours (spectralFamily.keepColours_proj X W)
  exact Y.isCoCartesianEdge_map hR (Y.isCoCartesianEdge_adjoint_of_actOn
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hQ) hR hcol
    (isCoCartesianEdge_plainPart_colours hQ (isCoCartesianEdge_spectralFamily_keepColours X W))
    (fun f hact hlabel => exists_value_spectralFamily X W f hact hlabel hcol)
    (exists_isEquivalence_lift_representations X W) hact exists_edge_actOn_spectralFamily) he

end Spectral

namespace Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Λ : Type u} [AddCommGroup Λ] {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
  {D : ∀ s, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶
    (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}

include hL hA in
/-- **The embedding of the family of a Satake map keeps coCartesian edges** if the universal colours
do for the actions of one colour. -/
theorem isCoCartesianEdge_map_satakeFamily_of_actOn (h : ActsAtPoints (hχ := hχ) hS hG ψ D)
    (hD : ∀ s, IsEquivalence (D s))
    (Y : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    (hact : ∀ m : ℕ, Y.Keeps (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m)) {e}
    (he : IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e) :
    IsCoCartesianEdge (SectionFamily.proj _ _) (Y.map.app _ e) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hR := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have hcol := plainPart_colours (satakeFamily_colours_proj hχ hS)
  exact Y.isCoCartesianEdge_map hR (Y.isCoCartesianEdge_adjoint_of_actOn
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hQ) hR hcol
    (isCoCartesianEdge_plainPart_colours hQ (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
    (fun f hact hlabel => exists_value_satakeFamily hχ hS hG hL hA f hact hlabel hcol)
    (exists_isEquivalence_lift_representations X BG) hact
    (exists_edge_actOn_satakeFamily (hS := hS) hL hA h hD)) he

end Tori

end SatakeTheory
