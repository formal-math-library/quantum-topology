import Canon.Lemmas.MainEquivalence.Hecke.Proofs.AloneComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeReadings

/-!
# Representations without a module

Representations of the dual group of `G` act on modules.  They are read at all objects that a
functor carries to chains.  Representations alone stand beside a module that is not there, and are
read with it.

## Main definitions

* `SatakeTheory.MainEquivalence.RepresentationsAlone`: representations alone.
* `SatakeTheory.MainEquivalence.satakeReadings`: the readings.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

variable (hχ S) in
/-- Representations alone, with any number of labels of the module that is not there. -/
abbrev RepresentationsAlone :=
  ColoursAlone (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))

variable (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)

variable (hlift hfac) in
/-- The readings of representations with modules, at objects that a functor carries to chains. -/
abbrev satakeReadings : ImagedReadings hlift hfac
    (indexFunctor (plainProj (satakeFamily.proj hχ S)) ⋙ PlainOperator.toHecke) :=
  (keepsLifts_satakeValues hχ hS hG hL hA).readings
    (.ofFamily (isPullback_globalChains χ hχ) hF hA (globalAutomorphicFamily χ hχ).ι rfl)

end SatakeTheory.MainEquivalence

end
