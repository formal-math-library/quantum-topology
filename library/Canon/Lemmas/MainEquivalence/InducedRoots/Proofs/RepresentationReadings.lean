import Canon.Lemmas.MainEquivalence.Families.Proofs.ColourReadings
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RepresentationsAlone

/-!
# Readings of representations at colours

At a colour the readings of representations with a module depend only on the representations.

## Main results

* `SatakeTheory.MainEquivalence.isIso_read_satakeReadings`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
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

/-- **At colours the readings depend only on the representations.** -/
theorem isIso_read_satakeReadings {ρ : HeckeOperation.{u}} {Y : RootTuple ρ}
    (hY : ∀ s, ∃ a, HeckeActionOperad.algebraEmbedding.toFun Y.tuple.whole a = Y.tuple.position s)
    {x y : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory} {e : x ⟶ y}
    (he : IsIso ((mapHo (pullback.fst _ _ ≫
      pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S)).map e)) (h₁ h₂)
    (h : (indexFunctor (plainProj (satakeFamily.proj hχ S)) ⋙ PlainOperator.toHecke).IsHomLift
      ((RootTuple.operator ρ).map (𝟙 Y)) e) :
    IsIso (((satakeReadings hS hG hL hA hlift hfac hF).read ρ).map
      (⟨𝟙 Y, e, h⟩ : (⟨Y, x, h₁⟩ : BaseChange _ _) ⟶ ⟨Y, y, h₂⟩)) := by
  have w : satakeValues hχ S ⋙ mapHo (globalAutomorphicFamily.keepColours χ hχ) =
      mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) ⋙
        mapHo S :=
    (mapHo_comp _ _).symm.trans ((congrArg mapHo ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      pullback.condition).trans (Category.assoc _ _ _).symm))).trans (mapHo_comp _ _))
  exact isIso_read_of_isIso_keepColours hF hL hA hY
    ((NatIso.isIso_map_iff (eqToIso w) e).2 (Functor.map_isIso (mapHo S) _)) _ _ _

end SatakeTheory.MainEquivalence

end
