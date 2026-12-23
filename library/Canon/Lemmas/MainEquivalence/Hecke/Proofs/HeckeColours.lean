import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StableFibres

/-!
# Hecke colours and their maps

The Hecke functors of a reductive group act on half-twisted crystals through Hecke colours: sheaves
on the family of modifications at some points of a curve. A Satake map takes sheaves on the spread
classifying stack to Hecke colours, but there are more maps between Hecke colours. So actions are
stated here for all Hecke colours, on homotopy categories.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main definitions

* `SatakeTheory.MainEquivalence.heckeColours`: Hecke colours with some labels.
* `SatakeTheory.MainEquivalence.IsColourProduct`: two colours that act in turn.
* `SatakeTheory.MainEquivalence.IsHeckeValue`: the values of Hecke colours on half-twisted crystals.
* `SatakeTheory.MainEquivalence.hoHeckeValue`: the functor of homotopy categories.
* `SatakeTheory.MainEquivalence.hoSatake`: the Hecke colours of sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Letters

variable (k H : Type u) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- Hecke colours with `n + 1` labels. -/
abbrev heckeColours (n : ℕ) : SSet.{u + 1} :=
  (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (wholeObj.{u} n)) : SSet.{u + 1})

variable {k H X}

/-- **Convolutions of Hecke colours**: `c''` acts as `c` at the labels `φ` and then `c'` at the
labels `ψ`. -/
def IsColourProduct {n r t : ℕ} (φ : Fin (n + 1) → Fin (t + 1)) (ψ : Fin (r + 1) → Fin (t + 1))
    {K : SSet.{u + 1}} (c : K ⟶ heckeColours k H X n) (c' : K ⟶ heckeColours k H X r)
    (c'' : K ⟶ heckeColours k H X t) : Prop :=
  ∃ (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q)
    (d : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (pairObject n r).points) :
      SSet.{u + 1})), q ∘ leftLabel n r = φ ∧ q ∘ rightLabel n r = ψ ∧
      Carries (automorphicFamily.proj k H X) (LanglandsTheory.keepFirst n r) d c ∧
      Carries (automorphicFamily.proj k H X) (Hom.points (actFirstMap n r)) d c' ∧
      Carries (automorphicFamily.proj k H X)
        (Hom.points (convolveMap n r) ≫ Hom.points (colourDiagonal q hq)) d c''

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ}

/-- **Values of Hecke colours** on half-twisted crystals, as a functor in both variables. -/
def IsHeckeValue (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n : ℕ}
    (a : heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} n))) : Prop :=
  IsAction χ hχ id (fst _ _) (snd _ _ ≫ halfTwistedFst L _ ≫ crystalsToFibre hC (n + 1))
    (a ≫ crystalsToFibre hC (n + 1))

/-- The values of Hecke colours at sheaves are values of colours. -/
theorem IsHeckeValue.isColourValue {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {n : ℕ}
    {a : heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} n))} (ha : IsHeckeValue hC a) :
    IsColourValue hS hC (lift (fst _ _ ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _)
      (snd _ _) ≫ a) := by
  have h := ha.precomp (lift (fst _ (halfTwisted L : SSet.{u + 1}) ≫ fromSpreadSheaves X BG n ≫
    fibreMap S hS.choose _) (snd _ _))
  rw [lift_fst, lift_snd_assoc] at h
  exact (congrArg (IsAction χ hχ _ _ _) (Category.assoc _ _ _).symm).mp h

end Letters

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H)

/-- The triangulated category of Hecke colours. -/
abbrev HoHeckeColours (n : ℕ) : Type (u + 1) :=
  StableHomotopy (isStableCategory_fibre_automorphicFamily (X := X) hG
    (nerveEquiv.symm (wholeObj.{u} n)))

/-- The Hecke colours of sheaves on the spread prestack. -/
abbrev hoSatake (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (n : ℕ) :
    StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n))) ⥤
      HoHeckeColours (X := X) hG n :=
  StableHomotopy.map _ _ (fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _)

/-- The action of Hecke colours with `n + 1` labels, on homotopy categories. -/
abbrev hoHeckeValue {n : ℕ} (a : heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} n))) :
    HoHeckeColours (X := X) hG n ⥤ HoHalfTwisted L ⥤
      HoHalfTwistedProd L (pointsStack X (Labels.{u} n)) :=
  StableHomotopy.map₂ _ _ _ a

end SatakeTheory.MainEquivalence

end
