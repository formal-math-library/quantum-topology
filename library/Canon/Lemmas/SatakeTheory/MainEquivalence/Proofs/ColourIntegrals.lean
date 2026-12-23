import Canon.Lemmas.CategoryTheory.UniversalArrowActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourIntegral

/-!
# Integrals of values of colours on a crystal

A half-twisted crystal `T` is the integral of the value of a colour on `F` over the tuples of points
if there is a universal arrow from this value to the pullback of `T`.

## Main definition

* `SatakeTheory.MainEquivalence.IsColourIntegral`

## Main result

* `SatakeTheory.MainEquivalence.IsColourIntegral.nonempty_iso`: uniqueness.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory ClassicalLanglands LanglandsStatement SSet
  SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {L : StackLine (bunStack X (hopfGroup k H))} {BG : DerivedGeometry.Prestack k} {m : ℕ}

/-- The half-twisted crystal `T` is the integral of the value of the colour `O` on `F` over the
tuples of points. -/
def IsColourIntegral (b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m)))
    (O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
    (F T : HoHalfTwisted L) : Prop :=
  ∃ ξ : ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b).obj (hoObj O)).obj F ⟶
        (hoHalfTwistedFst L (pointsStack X (Labels.{u} m))).obj T,
    (hoHalfTwistedFst L _).IsUniversalArrowTo ξ

/-- Integrals of values of colours are unique up to isomorphism. -/
theorem IsColourIntegral.nonempty_iso {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) :
      SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels m))}
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {F T T' : HoHalfTwisted L} (h : IsColourIntegral b O F T) (h' : IsColourIntegral b O F T') :
    Nonempty (T ≅ T') := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact ⟨(h.exists_iso h').choose⟩

end SatakeTheory.MainEquivalence
