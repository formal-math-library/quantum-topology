import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ColourIntegrals

/-!
# Integrals of the Hecke functors of one representation

A representation of the dual group acts on half-twisted crystals on the stack of bundles at a moving
point of the curve.  We name the integrals over the curve of the products of these values with
crystals on the curve, for a given representation.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main definition

* `SatakeTheory.MainEquivalence.IsColourIntegralOf`: the integrals for one representation.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial ClassicalLanglands SSet InfinityCat MonoidalCategory
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh SheafClasses exists_sheafClass_eq isStableCategory_qcoh
  pullbackClass sheafClass)
open SatakeTheory.Tori (entryValue)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}

/-- **The integrals of the Hecke functors of a representation**: `T'` is the integral over the curve
of the product of a crystal on the curve with the value at `T` of `V` at a moving point. -/
def IsColourIntegralOf (η : classifyingPoints k Hd ⟶ BG.obj)
    (a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (V : FDComod.{u, u} k Hd) (T T' : HoHalfTwisted L) : Prop :=
  ∃ (y : SheafClasses BG) (N : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
    (ζ : ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwistedProd L _) a).obj (hoObj O)).obj T ⟶
      (hoHalfTwistedFst L (pointsStack X (Labels.{u} 0))).obj T'),
    IsRepresentationClass η (degreeZero V) y ∧ sheafClass O = pullbackClass (spreadProj X BG _)
      (sheafClass N) * pullbackClass (entryValue X BG ⟨0⟩) y ∧
        (hoHalfTwistedFst L _).IsUniversalArrowTo ζ

/-- They are integrals of Hecke functors. -/
theorem IsColourIntegralOf.isColourIntegral {η : classifyingPoints k Hd ⟶ BG.obj}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    {V : FDComod.{u, u} k Hd} {T T' : HoHalfTwisted L} (h : IsColourIntegralOf η a V T T') :
    IsColourIntegral η a T T' := by
  obtain ⟨y, N, O, ζ, hy, hO, hζ⟩ := h
  obtain ⟨O₁, hO₁⟩ := exists_sheafClass_eq (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) y)
  exact ⟨⟨O₁, V, y, hy, hO₁⟩, N, O, ζ, by rw [hO, hO₁], hζ⟩

end SatakeTheory.MainEquivalence

end
