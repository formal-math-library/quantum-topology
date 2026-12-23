import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourActs
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ColourPoints

/-!
# The Hecke colour of a sheaf near tuples of points

A sheaf on the space of tuples of points of a curve and a local system near them is an object of the
spectral family.  A Satake map takes it to a section of modules on the chains of a Hecke colour.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main result

* `SatakeTheory.MainEquivalence.exists_section_of_sheaf`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial SSet InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The section of a sheaf near tuples of points.** -/
theorem exists_section_of_sheaf (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) {n : ℕ}
    (Q : sheafColours (spreadPrestack X BG (Labels.{u} n))) :
    ∃ (W : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌)
      (_ : (toSheafColours _).obj (hoObj W) ≅ Q)
      (v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k)
      (hv₀ : IsCorrespondenceSection
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (colourChain.{u} n) v₀),
      (S.app _ ((fromSpreadSheaves X BG n).app _ W).1).1 = ⟨_, v₀, hv₀⟩ := by
  have : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor _)
  let W := ((toSheafColours (spreadPrestack X BG (Labels.{u} n))).objPreimage Q).as.as
  obtain ⟨v₀, hv₀, h⟩ := exists_colourSection hS ((fromSpreadSheaves X BG n).app _ W)
  exact ⟨W, (toSheafColours _).objObjPreimageIso Q, v₀, hv₀, h⟩

end SatakeTheory.MainEquivalence

end
