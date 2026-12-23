import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LeftAdjointColours
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PowersOrthogonal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Integrals over a proper curve exist

A sheaf on the product of a base with the de Rham prestack of a proper scheme has an integral, a
universal sheaf on the base.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_prodFst`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral

namespace SatakeTheory.MainEquivalence

/-- **Integrals over a proper scheme exist.** -/
theorem exists_isUniversalArrowTo_prodFst {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] {T : Prestack k}
    (F : sheafColours (prod T (schemeDeRham X))) :
    ∃ (C : _) (η : F ⟶ (colourPullback (prod.fst _ _)).obj C),
      (colourPullback (prod.fst _ _)).IsUniversalArrowTo η := by
  have := quasicategory_dgAlgebra k
  have : (colourPullback (prod.fst T (schemeDeRham X))).IsRightAdjoint :=
    isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
      (isUniversallyLeftAdjointable_prodFst_algebraPoints X T)
  exact ⟨_, _, (Adjunction.ofIsRightAdjoint (colourPullback _)).isUniversalArrowTo_unit _⟩

end SatakeTheory.MainEquivalence

end
