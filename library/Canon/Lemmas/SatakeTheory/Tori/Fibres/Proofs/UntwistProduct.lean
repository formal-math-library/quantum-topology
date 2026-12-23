import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Untwist
import Canon.Lemmas.SatakeTheory.Tori.Fibres.HalfTwistedProduct

/-!
# Untwisting with a parameter

For a trivialised line on the first factor of a product, the D-modules on the product that are
half-twisted along this factor are all D-modules, by pullback along the section of the gerbe.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1.

## Main results

* `SatakeTheory.Tori.isEquivalence_halfTwistedProd_prodSection`: the equivalence.
-/

noncomputable section

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
  InfinityCat LanglandsTheory

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {L : StackLine W}
  (T : ClassicalPrestack k)

/-- **Untwisting with a parameter**: for a trivialised line, pullback along the section is an
equivalence from the D-modules on the product half-twisted along the first factor to all. -/
theorem isEquivalence_halfTwistedProd_prodSection (e : StackLine.Iso (StackLine.trivial W) L) :
    InfinityCat.IsEquivalence ((halfTwistedProd L T).ι ≫ dmodPullback (prodSection T e)) := by
  have := isIso_halfTwistedProdTo L T
  have := Prestack.quasicategory_qcoh ((squareRootGerbe L).prod T).deRham
  have : Quasicategory (halfTwistedProd L T : SSet.{u + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  rw [dmodPullback_comp_eq, ← reassoc_of% halfTwistedProdTo_ι]
  exact (isEquivalence_of_isIso (halfTwistedProdTo L T)).comp
    (isEquivalence_halfTwisted_sqrtSection (prodTrivialisation T e))

end SatakeTheory.Tori
