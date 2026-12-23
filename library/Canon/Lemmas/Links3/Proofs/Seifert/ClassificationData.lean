import Canon.Lemmas.Links3.Proofs.Seifert.SeifertGroup
import Canon.Lemmas.NormalSurfaces.SeifertClass.RelatorsData
import Canon.Lemmas.NormalSurfaces.SeifertClass.SphericalSymbol
import Canon.Published3.Seifert.EulerNumber

/-!
# Orientation characters and Euler numbers in the classification of Seifert manifolds

The proofs that the group of a Seifert manifold determines its invariants use the orientation
character on words in the generators of the base, and a rational number of a symbol.  They are the
official orientation character of the class of the word and the negative of the official Euler
number.

## Main results

* `wordSign_eq`: the orientation character.
* `symbolEuler_eq`: the Euler number.
-/

namespace Published3.Links.SeifertClassificationData

open NormalSurfaces

/-- **The orientation character** of a word is the official one of its class in the orbifold
group. -/
theorem wordSign_eq {ε : Bool} {g r : ℕ} (α : Fin r → ℕ)
    (W : FreeGroup (SeifertClass.Gen ε g r)) :
    SeifertClass.wordSign ε g r W = Seifert.orientationCharacter α
      (SeifertPresentation.orbifoldGroupEquiv ε g α (PresentedGroup.mk _ W)) := by
  rw [SeifertPresentation.orientationCharacter_orbifoldGroupEquiv, SeifertClass.orbifoldSign_mk]

/-- **The Euler number** of a symbol, up to the sign. -/
theorem symbolEuler_eq (I : Manifold3.SeifertSymbol) :
    SeifertClass.symbolEuler I = -Seifert.symbolEulerNumber I :=
  (neg_neg _).symm

end Published3.Links.SeifertClassificationData
