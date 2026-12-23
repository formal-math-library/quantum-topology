import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ComparedValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SplitSpaces
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemWords

/-!
# Values of the dual labels beside other values

Words with values on local systems with points also have the values of their dual labels as values
on sheaves on local systems.

## Main definition

* `SatakeTheory.MainEquivalence.dualOthers`: these values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory.CoarseFunctor
open MainEquivalence (LabelWord)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  (V' : 𝒱ᵒᵖ ⥤ sheafColours B) [V'.Monoidal] (L : 𝒱) {𝒞 : Type*} [Category* 𝒞] {W' : 𝒞 ⥤ 𝒞}
  {K : ∀ a : LabelWord x 𝒱, 𝒞 ⥤ sheafColours ((systemSpaces X B).space (a.length + 1))}
  {g : ∀ {a b : LabelWord x 𝒱} (i : a.Hom b),
    K b ⋙ colourPullback ((systemSpaces X B).relabel i.labelMap) ⟶ K a}
  {t : ∀ a : LabelWord x 𝒱, K ((LabelWord.mul L).obj a) ⟶ W' ⋙ K a}

/-- **The values of the dual labels** for words with other values on local systems with points. -/
def dualOthers : ((splitSystems X B).wordValues K g t).Others
    (tensorLeft ((colourPullback (evaluationAt x B)).obj (V'.obj (op L)))) (localSystems X B) where
  value := (LabelWord.systemValues x V' L).value
  valueMap := (LabelWord.systemValues x V' L).valueMap
  stepValue := (LabelWord.systemValues x V' L).stepValue

theorem dualOthers_toWordValues :
    (dualOthers (K := K) (g := g) (t := t) V' L).toWordValues = LabelWord.systemValues x V' L :=
  rfl

end SatakeTheory.MainEquivalence

end
