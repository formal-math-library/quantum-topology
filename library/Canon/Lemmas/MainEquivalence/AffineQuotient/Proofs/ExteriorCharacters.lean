import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationSections
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorClasses

/-!
# Exterior products of characters

The exterior product of two characters is a character of the product of the groups, and its sheaf
on the product of the classifying stacks is the exterior product of the sheaves.

## Main results

* `MainEquivalence.exteriorCharacterIso`: exterior products of characters.
* `MainEquivalence.isRepresentationClass_exteriorCharacter`: their sheaves.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

/-- **Exterior products of characters** are characters. -/
def exteriorCharacterIso {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing L] [HopfAlgebra k L] {a : H} (ha : IsGroupLikeElem k a) {b : L}
    (hb : IsGroupLikeElem k b) (hab : IsGroupLikeElem k (a ⊗ₜ[k] b)) :
    FDComod.externalTensor (characterComodule a ha) (characterComodule b hb) ≅
      characterComodule (a ⊗ₜ[k] b) hab :=
  FDComod.isoOfLinearEquiv (TensorProduct.lid k k) (TensorProduct.ext' fun x y => by
    change (x * y) ⊗ₜ[k] (a ⊗ₜ[k] b) = _
    symm
    change (TensorProduct.lid k k).toLinearMap.rTensor _ (FDComod.mulTensor k k k _
      ((x ⊗ₜ (a ⊗ₜ 1)) ⊗ₜ (y ⊗ₜ (1 ⊗ₜ b)))) = _
    rw [FDComod.mulTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl)

variable {k : Type u} [Field k] [CharZero k] {H L : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing L] [HopfAlgebra k L] {BG BL : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηL : classifyingPoints k L ⟶ BL.obj}

/-- **Exterior products of characters** have exterior products of classes. -/
theorem isRepresentationClass_exteriorCharacter [Algebra.FiniteType k H] [Algebra.FiniteType k L]
    (hη : IsClassifyingStack k H η) (hηL : IsClassifyingStack k L ηL) {a : H}
    (ha : IsGroupLikeElem k a) {b : L} (hb : IsGroupLikeElem k b)
    (hab : IsGroupLikeElem k (a ⊗ₜ[k] b)) {c : SheafClasses BG}
    (hc : IsRepresentationClass η (degreeZero (characterComodule a ha)) c) {d : SheafClasses BL}
    (hd : IsRepresentationClass ηL (degreeZero (characterComodule b hb)) d) :
    IsRepresentationClass (productClassifyingMap η ηL)
      (degreeZero (characterComodule (a ⊗ₜ[k] b) hab))
      (pullbackClass (prod.fst BG BL) c * pullbackClass (prod.snd BG BL) d) := by
  have : Algebra.FiniteType k (H ⊗[k] L) := .trans (S := H) inferInstance inferInstance
  exact isRepresentationClass_of_iso (isClassifyingStack_productClassifyingMap hη hηL)
    ((toComod k _).mapIso (exteriorCharacterIso ha hb hab))
      (isRepresentationClass_externalTensor hη hηL hc hd)

end MainEquivalence
