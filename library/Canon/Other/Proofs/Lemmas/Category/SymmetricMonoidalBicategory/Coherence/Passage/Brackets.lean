import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Conjugate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Basic
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairSquare

/-!
# A factor passes the bracketings of a pair

The squares by which a factor passes the associator of a pair, in the two directions, are inverse:
two passages of the kind, one after the other, are empty along the unit and counit.

## Main definitions

* `swapPairBack`: a factor passes the inverse associator of a pair.

## Main results

* `isNatural_swapPair_unit`, `isNatural_swapPair_counit`: the two passages are inverse.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A factor passes the inverse bracketing of a pair. -/
abbrev swapPairBack (x a b z : M) :
    BicatSquare (swapPair x a b z) (swapHead x (tensorObj a b) z)
      (tensorHom (𝟙 x) (associator a b z).inv) (associator a b (tensorObj x z)).inv :=
  (swapPairSquare x a b z).symm

/-- The passage of a bracketing is the square to a conjugate. -/
theorem swapPairForward_eq_conjForward (x a b z : M) :
    swapPairForward x a b z =
      conjForward (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit.symm
        (blockExchange x a b z) := rfl

/-- The passage of an inverse bracketing is the square from a conjugate. -/
theorem swapPairBack_eq_conjBack (x a b z : M) :
    swapPairBack x a b z =
      conjBack (associator a b (tensorObj x z)).unit.symm (blockExchange x a b z) := by
  ext
  simp only [swapPairBack, swapPairSquare]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  bicategory

/-- The inverse of a bracketing tensored on the left satisfies the triangle identity. -/
theorem isZigzag_tensorLeft_inv (x : M) {a b : M} (e : a ≌ b) :
    IsZigzag (WeakInverse.tensorLeft x (.ofEquivalence e)).counit
      (WeakInverse.tensorLeft x (.ofEquivalence e)).unit.symm := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring x
  have h := IsZigzag.map F (isZigzag_equivalence_inv e)
  rw [leftTensoring_mapId, leftTensoring_mapId] at h
  have e₁ : (WeakInverse.tensorLeft x (.ofEquivalence e)).counit =
      (F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ tensorId x b := by
    ext
    simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    rfl
  have e₂ : (WeakInverse.tensorLeft x (.ofEquivalence e)).unit.symm =
      (F.mapComp e.hom e.inv).symm ≪≫ F.map₂Iso e.unit.symm ≪≫ tensorId x a := by
    ext
    simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    rfl
  rw [e₁, e₂]
  exact h

/-- The passages of a bracketing and of its inverse are empty along the unit. -/
theorem isNatural_swapPair_unit (x a b z : M) :
    IsNatural (passId (swapHead x (tensorObj a b) z))
      (passComp (swapPairForward x a b z) (swapPairBack x a b z))
      (tensorHom₂ (𝟙 (𝟙 x)) (associator a b z).unit.hom)
      (associator a b (tensorObj x z)).unit.hom := by
  rw [swapPairBack_eq_conjBack, swapPairForward_eq_conjForward]
  refine (conjForward_back _ _ _).changeSides ?_ (by simp)
  simp
  erw [← tensor.map₂_comp, ← tensor.map₂_comp]
  simp

/-- The passages of an inverse bracketing and of the bracketing are empty along the counit. -/
theorem isNatural_swapPair_counit (x a b z : M) :
    IsNatural (passComp (swapPairBack x a b z) (swapPairForward x a b z))
      (passId (swapPair x a b z))
      (tensorHom₂ (𝟙 (𝟙 x)) (associator a b z).counit.hom)
      (associator a b (tensorObj x z)).counit.hom := by
  rw [swapPairBack_eq_conjBack, swapPairForward_eq_conjForward]
  refine (conjBack_forward (isZigzag_tensorLeft_inv x (associator a b z))
    (isZigzag_equivalence _) _).changeSides ?_ (by simp)
  simp

end Canon.SymmetricMonoidalBicategoryData
