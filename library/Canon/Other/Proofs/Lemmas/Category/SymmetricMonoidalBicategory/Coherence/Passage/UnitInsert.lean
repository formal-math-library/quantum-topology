import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Pairs
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Units
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitInserted
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SquareNatural

/-!
# A factor passes an inserted unit and what is behind it

A factor passes an inserted unit and a further exchange behind it. This undoes the passage of a
removed unit, and so the passage of an inverse left unitor on one factor of a product is determined.

## Main definitions

* `unitInsert`: the passage.

## Main results

* `isNatural_unitSecond_unitInsert`: the two passages cancel.
* `isNatural_pass_leftUnitorInv`: the passage of an inverse left unitor on one factor of a product.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A factor passes an inserted unit and an exchange behind it. -/
abbrev unitInsert (x b z : M) :
    BicatSquare (swapHead x b z) (swapPair x unit b z)
      (tensorHom (𝟙 x) (leftUnitor (tensorObj b z)).inv)
      (leftUnitor (tensorObj b (tensorObj x z))).inv :=
  changeEnds (λ_ _) (Iso.refl _)
    (paste (unitInsertSquare x (tensorObj b z))
      (Iso.symm (leftUnitorNat (swapHead x b z)).mate :
        BicatSquare (swapHead x b z) (tensorHom (𝟙 unit) (swapHead x b z))
          (leftUnitor (tensorObj x (tensorObj b z))).inv
          (leftUnitor (tensorObj b (tensorObj x z))).inv))

/-- A removed unit followed by an inserted one is passed by an empty passage. -/
theorem isNatural_unitSecond_unitInsert (x b z : M) :
    IsNatural (passComp (unitSecond x b z) (unitInsert x b z)) (passId (swapPair x unit b z))
      (tensorHom₂ (𝟙 (𝟙 x)) (leftUnitor (tensorObj b z)).unit.inv)
      (leftUnitor (tensorObj b (tensorObj x z))).unit.inv := by
  have h₁ := (isCompatible_swapUnitSquare_insert x (tensorObj b z)).isNatural_symm
  rw [paste_symm] at h₁
  have h₂ := (isCompatible_leftUnitor_unit (swapHead x b z)).symm.isNatural_symm
  rw [paste_symm] at h₂
  have h := h₁.paste h₂
  rw [comp_paste, show Iso.symm (BicatSquare.id (swapHead x unit (tensorObj b z))) =
      idSides (swapHead x unit (tensorObj b z)) from by ext; simp,
    show Iso.symm (BicatSquare.id (tensorHom (𝟙 (unit : M)) (swapHead x b z))) =
      idSides (tensorHom (𝟙 (unit : M)) (swapHead x b z)) from by ext; simp,
    paste_idSides] at h
  rw [unitSecond, unitInsert, passComp_changeEnds, changeEnds_refl]
  exact h.changeSides (by simp) (by simp)

/-- A factor passes an inverse left unitor on the first factor of a product. -/
theorem isNatural_pass_leftUnitorInv (x b z : M) :
    IsNatural (passMap (leftUnitor b).inv x z)
      (passComp (unitInsert x b z) (swapPairBack x unit b z))
      (tensorHom₂ (𝟙 (𝟙 x)) (leftUnitorInvTensor b z).hom)
      (leftUnitorInvTensor b (tensorObj x z)).hom := by
  simp only [leftUnitorInvTensor, WeakInverse.isoInv]
  repeat' first
    | with_reducible first
      | exact isNatural_passMap_comp _ _ _ _
      | exact isNatural_passMap_id _ _
      | exact isNatural_swapPair_unit _ _ _ _
      | exact (isNatural_pass_leftUnit _ _ _).passSymm
      | exact (isNatural_passComp_id _).passSymm
      | exact isNatural_passComp_id _
      | exact isNatural_passId_comp _
      | exact (isNatural_passId_comp _).passSymm
      | exact isNatural_passComp_assoc _ _ _
      | exact (isNatural_passComp_assoc _ _ _).passSymm
      | apply IsNatural.passWhiskerLeftIso
      | apply IsNatural.passWhiskerRightIso
      | apply IsNatural.passTransIso
    | exact isNatural_passMap (leftUnitor _).counit.hom _ _
    | exact (isNatural_unitSecond_unitInsert _ _ _).passInv (η := (leftUnitor _).unit.symm)
        (η' := (leftUnitor _).unit.symm)

end Canon.SymmetricMonoidalBicategoryData
