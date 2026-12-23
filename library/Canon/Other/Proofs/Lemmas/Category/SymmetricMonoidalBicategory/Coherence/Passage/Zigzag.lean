import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CancellationZigzag
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Turn
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.UnitInsert

/-!
# A factor passes a zigzag at the head

A factor passes an inserted pair by passing the inserted unit, the 1-morphism and the bracketing,
and a removed pair in the same way. The passage of the zigzag on one factor of a product is the
passage of the inserted pair followed by that of the removed one, along the zigzag at the head.

## Main definitions

* `coevHeadPassage`, `evUnderPassage`: the two passages.

## Main results

* `isNatural_pass_zigzagSnd`: the passage of a zigzag.
-/

namespace Canon.BicatSquare

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {x p q r : M}
  {p' q' r' : M} {i : tensorObj x p ⟶ p'} {j : tensorObj x q ⟶ q'} {k : tensorObj x r ⟶ r'}
  {f f₁ : p ⟶ q} {g g₁ : p' ⟶ q'} {f' : q ⟶ r} {g' : q' ⟶ r'}

/-- Natural passages are natural behind a factor, along invertible 2-cells. -/
theorem IsNatural.passUnderIso {s : BicatSquare i j (tensorHom (𝟙 x) f) g}
    {s₁ : BicatSquare i j (tensorHom (𝟙 x) f₁) g₁} {η : f ≅ f₁} {η' : g ≅ g₁} (y : M)
    (h : IsNatural s s₁ (tensorHom₂ (𝟙 (𝟙 x)) η.hom) η'.hom) :
    IsNatural (BicatSquare.passUnder y s) (BicatSquare.passUnder y s₁)
      (tensorHom₂ (𝟙 (𝟙 x)) (tensorIso (Iso.refl (𝟙 y)) η).hom)
      (tensorIso (Iso.refl (𝟙 y)) η').hom :=
  h.passUnder y

/-- A passage is natural along identities. -/
theorem isNatural_pass_isoRefl (s : BicatSquare i j (tensorHom (𝟙 x) f) g) :
    IsNatural s s (tensorHom₂ (𝟙 (𝟙 x)) (Iso.refl f).hom) (Iso.refl g).hom :=
  isNatural_pass_refl s

/-- A composite of passages behind a factor, with the last end changed. -/
theorem isNatural_passUnder_comp_changeEnds (y : M)
    (s : BicatSquare i j (tensorHom (𝟙 x) f) g) (s' : BicatSquare j k (tensorHom (𝟙 x) f') g')
    {k₁ : tensorObj x (tensorObj y r) ⟶ tensorObj y r'}
    (R : swapHead x y r ≫ tensorHom (𝟙 y) k ≅ k₁) :
    IsNatural (passComp (passUnder y s) (changeEnds (Iso.refl _) R (passUnder y s')))
      (changeEnds (Iso.refl _) R (passUnder y (passComp s s')))
      (tensorHom₂ (𝟙 (𝟙 x)) (compTensorLeft y f f').hom) (compTensorLeft y g g').hom := by
  have h := (isNatural_passUnder_comp y s s').changeEnds (Iso.refl _) R
  rw [← passComp_changeEnds _ (Iso.refl _), changeEnds_refl] at h
  exact h

end Canon.BicatSquare

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- A factor passes an inserted pair and the exchange behind it. -/
abbrev coevHeadPassage {p q : M} (c : unit ⟶ tensorObj p q) (x y z : M) :
    BicatSquare (swapHead x y z)
      (swapHead x p (tensorObj q (tensorObj y z)) ≫ tensorHom (𝟙 p) (swapPair x q y z))
      (tensorHom (𝟙 x) (coevHead c (tensorObj y z))) (coevHead c (tensorObj y (tensorObj x z))) :=
  passComp (unitInsert x y z) (passComp (passFirst c x y z) (pairSecond x y p q z))

/-- A factor passes a removed pair behind another factor. -/
abbrev evUnderPassage (e : tensorObj a b ⟶ unit) (x y z : M) :
    BicatSquare (swapHead x y (tensorObj a (tensorObj b z)) ≫ tensorHom (𝟙 y) (swapPair x a b z))
      (swapHead x y z) (tensorHom (𝟙 x) (tensorHom (𝟙 y) (evHead e z)))
      (tensorHom (𝟙 y) (evHead e (tensorObj x z))) :=
  changeEnds (Iso.refl _) (whiskerLeftIso _ (tensorId y (tensorObj x z)) ≪≫ ρ_ _)
    (passUnder y (passComp (swapPairBack x a b z) (passComp (passMap e x z)
      (Iso.symm (swapUnitSquare x z) :
        BicatSquare (swapHead x unit z) (𝟙 (tensorObj x z))
          (tensorHom (𝟙 x) (leftUnitor z).hom) (leftUnitor (tensorObj x z)).hom))))

set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 400000 in
/-- A factor passes a zigzag at the head. -/
theorem isNatural_pass_zigzagSnd (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) (x z : M) :
    IsNatural (passMap (zigzagSnd e c) x z)
      (passComp (coevHeadPassage c x b z) (evUnderPassage e x b z))
      (tensorHom₂ (𝟙 (𝟙 x)) (zigzagSndHead e c z).symm.hom)
      (zigzagSndHead e c (tensorObj x z)).symm.hom := by
  simp only [zigzagSndHead, pentagonatorSplit, comp₅TensorRight, comp₃TensorRight, comp₃TensorLeft,
    Iso.symm_symm_eq, bicategoricalIsoComp,
    BicategoricalCoherence.iso]
  repeat' first
    | with_reducible first
      | apply isNatural_pass_isoRefl
      | exact isNatural_passMap_comp _ _ _ _
      | exact (isNatural_passMap_comp _ _ _ _).passSymm
      | exact isNatural_pass_leftUnitorInv _ _ _
      | exact isNatural_pass_middleUnit _ _ _
      | exact (isNatural_passFirst_back _ _ _ _).passSymm
      | exact isNatural_passUnder_forward _ _ _ _
      | exact isNatural_pass_pentagonator _ _ _ _ _
      | exact isNatural_swapPair_counit _ _ _ _
      | exact (isNatural_passUnder_id _ _).passSymm
      | exact IsNatural.passUnderIso _ (isNatural_swapPair_unit _ _ _ _)
      | exact (isNatural_passUnder_comp _ _ _).passSymm
      | exact isNatural_passUnder_comp_changeEnds _ _ _ _
      | apply (isNatural_passComp_id _).passSymm
      | apply isNatural_passComp_id
      | apply isNatural_passId_comp
      | apply (isNatural_passId_comp _).passSymm
      | apply isNatural_passComp_assoc
      | apply (isNatural_passComp_assoc _ _ _).passSymm
      | apply IsNatural.passWhiskerLeftIso
      | apply IsNatural.passWhiskerRightIso
      | apply IsNatural.passTransIso
      | apply IsNatural.passSymm

end Canon.SymmetricMonoidalBicategoryData
