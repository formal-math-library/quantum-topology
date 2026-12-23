import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Passage
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Zigzag

/-!
# A factor passes a cusp

The passages of an inserted and of a removed pair are the slides past them. With the braid relation
for the exchange within the pair they compose to the passage of the zigzag at the head, and this is
empty along the cusp.

## Main results

* `coevHeadPassage_eq`, `evPassage_eq`: the passages are the slides.
* `isNatural_pass_cuspSndHead`: the passage of a cusp on the second letter of a pair.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The passage of an inserted pair is the slide past it and its interchange. -/
theorem coevHeadPassage_eq {p q : M} (c : unit ⟶ tensorObj p q) (x y z : M) :
    coevHeadPassage c x y z =
      changeEnds (Iso.refl _) (exchangeRegroup x p _ _)
        (Iso.symm (coevPassAbove c x (swapHead x y z)) :
          BicatSquare (swapHead x y z)
            (swapPair x p q (tensorObj y z) ≫ tensorHom (𝟙 p) (tensorHom (𝟙 q) (swapHead x y z)))
            (tensorHom (𝟙 x) (coevHead c (tensorObj y z)))
            (coevHead c (tensorObj y (tensorObj x z)))) := by
  have e : passFirst c x y z = changeEnds (Iso.refl _) (Iso.refl _) (passFirst c x y z) :=
    (changeEnds_refl _).symm
  simp only [coevHeadPassage, unitInsert, pairSecond]
  rw [e, passComp_changeEnds, passComp_changeEnds]
  simp only [passFirst, passComp, comp_changeSides_right, changeSides_changeSides, ← comp_paste]
  simp only [coevPassAbove, coevHeadPass, coevHeadSlide_eq, coevHeadNat_eq_layers, slideLayers,
    pairInsertSquare_eq]
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  generalize unitInsertSquare x (tensorObj y z) = U, swapPairForward x p q (tensorObj y z) = F
  simp [coevPassSquare, swapElbowSquare]

/-- A factor passes a removed pair by the slide past it. -/
theorem evPassage_eq {a b : M} (e : tensorObj a b ⟶ unit) (x z : M) :
    passComp (swapPairBack x a b z) (passComp (passMap e x z)
      (Iso.symm (swapUnitSquare x z) :
        BicatSquare (swapHead x unit z) (𝟙 (tensorObj x z))
          (tensorHom (𝟙 x) (leftUnitor z).hom) (leftUnitor (tensorObj x z)).hom)) =
      (ρ_ _ ≪≫ (evHeadSlide e x z).symm ≪≫ (α_ _ _ _).symm :
        BicatSquare (swapPair x a b z) (𝟙 (tensorObj x z)) (tensorHom (𝟙 x) (evHead e z))
          (evHead e (tensorObj x z))) := by
  rw [evHeadSlide_eq]
  simp only [passComp, comp_changeSides_right, changeSides_changeSides]
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp

/-- The turn of an inserted pair by the square of the exchange on the associators. -/
theorem coevHeadTurn_eq {a b : M} (c : unit ⟶ tensorObj a b) (w : M) :
    coevHeadTurn c w =
      α_ _ _ _ ≪≫ whiskerLeftIso (leftUnitor w).inv (α_ _ _ _ ≪≫
        whiskerLeftIso (tensorHom c (𝟙 w)) (exchangeSquare a b w).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (compTensorRight c (braiding a b) w) (associator b a w).hom) := by
  ext
  simp only [coevHeadTurn, exchangeSquare]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  bicategory

/-- A factor passes the turn of an inserted pair. -/
theorem isNatural_coevHeadPassage_turn {a b : M} (c : unit ⟶ tensorObj a b) (x y z : M) :
    IsNatural (passComp (coevHeadPassage c x y z) (pairExchangeHead x a b y z))
      (coevHeadPassage (c ≫ braiding a b) x y z)
      (tensorHom₂ (𝟙 (𝟙 x)) (coevHeadTurn c (tensorObj y z)).hom)
      (coevHeadTurn c (tensorObj y (tensorObj x z))).hom := by
  rw [coevHeadTurn_eq, coevHeadTurn_eq]
  repeat' with_reducible first
    | exact isNatural_passFirst_comp _ _ _ _ _
    | exact (isNatural_passFirst_pairSecond _ _ _ _ _).passSymm
    | apply isNatural_passComp_assoc
    | apply (isNatural_passComp_assoc _ _ _).passSymm
    | apply IsNatural.passWhiskerLeftIso
    | apply IsNatural.passWhiskerRightIso
    | apply IsNatural.passTransIso

/-- A factor passes the cusp at the head. -/
theorem isNatural_pass_cuspSndHead {a b : M} {e : tensorObj a b ⟶ unit}
    {c : unit ⟶ tensorObj a b} (φ : zigzagSnd e (c ≫ braiding a b) ≅ 𝟙 b) (x z : M) :
    IsNatural
      (passComp (coevHeadPassage c x b z)
        (passComp (pairExchangeHead x a b b z) (evUnderPassage e x b z)))
      (passId (swapHead x b z))
      (tensorHom₂ (𝟙 (𝟙 x)) (cuspSndHead φ z).hom) (cuspSndHead φ (tensorObj x z)).hom := by
  simp only [cuspSndHead]
  repeat' first
    | with_reducible first
      | exact isNatural_coevHeadPassage_turn _ _ _ _
      | exact isNatural_passMap_id _ _
      | apply (isNatural_passComp_assoc _ _ _).passSymm
      | apply IsNatural.passWhiskerRightIso
      | apply IsNatural.passTransIso
    | exact isNatural_passMap φ.hom x z
    | exact (isNatural_pass_zigzagSnd e (c ≫ braiding a b) x z).passSymm

end Canon.SymmetricMonoidalBicategoryData
