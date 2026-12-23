import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.ZigzagFst

/-!
# A factor passes a cusp on the first letter

The passages of an inserted pair behind a factor, of the exchange within it and of a removed pair
in front of a factor compose to the passage of the zigzag at the head, empty along the cusp.

## Main results

* `isNatural_pass_cuspFstHead`: the passage of a cusp on the first letter of a pair.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- A factor passes the turn of an inserted pair behind another factor. -/
theorem isNatural_coevUnderPassage_turn (c : unit ⟶ tensorObj a b) (x y z : M) :
    IsNatural (passComp (coevUnderPassage c x y z) (passUnder y (braidFace x a b z)))
      (coevUnderPassage (c ≫ braiding a b) x y z)
      (tensorHom₂ (𝟙 (𝟙 x)) (compTensorLeft y (coevHead c z) (swapHead a b z) ≪≫
        tensorIso (Iso.refl _) (coevHeadTurn c z)).hom)
      (compTensorLeft y (coevHead c (tensorObj x z)) (swapHead a b (tensorObj x z)) ≪≫
        tensorIso (Iso.refl _) (coevHeadTurn c (tensorObj x z))).hom := by
  refine IsNatural.passTransIso (isNatural_passUnder_comp_changeEndsFst y _ _ _) ?_
  refine IsNatural.changeEnds _ _ (IsNatural.passUnderIso y ?_)
  rw [coevHeadTurn_eq, coevHeadTurn_eq]
  repeat' with_reducible first
    | exact isNatural_passMap_comp _ _ _ _
    | exact (isNatural_passMap_forward _ _ _ _).passSymm
    | apply isNatural_passComp_assoc
    | apply (isNatural_passComp_assoc _ _ _).passSymm
    | apply IsNatural.passWhiskerLeftIso
    | apply IsNatural.passWhiskerRightIso
    | apply IsNatural.passTransIso

/-- A factor passes the cusp at the head on the first letter. -/
theorem isNatural_pass_cuspFstHead {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}
    (φ : zigzagFst e (c ≫ braiding a b) ≅ 𝟙 a) (x z : M) :
    IsNatural
      (passComp (coevUnderPassage c x a z)
        (passComp (passUnder a (braidFace x a b z)) (evHeadPassage e x a z)))
      (passId (swapHead x a z))
      (tensorHom₂ (𝟙 (𝟙 x)) (cuspFstHead φ z).hom) (cuspFstHead φ (tensorObj x z)).hom := by
  simp only [cuspFstHead]
  repeat' first
    | with_reducible first
      | exact isNatural_coevUnderPassage_turn _ _ _ _
      | exact isNatural_passMap_id _ _
      | apply (isNatural_passComp_assoc _ _ _).passSymm
      | apply IsNatural.passWhiskerRightIso
      | apply IsNatural.passTransIso
    | exact isNatural_passMap φ.hom x z
    | exact isNatural_pass_zigzagFst e (c ≫ braiding a b) x z

end Canon.SymmetricMonoidalBicategoryData
