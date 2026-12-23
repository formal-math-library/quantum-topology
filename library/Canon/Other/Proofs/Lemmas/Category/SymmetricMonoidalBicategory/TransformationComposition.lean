import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Transformation.Composition

/-!
# Identities and composites of symmetric monoidal transformations satisfy the axioms

The equations (MBTA1), (MBTA2), (MBTA3) and (BTA1) hold for identities and pass to composites.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

namespace SymmetricMonoidalTransformationData

variable [SymmetricMonoidalBicategoryData C] {H K L : SymmetricMonoidalHomomorphismData B C}

/-- The unit square of the identity. -/
theorem id_unitSquare (H : SymmetricMonoidalHomomorphismData B C) :
    (SymmetricMonoidalTransformationData.id H).unitSquare =
      BicatSquare.idSides H.unitComparison.hom :=
  rfl

/-- The unit square of a composite. -/
theorem comp_unitSquare (θ : SymmetricMonoidalTransformationData H K)
    (θ' : SymmetricMonoidalTransformationData K L) :
    (θ.comp θ').unitSquare = BicatSquare.changeSides (λ_ (𝟙 unit)) (Iso.refl _)
      (BicatSquare.comp θ.unitSquare θ'.unitSquare) := by
  ext
  simp [SymmetricMonoidalTransformationData.comp, whiskerLeftIso, whiskerRightIso, unitors_equal]

section

variable (hC : IsTransformation C) {θ : SymmetricMonoidalTransformationData H K}
  {θ' : SymmetricMonoidalTransformationData K L}
include hC

/-- The equation (MBTA1) passes to composites. -/
theorem comp_mbta1 {a b c : B} (h : θ.MBTA1 a b c) (h' : θ'.MBTA1 a b c) :
    (θ.comp θ').MBTA1 a b c := by
  have key := (h.comp h').changeSides
    (tensorComp (tensorHom (θ.app a) (θ.app b)) (θ.app c) (tensorHom (θ'.app a) (θ'.app b))
        (θ'.app c) ≪≫
      tensorIso (tensorComp (θ.app a) (θ.app b) (θ'.app a) (θ'.app b)) (Iso.refl _))
    (Iso.refl (θ.app (tensorObj a (tensorObj b c)) ≫ θ'.app (tensorObj a (tensorObj b c))))
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste, ← BicatSquare.comp_paste,
    ← BicatSquare.comp_paste] at key
  simp only [MBTA1, SymmetricMonoidalTransformationData.comp, BicatSquare.paste_symm]
  rw [hC.associatorNat_comp', ← BicatSquare.id_comp, ← BicatSquare.id_comp,
    ← BicatSquare.changeSides_refl (BicatSquare.comp (BicatSquare.id (θ.app a))
      (BicatSquare.id (θ'.app a))),
    ← BicatSquare.changeSides_refl (BicatSquare.comp (BicatSquare.id (θ.app c))
      (BicatSquare.id (θ'.app c))),
    BicatSquare.tensor_changeSides, BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
    BicatSquare.tensor_comp, BicatSquare.changeSides_changeSides,
    BicatSquare.changeSides_changeSides]
  simp only [tensorIso_refl, Iso.trans_refl]
  rw [← BicatSquare.changeSides_refl (BicatSquare.comp (θ.naturality _).symm
      (θ'.naturality _).symm), BicatSquare.paste_changeSides, BicatSquare.paste_changeSides,
    BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
  exact key

/-- The equation (MBTA2) passes to composites. -/
theorem comp_mbta2 {a : B} (h : θ.MBTA2 a) (h' : θ'.MBTA2 a) : (θ.comp θ').MBTA2 a := by
  have key := (h.comp h').changeSides (compTensorLeft unit (θ.app a) (θ'.app a))
    (Iso.refl (θ.app a ≫ θ'.app a))
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at key
  simp only [MBTA2, comp_unitSquare]
  simp only [SymmetricMonoidalTransformationData.comp, BicatSquare.paste_symm]
  rw [hC.leftUnitorNat_comp', ← BicatSquare.id_comp,
    ← BicatSquare.changeSides_refl (BicatSquare.comp (BicatSquare.id (θ.app a))
      (BicatSquare.id (θ'.app a))),
    BicatSquare.tensor_changeSides, BicatSquare.tensor_comp, BicatSquare.changeSides_changeSides]
  simp only [tensorIso_refl, Iso.trans_refl]
  rw [← BicatSquare.changeSides_refl (BicatSquare.comp (θ.naturality _).symm
      (θ'.naturality _).symm), BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
  exact key

/-- The equation (MBTA3) passes to composites. -/
theorem comp_mbta3 {a : B} (h : θ.MBTA3 a) (h' : θ'.MBTA3 a) : (θ.comp θ').MBTA3 a := by
  have key := (h.comp h').changeSides (Iso.refl (θ.app a ≫ θ'.app a))
    (Iso.refl (θ.app (tensorObj a unit) ≫ θ'.app (tensorObj a unit)))
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at key
  simp only [MBTA3, comp_unitSquare]
  simp only [SymmetricMonoidalTransformationData.comp, BicatSquare.paste_symm]
  rw [hC.rightUnitorNat_comp', ← BicatSquare.id_comp,
    ← BicatSquare.changeSides_refl (BicatSquare.comp (BicatSquare.id (θ.app a))
      (BicatSquare.id (θ'.app a))),
    BicatSquare.tensor_changeSides, BicatSquare.tensor_comp, BicatSquare.changeSides_changeSides]
  simp only [tensorIso_refl, Iso.trans_refl]
  rw [← BicatSquare.changeSides_refl (BicatSquare.comp (θ.naturality _).symm
      (θ'.naturality _).symm), BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
  exact key

/-- The equation (BTA1) passes to composites. -/
theorem comp_bta1 {a b : B} (h : θ.BTA1 a b) (h' : θ'.BTA1 a b) : (θ.comp θ').BTA1 a b := by
  have key := (h.comp h').changeSides (tensorComp (θ.app a) (θ.app b) (θ'.app a) (θ'.app b))
    (Iso.refl (θ.app (tensorObj b a) ≫ θ'.app (tensorObj b a)))
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at key
  simp only [BTA1, SymmetricMonoidalTransformationData.comp, BicatSquare.paste_symm]
  rw [hC.braidingNat_comp', ← BicatSquare.changeSides_refl (BicatSquare.comp
      (θ.naturality _).symm (θ'.naturality _).symm), BicatSquare.paste_changeSides,
    BicatSquare.paste_changeSides]
  exact key

variable (H)

/-- The equation (MBTA1) holds for identities. -/
theorem id_mbta1 (a b c : B) : (SymmetricMonoidalTransformationData.id H).MBTA1 a b c := by
  have key := (BicatSquare.isCompatible_idSides (H.associativityCell a b c)).changeSides
    (tensorIso (tensorId (H.obj a) (H.obj b)) (Iso.refl _) ≪≫ tensorId _ (H.obj c)).symm
    (Iso.refl (𝟙 (H.obj (tensorObj a (tensorObj b c)))))
  rw [← BicatSquare.paste_idSides, ← BicatSquare.paste_idSides, ← BicatSquare.paste_idSides,
    ← BicatSquare.paste_idSides] at key
  simp only [MBTA1, SymmetricMonoidalTransformationData.id]
  change BicatSquare.IsCompatible
    (BicatSquare.paste (associatorNat (𝟙 _) (𝟙 _) (𝟙 _))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 _)) _) _))
    (BicatSquare.paste (BicatSquare.tensor _ (BicatSquare.id (𝟙 _)))
      (BicatSquare.paste _ (BicatSquare.idSides _))) _ _
  rw [hC.associatorNat_id', BicatSquare.id_id, BicatSquare.id_id,
    ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 (H.obj a))),
    ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 (H.obj c))),
    ← BicatSquare.changeSides_refl (BicatSquare.idSides (H.map (associator a b c).hom)),
    BicatSquare.tensor_changeSides, BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides,
    BicatSquare.tensor_idSides, BicatSquare.changeSides_changeSides,
    BicatSquare.changeSides_changeSides]
  simp only [Iso.trans_symm, tensorIso_symm, Iso.refl_symm, tensorIso_refl, Iso.trans_refl] at key ⊢
  rw [BicatSquare.paste_changeSides, BicatSquare.paste_changeSides,
    BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
  exact key

/-- The equation (MBTA2) holds for identities. -/
theorem id_mbta2 (a : B) : (SymmetricMonoidalTransformationData.id H).MBTA2 a := by
  have key := (BicatSquare.isCompatible_idSides (H.leftUnitCell a)).changeSides
    (tensorId unit (H.obj a)).symm (Iso.refl (𝟙 (H.obj a)))
  rw [← BicatSquare.paste_idSides, ← BicatSquare.paste_idSides] at key
  simp only [MBTA2, id_unitSquare]
  change BicatSquare.IsCompatible
    (BicatSquare.paste (BicatSquare.tensor _ (BicatSquare.id (𝟙 _)))
      (BicatSquare.paste (BicatSquare.changeSides _ _ _) (BicatSquare.idSides _)))
    (leftUnitorNat (𝟙 _)) _ _
  dsimp only [SymmetricMonoidalTransformationData.id]
  rw [hC.leftUnitorNat_id', BicatSquare.id_id, BicatSquare.tensor_idSides,
    ← BicatSquare.changeSides_refl (BicatSquare.idSides (H.map (leftUnitor a).hom)),
    BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
  exact key

/-- The equation (MBTA3) holds for identities. -/
theorem id_mbta3 (a : B) : (SymmetricMonoidalTransformationData.id H).MBTA3 a := by
  have key := (BicatSquare.isCompatible_idSides (H.rightUnitCell a)).changeSides
    (Iso.refl (𝟙 (H.obj a))) (Iso.refl (𝟙 (H.obj (tensorObj a unit))))
  rw [← BicatSquare.paste_idSides, ← BicatSquare.paste_idSides] at key
  simp only [MBTA3, id_unitSquare]
  change BicatSquare.IsCompatible (BicatSquare.idSides _)
    (BicatSquare.paste (rightUnitorNat (𝟙 _))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 _)) _)
        (BicatSquare.changeSides _ _ _))) _ _
  dsimp only [SymmetricMonoidalTransformationData.id]
  rw [hC.rightUnitorNat_id', BicatSquare.id_id, BicatSquare.tensor_idSides,
    BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
  simp only [BicatSquare.changeSides_refl] at key ⊢
  exact key

/-- The equation (BTA1) holds for identities. -/
theorem id_bta1 (a b : B) : (SymmetricMonoidalTransformationData.id H).BTA1 a b := by
  have key := (BicatSquare.isCompatible_idSides (H.braidingCell a b)).changeSides
    (tensorId (H.obj a) (H.obj b)).symm (Iso.refl (𝟙 (H.obj (tensorObj b a))))
  rw [← BicatSquare.paste_idSides, ← BicatSquare.paste_idSides] at key
  simp only [BTA1]
  change BicatSquare.IsCompatible
    (BicatSquare.paste (BicatSquare.changeSides _ _ _) (BicatSquare.idSides _))
    (BicatSquare.paste (braidingNat (𝟙 _) (𝟙 _)) (BicatSquare.changeSides _ _ _)) _ _
  rw [hC.braidingNat_id', ← BicatSquare.changeSides_refl (BicatSquare.idSides (H.map (braiding a
      b))),
    BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
  exact key

end

end SymmetricMonoidalTransformationData

end Canon
