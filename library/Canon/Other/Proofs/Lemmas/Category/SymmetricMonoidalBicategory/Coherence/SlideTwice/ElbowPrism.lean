import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.BraidNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Squares

/-!
# The elbow layer of two slides

In the middle layer of two slides past a removed pair the two orders differ by the braid relation
of exchanges, at the product of the pair and at the unit. This is its naturality in the third
factor.

## Main results

* `swapElbowSquare_exchange`: the middle layer commutes with the exchange of the two factors.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The transposed square of an exchange is the middle square of a slide. -/
theorem swapHeadNat_symm_swapElbowSquare {p q : M} (e : p ⟶ q) (x z : M) :
    BicatSquare.IsCompatible (swapHeadNat (𝟙 x) e (𝟙 z)).symm (swapElbowSquare e x z)
      (Iso.refl _) (tensorIso (Iso.refl e) (tensorId x z)) := by
  simp only [BicatSquare.IsCompatible]
  have h : (tensorIso (Iso.refl e) (tensorId x z).symm) =
      (tensorIso (Iso.refl e) (tensorId x z)).symm := Iso.ext rfl
  simp only [swapElbowSquare, h]
  generalize tensorIso (Iso.refl e) (tensorId x z) = T
  rw [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.symm_hom, whiskerLeft_hom_inv_assoc,
    Iso.refl_hom, id_whiskerRight, Category.comp_id]

/-- The same behind a factor. -/
theorem swapHeadNat_symm_swapElbowSquare_tensor {p q : M} (e : p ⟶ q) (y x z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.tensor (BicatSquare.id (𝟙 y)) (swapHeadNat (𝟙 x) e (𝟙 z))).symm
      (BicatSquare.tensor (BicatSquare.id (𝟙 y)) (swapElbowSquare e x z))
      (Iso.refl _) (tensorIso (Iso.refl _) (tensorIso (Iso.refl e) (tensorId x z))) := by
  have h := (BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 y))).tensor
    (swapHeadNat_symm_swapElbowSquare e x z)
  convert h using 1
  · rw [BicatSquare.tensor_symm]
    congr 1
    ext
    simp [unitors_equal]
  · ext; exact (HomFunctor.tensorHom₂_id _ _).symm

/-- The transposed square of an exchange, with its last factor an identity of a product. -/
theorem swapHeadNat_symm_swapElbowSquare_tensorHom {p q : M} (e : p ⟶ q) (y x z : M) :
    BicatSquare.IsCompatible (swapHeadNat (𝟙 y) e (tensorHom (𝟙 x) (𝟙 z))).symm
      (swapElbowSquare e y (tensorObj x z))
      (tensorIso (Iso.refl _) (tensorIso (Iso.refl e) (tensorId x z)))
      (tensorIso (Iso.refl e) (tensorIso (Iso.refl _) (tensorId x z) ≪≫
        tensorId y (tensorObj x z))) := by
  have h := swapHeadNat_natural (𝟙 (𝟙 y)) (𝟙 e) (tensorId x z).hom
  have k : BicatSquare.IsCompatible (swapHeadNat (𝟙 y) e (tensorHom (𝟙 x) (𝟙 z))).symm
      (swapHeadNat (𝟙 y) e (𝟙 (tensorObj x z))).symm
      (tensorIso (Iso.refl _) (tensorIso (Iso.refl e) (tensorId x z)))
      (tensorIso (Iso.refl e) (tensorIso (Iso.refl _) (tensorId x z))) := by
    simp only [BicatSquare.IsNatural] at h
    simp only [BicatSquare.IsCompatible, Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact h.symm
  convert k.trans (swapHeadNat_symm_swapElbowSquare e y (tensorObj x z)) using 1
  · ext; simp
  · ext
    dsimp
    erw [← tensor.map₂_comp]
    simp

/-- The square of an elbow at the product of the pair against an exchange behind it. -/
abbrev elbowExchangeSquare {p q : M} (e : p ⟶ q) {c c' : M} (h : c ⟶ c') :
    BicatSquare (tensorHom e (𝟙 c)) (tensorHom e (𝟙 c')) (tensorHom (𝟙 p) h)
      (tensorHom (𝟙 q) h) :=
  BicatSquare.tensor (BicatSquare.idSides e) (BicatSquare.id h)

/-- The square of the exchange of identities, transposed, is an identity square. -/
theorem swapHeadNat_id_symm (x y z : M) :
    BicatSquare.IsCompatible (swapHeadNat (𝟙 x) (𝟙 y) (𝟙 z)).symm
      (BicatSquare.id (swapHead x y z))
      (tensorIso (Iso.refl _) (tensorId y z) ≪≫ tensorId x _)
      (tensorIso (Iso.refl _) (tensorId x z) ≪≫ tensorId y _) := by
  rw [swapHeadNat_id]
  simp only [BicatSquare.IsCompatible]
  generalize swapHead x y z = S
  generalize tensorIso (Iso.refl (𝟙 x)) (tensorId y z) ≪≫ tensorId x _ = P
  generalize tensorIso (Iso.refl (𝟙 y)) (tensorId x z) ≪≫ tensorId y _ = Q
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp

/-- The middle layer of two slides commutes with the exchange of the two factors. -/
theorem swapElbowSquare_exchange {p q : M} (e : p ⟶ q) (x y z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (tensorHom e (𝟙 z))))
        (f := swapHead x y (tensorObj p z)) (g := swapHead x y (tensorObj q z))
        (swapHeadNat (𝟙 x) (𝟙 y) (tensorHom e (𝟙 z))).symm
        (secondFirst y (swapElbowSquare e x z) (swapElbowSquare e y (tensorObj x z))))
      (BicatSquare.comp
          (secondFirst x (swapElbowSquare e y z) (swapElbowSquare e x (tensorObj y z)))
        (elbowExchangeSquare e (swapHead x y z)))
      (swapHeadBraid x y p z ≪≫ (α_ _ _ _).symm).hom
      (swapHeadBraid x y q z ≪≫ (α_ _ _ _).symm).hom := by
  have K := (swapHeadBraid_natural (𝟙 x) (𝟙 y) e (𝟙 z)).isNatural_symm
  simp only [BicatSquare.paste_symm] at K
  have L₁ := (BicatSquare.isCompatible_refl
      (swapHeadNat (𝟙 x) (𝟙 y) (tensorHom e (𝟙 z))).symm).comp
    ((swapHeadNat_symm_swapElbowSquare_tensor e y x z).comp
      (swapHeadNat_symm_swapElbowSquare_tensorHom e y x z))
  have L₃ : BicatSquare.IsCompatible
      (BicatSquare.tensor (BicatSquare.id e) (swapHeadNat (𝟙 x) (𝟙 y) (𝟙 z))).symm
      (elbowExchangeSquare e (swapHead x y z))
      (tensorIso (Iso.refl e) (tensorIso (Iso.refl _) (tensorId y z) ≪≫ tensorId x _))
      (tensorIso (Iso.refl e) (tensorIso (Iso.refl _) (tensorId x z) ≪≫ tensorId y _)) := by
    rw [BicatSquare.tensor_symm]
    convert (BicatSquare.isCompatible_refl (BicatSquare.idSides e)).tensor
      (swapHeadNat_id_symm x y z) using 2
    ext; simp
  have L₂ := (swapHeadNat_symm_swapElbowSquare_tensor e x y z).comp
    ((swapHeadNat_symm_swapElbowSquare_tensorHom e x y z).comp L₃)
  exact (K.congr L₁ L₂).trans (BicatSquare.isNatural_comp_assoc _ _ _).inv_cells

end Canon.SymmetricMonoidalBicategoryData
