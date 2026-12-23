import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Inverts
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.HexagonUnitFaces
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SquareNatural

/-!
# The hexagonator with a unit in the middle

The hexagonator with the unit in its middle lies over the product of the other two factors: with
two units this is the definition of the comparison of the braiding with the unitors, and the
equation (SM3.i) and naturality carry it to every last factor.

## Main results

* `isOver_hexagonatorForward_unit`: the hexagonator with a unit in the middle over the other two
  factors.
* `braidingOver_natural`: the braiding with the unit over the factor is natural.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

open BicatOver in
/-- The hexagonator with a unit and a product in its last two places lies over the product when
the composite of the hexagon steps on one side of (SM3.i) does. -/
theorem isOver_hexagonatorForward_unit_tensor_of_sm3i (x z : M)
    (h : IsOver
      (𝟙 (tensorHom (associator x unit unit).hom (𝟙 z) ≫
            (associator x (tensorObj unit unit) z).hom ≫
            braiding x (tensorObj (tensorObj unit unit) z) ≫
            (associator (tensorObj unit unit) z x).hom ≫
            (associator unit unit (tensorObj z x)).hom) ⊗≫
        tensorHom (associator x unit unit).hom (𝟙 z) ◁ (associator x (tensorObj unit unit) z).hom ◁
          braiding x (tensorObj (tensorObj unit unit) z) ◁ (pentagonator unit unit z x).inv ⊗≫
        tensorHom (associator x unit unit).hom (𝟙 z) ◁ (associator x (tensorObj unit unit) z).hom ◁
          (braidingNat (𝟙 x) (associator unit unit z).hom).inv ▷
            ((associator unit (tensorObj unit z) x).hom ≫
              tensorHom (𝟙 unit) (associator unit z x).hom) ⊗≫
        (pentagonator x unit unit z).hom ▷ (braiding x (tensorObj unit (tensorObj unit z)) ≫
            (associator unit (tensorObj unit z) x).hom ≫
            tensorHom (𝟙 unit) (associator unit z x).hom) ⊗≫
        (associator (tensorObj x unit) unit z).hom ◁
          (hexagonatorForward x unit (tensorObj unit z)).hom ▷
            tensorHom (𝟙 unit) (associator unit z x).hom ⊗≫
        (associatorNatFirst (braiding x unit) unit z).inv ▷
          ((associator unit x (tensorObj unit z)).hom ≫
            tensorHom (𝟙 unit) (braiding x (tensorObj unit z)) ≫
            tensorHom (𝟙 unit) (associator unit z x).hom) ⊗≫
        tensorHom (tensorHom (braiding x unit) (𝟙 unit)) (𝟙 z) ◁ (pentagonator unit x unit z).inv ▷
          (tensorHom (𝟙 unit) (braiding x (tensorObj unit z)) ≫
            tensorHom (𝟙 unit) (associator unit z x).hom) ⊗≫
        𝟙 (tensorHom (tensorHom (braiding x unit) (𝟙 unit)) (𝟙 z) ≫
            tensorHom (associator unit x unit).hom (𝟙 z) ≫
            (associator unit (tensorObj x unit) z).hom ≫
            tensorHom (𝟙 unit) (associator x unit z).hom ≫
            tensorHom (𝟙 unit) (braiding x (tensorObj unit z)) ≫
            tensorHom (𝟙 unit) (associator unit z x).hom))
      (comp (postComp (BicatOver.tensorRight (middleUnitOver x unit) z)
          ((associator x unit z).hom ≫ braiding x (tensorObj unit z) ≫
            (associator unit z x).hom))
        (comp (postComp (associatorNatSecond x (leftUnitor unit).hom z).symm
            (braiding x (tensorObj unit z) ≫ (associator unit z x).hom) ≪≫ α_ _ _ _)
          (comp (postComp (braidingNat (𝟙 x) (tensorHom (leftUnitor unit).hom (𝟙 z))).symm
              (associator unit z x).hom ≪≫ α_ _ _ _)
            (comp (associatorNatFirst (leftUnitor unit).hom z x).symm
              (leftUnitOver unit (tensorObj z x))))))
      (comp (postComp (BicatOver.tensorRight (BicatOver.tensorRight (braidingOver x) unit) z)
          ((associator x unit z).hom ≫ braiding x (tensorObj unit z) ≫
            (associator unit z x).hom))
        (comp (postComp (BicatOver.tensorRight (leftUnitOver x unit) z)
            ((associator x unit z).hom ≫ braiding x (tensorObj unit z) ≫
              (associator unit z x).hom))
          (comp (postComp (leftUnitOver (tensorObj x unit) z)
              ((associator x unit z).hom ≫ braiding x (tensorObj unit z) ≫
                (associator unit z x).hom))
            (comp (postComp (leftUnitorNat (associator x unit z).hom)
                (braiding x (tensorObj unit z) ≫ (associator unit z x).hom) ≪≫ α_ _ _ _)
              (comp (postComp (leftUnitorNat (braiding x (tensorObj unit z)))
                  (associator unit z x).hom ≪≫ α_ _ _ _)
                (leftUnitorNat (associator unit z x).hom))))))) :
    IsOver (hexagonatorForward x unit (tensorObj unit z)).hom
      (comp (postComp (middleUnitOver x (tensorObj unit z)) (braiding x (tensorObj unit z)))
        (comp (braidingNat (𝟙 x) (leftUnitor (tensorObj unit z)).hom).symm
          (leftUnitOver (tensorObj unit z) x)))
      (comp (postComp (BicatOver.tensorRight (braidingOver x) (tensorObj unit z))
          (braiding x (tensorObj unit z)))
        (comp (postComp (leftUnitOver x (tensorObj unit z)) (braiding x (tensorObj unit z)))
          (leftUnitorNat (braiding x (tensorObj unit z))))) := by
  let A := (associator unit z x).hom
  let K₂ := braiding x (tensorObj unit z) ≫ A
  let r₁ := postComp (BicatOver.tensorRight (middleUnitOver x unit) z)
    ((associator x unit z).hom ≫ K₂)
  let r₂ := postComp (associatorNatSecond x (leftUnitor unit).hom z).symm K₂ ≪≫ α_ _ _ _
  let r₃ := postComp (braidingNat (𝟙 x) (tensorHom (leftUnitor unit).hom (𝟙 z))).symm A ≪≫
    α_ _ _ _
  let a₂ := postComp (leftUnitOver (tensorObj unit z) x) A
  let a₃ := leftUnitorNat A
  let b₂ := postComp (braidingNat (𝟙 x) (leftUnitor (tensorObj unit z)).hom).symm A ≪≫ α_ _ _ _
  let q₁ := postComp (associatorNatFirst (rightUnitor x).inv unit z).symm K₂ ≪≫ α_ _ _ _
  let q₂ := postComp (middleUnitOver x (tensorObj unit z)) K₂
  let c₁ := postComp (BicatOver.tensorRight (braidingOver x) (tensorObj unit z)) K₂
  let c₂ := postComp (leftUnitOver x (tensorObj unit z)) K₂
  let w₅ := postComp (leftUnitorNat (braiding x (tensorObj unit z))) A ≪≫ α_ _ _ _
  let w₁ := postComp (BicatOver.tensorRight (BicatOver.tensorRight (braidingOver x) unit) z)
    ((associator x unit z).hom ≫ K₂)
  have S₀ := (isOver_pentagonator_leftUnit unit z x).inv_cells
  have S₁ := (isOver_braidingNat_leftUnit x z A).inv_cells
  have S₂ := isOver_pentagonator_units x z K₂
  have S₄ := (isOver_associatorNatFirst_braiding x z K₂).inv_cells
  have S₅ := (isOver_pentagonator_leftUnit_postComp x unit z K₂).inv_cells
  have T₁ := ((S₀.whiskerLeft r₃).whiskerLeft r₂).whiskerLeft r₁
  have T₂ := ((S₁.prefix₂₂ (comp a₂ a₃)).whiskerLeft r₂).whiskerLeft r₁
  have T₃ := S₂.prefix₃₂ (comp b₂ (comp a₂ a₃))
  have T₅ := S₄.prefix₂₂ (comp c₂ (comp w₅ a₃))
  have T₆ := (S₅.prefix₂₃ (comp w₅ a₃)).whiskerLeft w₁
  suffices k : IsOver ((associator (tensorObj x unit) unit z).hom ◁
      ((((associator x unit (tensorObj unit z)).hom ◁
              (α_ (braiding x (tensorObj unit (tensorObj unit z)))
                (associator unit (tensorObj unit z) x).hom
                (tensorHom (𝟙 unit) (associator unit z x).hom)).inv ≫
          (α_ _ _ _).inv ≫
          (hexagonatorForward x unit (tensorObj unit z)).hom ▷
            tensorHom (𝟙 unit) (associator unit z x).hom ≫ (α_ _ _ _).hom) ≫
        _ ◁ (α_ _ _ _).hom)))
      (comp q₁ (comp q₂ (comp b₂ (comp a₂ a₃))))
      (comp q₁ (comp c₁ (comp c₂ (comp w₅ a₃)))) by
    have k' := ((((k.of_whiskerLeft
      (WeakInverse.ofEquivalence (associator (tensorObj x unit) unit z))).of_trans_right
        ((isOver_associator c₂ w₅ a₃).whiskerLeft c₁)).of_trans_left
      ((isOver_associator b₂ a₂ a₃).inv_cells.whiskerLeft q₂)).of_trans_left
        (isOver_associator q₂ (comp b₂ a₂) a₃).inv_cells).of_trans_right
          (isOver_associator c₁ (comp c₂ w₅) a₃)
    refine IsOver.of_postComp (WeakInverse.ofEquivalence (associator unit z x)) ?_
    rw [postComp_comp, postComp_comp, postComp_comp, postComp_comp, postComp_postComp,
      postComp_postComp, postComp_postComp,
      conj_trans (postComp (braidingNat (𝟙 x) (leftUnitor (tensorObj unit z)).hom).symm A)
        (α_ _ _ _),
      conj_trans (postComp (leftUnitorNat (braiding x (tensorObj unit z))) A) (α_ _ _ _),
      ← conj_refl (postComp (leftUnitOver (tensorObj unit z) x) A),
      comp_conj, comp_conj, comp_conj, comp_conj]
    exact IsOver.conj _ _ k'.of_whiskerRight
  refine ((((IsOver.of_trans_left (η := _) ?_ T₁).of_trans_left T₂).of_trans_left
    T₃).of_trans_right (T₅.trans T₆))
  convert h using 1
  generalize associatorNatFirst (braiding x unit) unit z = N
  generalize pentagonator unit unit z x = π₁, pentagonator x unit unit z = π₂,
    pentagonator unit x unit z = π₃
  generalize braidingNat (𝟙 x) (associator unit unit z).hom = B
  generalize hexagonatorForward x unit (tensorObj unit z) = R
  dsimp only [A]
  bicategory

open BicatOver in
/-- The hexagonator with a unit and a product led by a unit in its last two places lies over the
product of the other factors, by (SM3.i). -/
theorem isOver_hexagonatorForward_unit_tensor (x z : M) :
    IsOver (hexagonatorForward x unit (tensorObj unit z)).hom
      (comp (postComp (middleUnitOver x (tensorObj unit z)) (braiding x (tensorObj unit z)))
        (comp (braidingNat (𝟙 x) (leftUnitor (tensorObj unit z)).hom).symm
          (leftUnitOver (tensorObj unit z) x)))
      (comp (postComp (BicatOver.tensorRight (braidingOver x) (tensorObj unit z))
          (braiding x (tensorObj unit z)))
        (comp (postComp (leftUnitOver x (tensorObj unit z)) (braiding x (tensorObj unit z)))
          (leftUnitorNat (braiding x (tensorObj unit z))))) := by
  refine isOver_hexagonatorForward_unit_tensor_of_sm3i x z ?_
  rw [show _ = _ from sm3i x (unit : M) unit z]
  let ρ := hexagonatorForward x unit z
  let B' := tensorHom (𝟙 (unit : M)) (braiding x z)
  let C := (associator unit x z).hom ≫ B'
  let K' := tensorHom (braiding x unit) (𝟙 z) ≫ C
  let u₁ := postComp (BicatOver.tensorRight (middleUnitOver x unit) z) K'
  let d₁ := postComp (BicatOver.tensorRight
      (braidingNat (𝟙 x) (leftUnitor (unit : M)).hom).symm z ≪≫ (compTensorRight _ _ z).symm) C ≪≫
    α_ _ _ _
  let d₂ := postComp (associatorNatFirst (leftUnitor (unit : M)).hom x z).symm B' ≪≫ α_ _ _ _
  let g := leftUnitorNat B'
  let h₂ := postComp (leftUnitOver (tensorObj unit x) z) C
  let h₃ := postComp (leftUnitorNat (associator unit x z).hom) B' ≪≫ α_ _ _ _
  let v₁ := postComp (BicatOver.tensorRight (BicatOver.tensorRight (braidingOver x) unit) z) K'
  let v₂ := postComp (BicatOver.tensorRight (leftUnitOver x unit) z) K'
  let v₃ := postComp (leftUnitOver (tensorObj x unit) z) K'
  let r₅ := leftUnitOver (unit : M) (tensorObj z x)
  have S₀ := isOver_hexagonatorForward_natural_unit x z
  rw [comp_trans] at S₀
  have T₀ := (S₀.prefix₃₃ r₅).whiskerLeft u₁
  have T₁ := (((isOver_associatorNatThird_units x z).whiskerLeft d₂).whiskerLeft d₁).whiskerLeft u₁
  have T₂ := (((isOver_pentagonator_leftUnit_postComp unit x z B').inv_cells.prefix₂₃
    g).whiskerLeft d₁).whiskerLeft u₁
  have T₃ := (isOver_hexagonatorForward_units_tensor x z C).prefix₃₃ (comp h₂ (comp h₃ g))
  have T₄ := (((isOver_associatorNatSecond_braiding x z C).prefix₂₂
    (comp h₃ g)).whiskerLeft v₂).whiskerLeft v₁
  have L := isOver_comp₃TensorLeft_leftUnitor (associator x unit z).hom
    (braiding x (tensorObj unit z)) (associator unit z x).hom
  have L' := (isOver_comp₃TensorLeft_leftUnitor (tensorHom (braiding x unit) (𝟙 z))
    (associator unit x z).hom B').trans ((isOver_tensorHom₂_leftUnitor ρ.symm).trans
      (IsOver.trans_iso (L.inv_cells) (whiskerLeftIso _ ρ.symm.symm)))
  have T₅ := ((L'.whiskerLeft v₃).whiskerLeft v₂).whiskerLeft v₁
  have k := T₀.trans (T₁.trans (T₂.trans (T₃.trans (T₄.trans T₅))))
  rw [Iso.symm_symm_eq] at k
  dsimp only [u₁, v₁, v₂, v₃, K', C, B', ρ] at k
  rw [← comp_trans (postComp (associatorNatSecond x (leftUnitor (unit : M)).hom z).symm
      (braiding x (tensorObj unit z) ≫ (associator unit z x).hom) ≪≫ α_ _ _ _),
    comp_postComp_whiskerLeft, comp_postComp_whiskerLeft, comp_postComp_whiskerLeft,
    comp_postComp_whiskerLeft] at k
  convert k.of_trans_iso using 1
  generalize hexagonatorForward x (tensorObj (unit : M) unit) z = R₀,
    associatorNatThird (unit : M) unit (braiding x z) = N₃,
    associatorNatSecond (unit : M) (braiding x unit) z = N₂
  generalize pentagonator (unit : M) unit x z = π
  generalize (comp₃TensorRight _ _ _ z).hom ≫ _ ≫ _ = R₁
  simp only [Iso.symm_hom]
  generalize (comp₃TensorLeft (unit : M) _ _ _).hom ≫ _ ≫ _ = R₂
  bicategory

section

open BicatSquare

variable {a a' d d' : M} (f : a ⟶ a') (g : d ⟶ d')

/-- The braiding with the unit over the factor is natural. -/
theorem braidingOver_natural :
    IsCompatible (BicatSquare.paste (braidingNat f (𝟙 unit)) (leftUnitorNat f))
      (rightUnitorNat f).mate (braidingOver a) (braidingOver a') := by
  dsimp only [braidingOver]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact braidingUnitIso_natural _
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact (isCompatible_id_paste _).symm
      | exact isCompatible_paste_id _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
  · exact BicatSquare.IsCompatible.symm (isCompatible_rightUnitor_counit f)
  · exact isCompatible_paste_assoc _ _ _

/-- The cell over the two factors on the source of the hexagonator with a unit in the middle is
natural. -/
theorem hexagonUnitSource_natural :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.paste (associatorNat f (𝟙 unit) g)
          (BicatSquare.paste (braidingNat f (tensorHom (𝟙 unit) g))
            (associatorNat (𝟙 unit) g f)))
        (leftUnitorNat (tensorHom g f)))
      (BicatSquare.paste (BicatSquare.tensor (rightUnitorNat f).mate (BicatSquare.id g))
        (braidingNat f g))
      (BicatOver.comp (BicatOver.postComp (middleUnitOver a d) (braiding a d))
        (BicatOver.comp (braidingNat (𝟙 a) (leftUnitor d).hom).symm (leftUnitOver d a)))
      (BicatOver.comp (BicatOver.postComp (middleUnitOver a' d') (braiding a' d'))
        (BicatOver.comp (braidingNat (𝟙 a') (leftUnitor d').hom).symm (leftUnitOver d' a'))) := by
  dsimp only [BicatOver.comp, BicatOver.postComp, middleUnitOver, leftUnitOver]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (rightUnitorInvTensor_natural _ _).symm
      | exact (isModification.leftUnit_natural _ _).symm
      | apply IsCompatible.trans
      | exact isCompatible_refl _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact (isCompatible_braidingNat_squares (BicatSquare.id f) (leftUnitorNat g)).symm

/-- The cell over the two factors on the target of the hexagonator with a unit in the middle is
natural. -/
theorem hexagonUnitTarget_natural :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.paste (BicatSquare.tensor (braidingNat f (𝟙 unit)) (BicatSquare.id g))
          (BicatSquare.paste (associatorNat (𝟙 unit) f g)
            (BicatSquare.tensor (BicatSquare.id (𝟙 unit)) (braidingNat f g))))
        (leftUnitorNat (tensorHom g f)))
      (BicatSquare.paste (BicatSquare.tensor (rightUnitorNat f).mate (BicatSquare.id g))
        (braidingNat f g))
      (BicatOver.comp
        (BicatOver.postComp (BicatOver.tensorRight (braidingOver a) d) (braiding a d))
        (BicatOver.comp (BicatOver.postComp (leftUnitOver a d) (braiding a d))
          (leftUnitorNat (braiding a d))))
      (BicatOver.comp
        (BicatOver.postComp (BicatOver.tensorRight (braidingOver a') d') (braiding a' d'))
        (BicatOver.comp (BicatOver.postComp (leftUnitOver a' d') (braiding a' d'))
          (leftUnitorNat (braiding a' d')))) := by
  rw [tensorRight_eq, tensorRight_eq]
  dsimp only [BicatOver.comp, BicatOver.postComp, leftUnitOver]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_compTensorRight _ _ _
      | exact (isModification.leftUnit_natural _ _).symm
      | exact braidingOver_natural _
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | apply IsCompatible.tensor
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact isCompatible_leftUnitorNat_squares _

end

open BicatOver in
/-- The hexagonator with a unit in the middle lies over the product of the other two factors. -/
theorem isOver_hexagonatorForward_unit (x d : M) :
    IsOver (hexagonatorForward x unit d).hom
      (comp (postComp (middleUnitOver x d) (braiding x d))
        (comp (braidingNat (𝟙 x) (leftUnitor d).hom).symm (leftUnitOver d x)))
      (comp (postComp (BicatOver.tensorRight (braidingOver x) d) (braiding x d))
        (comp (postComp (leftUnitOver x d) (braiding x d)) (leftUnitorNat (braiding x d)))) := by
  have h := isOver_hexagonatorForward_unit_tensor x d
  have hs := hexagonUnitSource_natural (𝟙 x) (leftUnitor d).hom
  have ht := ((isModification.hexagonatorForward_natural (𝟙 x) (𝟙 (unit : M))
    (leftUnitor d).hom).pasteRight (leftUnitorNat (tensorHom (leftUnitor d).hom (𝟙 x)))).trans
      (hexagonUnitTarget_natural (𝟙 x) (leftUnitor d).hom)
  simp only [IsOver] at h ⊢
  simp only [BicatSquare.IsCompatible, Iso.trans_hom, whiskerRightIso_hom] at hs ht h ⊢
  rw [h, ← hs, cancel_mono] at ht
  exact whiskerLeft_injective_of_iso
    ((WeakInverse.tensorLeft x ⟨(λ_ (𝟙 (unit : M))).symm, λ_ _⟩).tensor
      (.ofEquivalence (leftUnitor d))).counit ht

end Canon.SymmetricMonoidalBicategoryData
