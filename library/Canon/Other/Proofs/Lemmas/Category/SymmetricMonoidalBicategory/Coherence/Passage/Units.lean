import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Pentagon
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitPush

/-!
# A factor passes the unit cells

Pushed to the right end, the passages of the unitors on one factor of a product are the
pentagonators with a unit among their factors, so they agree along the unit cells.

## Main results

* `isNatural_pass_leftUnit`, `isNatural_pass_middleUnit`: the agreements along the unit cells.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The left unit is natural in a 1-morphism behind, transposed. -/
theorem isNatural_leftUnit_behind (b : M) {c c' : M} (k : c ⟶ c') :
    IsNatural (u := tensorHom (𝟙 (tensorObj unit b)) k) (v := tensorHom (𝟙 b) k)
      (Iso.symm (elbowExchangeSquare (leftUnitor b).hom k))
      (comp (u := tensorHom (𝟙 (tensorObj unit b)) k) (associatorNatThird unit b k).symm
        (Iso.symm (leftUnitorNat (tensorHom (𝟙 b) k))))
      (leftUnit b c).hom (leftUnit b c').hom := by
  let C := tensorIso (tensorId (unit : M) b) (Iso.refl k)
  have h := (isModification.leftUnit_natural (𝟙 b) k).changeSides C (Iso.refl _)
  have e : changeSides C (Iso.refl _)
      (BicatSquare.tensor (leftUnitorNat (𝟙 b)) (BicatSquare.id k)) =
      elbowExchangeSquare (leftUnitor b).hom k := by
    rw [elbowExchangeSquare, isTransformation.leftUnitorNat_id',
      ← changeSides_refl (BicatSquare.id k), ← tensorIso_refl (𝟙 b) k, ← tensor_changeSides,
      changeSides_changeSides]
    simp only [Iso.symm_self_id, changeSides_refl, Iso.refl_trans]
  rw [e, ← paste_changeSides C (Iso.refl _) (Iso.refl _), ← associatorNatThird_eq,
    changeSides_refl] at h
  have k' := h.isNatural_symm
  rw [paste_symm] at k'
  exact k'

/-- A 2-cell over an object as naturality of squares past the cells over it. -/
theorem isNatural_of_isOver {B : Type u} [Bicategory.{w, v} B] {p₀ p₁ q₀ q₁ T₀ X : B}
    {f : p₀ ⟶ p₁} {A₁ : p₁ ⟶ T₀} {A₀ : p₀ ⟶ q₁} {g₁ : p₀ ⟶ q₀} {g₂ : q₁ ⟶ T₀} {c : q₀ ⟶ X}
    {K : X ⟶ T₀} {l : q₀ ⟶ p₁} {a : q₁ ⟶ X} {W : g₁ ≫ l ≅ f}
    {F : BicatSquare A₀ A₁ f g₂} {C : c ≫ K ≅ l ≫ A₁} {U : a ≫ K ≅ g₂}
    {P : BicatSquare A₀ c g₁ a}
    (h : BicatOver.IsOver P.hom (BicatOver.comp (BicatOver.postComp W A₁) C)
      (BicatOver.comp F.symm U)) :
    IsNatural F (comp P (Iso.symm C : BicatSquare c A₁ l K)) W.inv U.inv := by
  simp only [BicatOver.IsOver] at h
  simp only [IsNatural]
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ W.inv ▷ A₁ ⊗≫ g₁ ◁ C.inv ⊗≫
          (P.hom ▷ K ≫ (α_ A₀ a K).hom ≫ A₀ ◁ U.hom ≫ F.inv) ⊗≫
          F.hom ⊗≫ A₀ ◁ U.inv ⊗≫ 𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ W.inv ▷ A₁ ⊗≫ g₁ ◁ C.inv ⊗≫ P.hom ▷ K ⊗≫
              A₀ ◁ (U.hom ≫ U.inv) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
        _ = 𝟙 _ ⊗≫ W.inv ▷ A₁ ⊗≫ g₁ ◁ C.inv ⊗≫ P.hom ▷ K ⊗≫ A₀ ◁ U.hom ⊗≫
              (F.inv ≫ F.hom) ⊗≫ A₀ ◁ U.inv ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id F]; bicategory
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ W.inv ▷ A₁ ⊗≫ g₁ ◁ (C.inv ≫ C.hom) ⊗≫ W.hom ▷ A₁ ⊗≫ F.hom ⊗≫
          A₀ ◁ U.inv ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (W.inv ≫ W.hom) ▷ A₁ ⊗≫ F.hom ⊗≫ A₀ ◁ U.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A factor passes the left unit cell. -/
theorem isNatural_pass_leftUnit (x b z : M) :
    IsNatural (passMap (leftUnitor b).hom x z)
      (passComp (swapPairForward x unit b z) (unitSecond x b z))
      (tensorHom₂ (𝟙 (𝟙 x)) (leftUnit b z).hom) (leftUnit b (tensorObj x z)).hom := by
  have hL := isCompatible_passMap_hex (leftUnitor b).hom x z
  have hR := (isCompatible_swapPairForward_hex x unit b z).comp
    (isCompatible_unitSecond_hex x b z)
  rw [← comp_paste, ← comp_paste] at hR
  let W := BicatOver.tensorRight (leftUnitOver b z) x
  let p₀ := tensorIso (Iso.refl (𝟙 x)) (leftUnit b z) ≪≫
    (compTensorLeft x (associator unit b z).hom (leftUnitor (tensorObj b z)).hom).symm
  have hβ₀ : IsNatural _ _ _ _ :=
    isTransformation.braidingNat_natural (𝟙 (𝟙 x)) (leftUnit b z).hom
  have hβ := hβ₀.trans
    (IsNatural.inv_cells (isNatural_braidingNat_comp x (associator unit b z).hom
      (leftUnitor (tensorObj b z)).hom))
  have h := IsNatural.congr hL.symm hR.symm (p := p₀.hom)
    (q := (leftUnit b (tensorObj z x)).hom) (by
      refine IsNatural.paste (q := W.inv) ?_
          (isNatural_of_isOver (isOver_pentagonator_leftUnit b z x))
      convert hβ using 1
      · simp [p₀]
      · simp [W]
        erw [← tensor.map₂_comp_assoc]
        simp)
  have k := IsNatural.of_paste_right
    (WeakInverse.tensorLeft b (braidingInverse x z)).unit.symm
    (by
      have ht := isNatural_leftUnit_behind b (braiding x z)
      exact ht) h
  simp only [passComp]
  convert k.trans (isNatural_changeSides _ _ _) using 1
  · exact ((congrArg (· ≫ _) (Iso.trans_hom _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))).symm
  · simp

/-- The middle unit is natural in a 1-morphism behind, transposed. -/
theorem isNatural_rightUnitorInvTensor_behind (b : M) {c c' : M} (k : c ⟶ c') :
    IsNatural (u := tensorHom (𝟙 (tensorObj b unit)) k) (v := tensorHom (𝟙 b) k)
      (Iso.symm (elbowExchangeSquare (rightUnitor b).inv k))
      (comp (u := tensorHom (𝟙 (tensorObj b unit)) k) (associatorNatThird b unit k).symm
        (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (Iso.symm (leftUnitorNat k) :
          BicatSquare (tensorHom (𝟙 unit) k) k _ _)))
      (rightUnitorInvTensor b c).hom (rightUnitorInvTensor b c').hom := by
  let C := tensorIso (tensorId b (unit : M)) (Iso.refl k)
  have h := (rightUnitorInvTensor_natural (𝟙 b) k).changeSides C (Iso.refl _)
  have e : changeSides C (Iso.refl _)
      (BicatSquare.tensor (rightUnitorNat (𝟙 b)).mate (BicatSquare.id k)) =
      elbowExchangeSquare (rightUnitor b).inv k := by
    rw [elbowExchangeSquare, isTransformation.rightUnitorNat_id', mate_changeSides, mate_idSides,
      ← changeSides_refl (BicatSquare.id k), tensor_changeSides, changeSides_changeSides]
    convert changeSides_refl _ using 2
    all_goals
      ext
      simp [C]
      try erw [← tensor.map₂_comp]
      try simp
      try exact tensor.map₂_id _
  rw [e, ← paste_changeSides C (Iso.refl _) (Iso.refl _), ← associatorNatThird_eq,
    changeSides_refl] at h
  have k' := h.isNatural_symm
  rw [paste_symm, tensor_id_left_symm] at k'
  exact k'

/-- A factor passes the middle unit cell. -/
theorem isNatural_pass_middleUnit (x b z : M) :
    IsNatural (passMap (rightUnitor b).inv x z)
      (passComp (swapPairForward x b unit z) (unitFirst x b z))
      (tensorHom₂ (𝟙 (𝟙 x)) (rightUnitorInvTensor b z).hom)
      (rightUnitorInvTensor b (tensorObj x z)).hom := by
  have hL := isCompatible_passMap_hex (rightUnitor b).inv x z
  have hR := (isCompatible_swapPairForward_hex x b unit z).comp
    (isCompatible_unitFirst_hex x b z)
  rw [← comp_paste, ← comp_paste] at hR
  let W := BicatOver.tensorRight (middleUnitOver b z) x
  let p₀ := tensorIso (Iso.refl (𝟙 x)) (rightUnitorInvTensor b z) ≪≫
    (compTensorLeft x (associator b unit z).hom (tensorHom (𝟙 b) (leftUnitor z).hom)).symm
  have hβ₀ : IsNatural _ _ _ _ :=
    isTransformation.braidingNat_natural (𝟙 (𝟙 x)) (rightUnitorInvTensor b z).hom
  have hβ := hβ₀.trans (IsNatural.inv_cells (isNatural_braidingNat_comp x
    (associator b unit z).hom (tensorHom (𝟙 b) (leftUnitor z).hom)))
  have h := IsNatural.congr hL.symm hR.symm (p := p₀.hom)
    (q := (rightUnitorInvTensor b (tensorObj z x)).hom) (by
      refine IsNatural.paste (q := W.inv) ?_
        (isNatural_of_isOver (isOver_pentagonator_middleUnit b z x))
      convert hβ using 1
      · simp [p₀]
      · simp [W]
        erw [← tensor.map₂_comp_assoc]
        simp)
  have k := IsNatural.of_paste_right
    (WeakInverse.tensorLeft b (braidingInverse x z)).unit.symm
    (isNatural_rightUnitorInvTensor_behind b (braiding x z)) h
  simp only [passComp]
  convert k.trans (isNatural_changeSides _ _ _) using 1
  · exact ((congrArg (· ≫ _) (Iso.trans_hom _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))).symm
  · simp

end Canon.SymmetricMonoidalBicategoryData
