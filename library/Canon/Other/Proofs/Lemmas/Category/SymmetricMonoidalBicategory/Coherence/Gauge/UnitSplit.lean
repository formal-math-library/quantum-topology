import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.BlockOrder
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.UnitCancel
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Units

/-!
# An inserted unit passes a product as it passes both factors

When a pair passes the unit and a further factor, splitting the pair first and the unit product
first agree. All but one of the faces are then unitor cells, so the last is one as well.

## Main definitions

* `unitRemoveBraiding`: an exchange with the unit and a braiding, with the unit removed.

## Main results

* `isNatural_hexagonSquare_unit`: it is the naturality of the braiding at the left unitor.
* `unitRemovalSplits`, `unitPassSplits`: a unit passes a product as it passes both factors.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- An exchange with the unit and a braiding, with the unit removed. -/
abbrev unitRemoveBraiding (x d : M) :
    BicatSquare (swapHead x unit d ≫ tensorHom (𝟙 unit) (braiding x d)) (braiding x d)
      (tensorHom (𝟙 x) (leftUnitor d).hom) (leftUnitor (tensorObj d x)).hom :=
  BicatSquare.changeEnds (Iso.refl _) (λ_ _)
    (BicatSquare.paste (unitRemoveSquare x d)
      (Iso.symm (leftUnitorNat (braiding x d)) :
        BicatSquare (tensorHom (𝟙 unit) (braiding x d)) (braiding x d) _ _))

/-- The braiding with a product led by the unit, with the unit removed after the hexagon. -/
theorem isNatural_hexagonSquare_unit (x d : M) :
    IsNatural (BicatSquare.comp (hexagonSquare x unit d) (unitRemoveBraiding x d))
      (braidingNat (𝟙 x) (leftUnitor d).hom) (λ_ _).hom (leftUnit d x).inv := by
  have h := isCompatible_swapUnitSquare_hex x d
  simp only [BicatSquare.IsCompatible, BicatSquare.IsNatural, leftUnitSquare,
    hexagonSquare, unitRemoveBraiding, unitRemoveSquare] at h ⊢
  generalize swapUnitSquare x d = S at h ⊢
  generalize leftUnitorNat (braiding x d) = n at h ⊢
  generalize braidingNat (𝟙 x) (leftUnitor d).hom = N at h ⊢
  generalize leftUnit d x = L at h ⊢
  generalize hexagonExchange x unit d = H at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ (((α_ _ _ _).inv ≫ S.inv ▷ braiding x d ≫ (α_ _ _ _).hom ≫
            swapHead x unit d ◁ n.inv ≫ (α_ _ _ _).inv) ≫
          H.hom ▷ (leftUnitor (tensorObj d x)).hom) ⊗≫
          braiding x (tensorObj unit d) ◁ L.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ N.hom ⊗≫ braiding x (tensorObj unit d) ◁ (L.hom ≫ L.inv) ⊗≫ 𝟙 _ := by
      rw [← h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A factor tensored on the left of composed squares. -/
theorem isNatural_tensorLeft_comp (x : M) {a a' a'' b b' b'' : M} {u : a ⟶ b} {v : a' ⟶ b'}
    {w₀ : a'' ⟶ b''} {f : a ⟶ a'} {f' : a' ⟶ a''} {g : b ⟶ b'} {g' : b' ⟶ b''}
    (s : BicatSquare u v f g) (t : BicatSquare v w₀ f' g') :
    IsNatural
      (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 x)) s)
        (BicatSquare.tensor (BicatSquare.id (𝟙 x)) t))
      (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (BicatSquare.comp s t))
      (compTensorLeft x f f').hom (compTensorLeft x g g').hom := by
  have h₀ : IsNatural (BicatSquare.comp (BicatSquare.id (𝟙 x)) (BicatSquare.id (𝟙 x)))
      (BicatSquare.id (𝟙 x)) (λ_ (𝟙 x)).hom (λ_ (𝟙 x)).hom := by
    simp [BicatSquare.IsNatural, unitors_equal]
  have h := h₀.tensor (isNatural_refl (BicatSquare.comp s t))
  rw [BicatSquare.tensor_comp] at h
  convert (isNatural_changeSides _ _ _).trans h using 1 <;> simp

/-- The unit removed from both factors of a pair, with the pair braided. -/
abbrev unitRemoveExchanges (a b d : M) :
    BicatSquare
      (tensorHom (𝟙 a) (swapHead b unit d ≫ tensorHom (𝟙 unit) (braiding b d)) ≫
        swapPair a unit d b)
      (tensorHom (𝟙 a) (braiding b d) ≫ swapHead a d b)
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor d).hom))
      (leftUnitor (tensorObj d (tensorObj a b))).hom :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (unitRemoveBraiding b d))
    (unitSecond a d b)

/-- Removing the unit behind the second splitting is the passage of the unitor. -/
theorem isNatural_exchangesBlock_unit (a b d : M) :
    IsNatural (BicatSquare.comp (exchangesBlock a b unit d) (unitRemoveExchanges a b d))
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (braidingNat (𝟙 b) (leftUnitor d).hom))
        (passMap (leftUnitor d).hom a b))
      ((compTensorLeft a _ _).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (λ_ _).hom)
      (leftUnit d (tensorObj a b)).inv := by
  unfold exchangesBlock unitRemoveExchanges
  rw [← BicatSquare.comp_paste]
  have h₁ := (isNatural_tensorLeft_comp a (hexagonSquare b unit d) (unitRemoveBraiding b d)).trans
    ((isNatural_refl (BicatSquare.id (𝟙 a))).tensor (isNatural_hexagonSquare_unit b d))
  have h₂ := (isNatural_changeSides
      (BicatSquare.comp (swapPairForward a unit d b) (unitSecond a d b))
      (compTensorLeft a _ _) (Iso.refl _)).trans
    (IsNatural.passInv (isNatural_pass_leftUnit a d b))
  refine h₁.paste ?_
  convert h₂ using 1
  simp

/-- The two exchanges of a product are natural at the left unitor of the factor. -/
theorem isNatural_shiftSquare_unit (a b d : M) :
    IsNatural
      (BicatSquare.comp (shiftSquare a b (tensorObj unit d))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (braidingNat (𝟙 b) (leftUnitor d).hom))
          (passMap (leftUnitor d).hom a b)))
      (BicatSquare.comp (braidingNat (𝟙 (tensorObj a b)) (leftUnitor d).hom) (shiftSquare a b d))
      (associatorNatThird a b (leftUnitor d).hom).inv ((λ_ _).hom ≫ (ρ_ _).inv) := by
  let l := (leftUnitor d).hom
  let T := BicatSquare.tensor (BicatSquare.id (𝟙 a)) (braidingNat (𝟙 b) l)
  have h := IsCompatible.rotate (shiftSquare_natural (𝟙 a) (𝟙 b) l)
  have hp : IsNatural (BicatSquare.paste T (swapHeadNat (𝟙 a) l (𝟙 b)))
      (BicatSquare.paste T (passMap l a b)) (𝟙 _)
      (tensorHom₂ (𝟙 l) (tensorId a b).hom) := by
    refine (isNatural_refl T).paste ?_
    rw [passMap_eq]
    exact isNatural_changeSides _ _ _
  have hβ : IsNatural (braidingNat (tensorHom (𝟙 a) (𝟙 b)) l)
      (braidingNat (𝟙 (tensorObj a b)) l) (tensorHom₂ (tensorId a b).hom (𝟙 l))
      (tensorHom₂ (𝟙 l) (tensorId a b).hom) :=
    isTransformation.braidingNat_natural (tensorId a b).hom (𝟙 l)
  have k := ((((isNatural_refl _).comp (IsNatural.inv_cells (p := Iso.refl _)
      (q := tensorIso (Iso.refl l) (tensorId a b)) hp)).trans h).trans
    (hβ.comp (isNatural_refl _)))
  convert k using 1
  all_goals simp [associatorNatThird, l]
  erw [← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _)]
  simp [HomFunctor.tensorHom₂_id]

/-- Removing the unit from both factors, with the pair braided. -/
theorem isCompatible_unitRemovePull (a b d : M) :
    IsCompatible
      (BicatSquare.paste (unitRemovePull a b d)
        (Iso.symm (leftUnitorNat (tensorHom (𝟙 a) (braiding b d) ≫ swapHead a d b)) :
          BicatSquare (tensorHom (𝟙 unit) (tensorHom (𝟙 a) (braiding b d) ≫ swapHead a d b))
            (tensorHom (𝟙 a) (braiding b d) ≫ swapHead a d b) _ _))
      (unitRemoveExchanges a b d) (pullExchangesIso a b unit d) (λ_ _) := by
  let A := BicatSquare.tensor (BicatSquare.id (𝟙 a)) (unitRemoveSquare b d)
  let Lβ : BicatSquare (tensorHom (𝟙 unit) (braiding b d)) (braiding b d) _ _ :=
    Iso.symm (leftUnitorNat (braiding b d))
  let A₁ := BicatSquare.tensor (BicatSquare.id (𝟙 a)) Lβ
  let L₁ : BicatSquare (tensorHom (𝟙 unit) (tensorHom (𝟙 a) (braiding b d)))
      (tensorHom (𝟙 a) (braiding b d)) _ _ :=
    Iso.symm (leftUnitorNat (tensorHom (𝟙 a) (braiding b d)))
  let L₂ : BicatSquare (tensorHom (𝟙 unit) (swapHead a d b)) (swapHead a d b) _ _ :=
    Iso.symm (leftUnitorNat (swapHead a d b))
  have hL : IsCompatible (BicatSquare.paste L₁ L₂)
      (Iso.symm (leftUnitorNat (tensorHom (𝟙 a) (braiding b d) ≫ swapHead a d b)) :
        BicatSquare (tensorHom (𝟙 unit) (tensorHom (𝟙 a) (braiding b d) ≫ swapHead a d b))
          (tensorHom (𝟙 a) (braiding b d) ≫ swapHead a d b) _ _)
      (compTensorLeft unit _ _) (Iso.refl _) := by
    rw [isTransformation.leftUnitorNat_comp']
    have k := (BicatSquare.isNatural_changeSides
      (BicatSquare.comp (leftUnitorNat (tensorHom (𝟙 a) (braiding b d)))
        (leftUnitorNat (swapHead a d b))) (compTensorLeft unit _ _) (Iso.refl _)).isCompatible_symm
    rw [BicatSquare.comp_symm] at k
    exact k
  have hK : IsCompatible (BicatSquare.paste (unitRemoveSquare a (tensorObj b d)) L₁)
      (BicatSquare.paste A₁ (unitRemoveSquare a (tensorObj d b)))
      (Iso.symm (swapHeadNat (𝟙 a) (𝟙 unit) (braiding b d)))
      (λ_ _ ≪≫ (ρ_ _).symm) := by
    refine IsNatural.isCompatible_paste ?_
    have h := (swapHeadLeftUnitor_natural (𝟙 a) (braiding b d)).isNatural_symm
    rw [BicatSquare.paste_symm, tensor_id_left_symm] at h
    convert (isNatural_comp_idSides A₁).trans h.inv_cells using 1
    all_goals simp [unitRemoveSquare, swapUnitSquare]
  have h := ((isCompatible_changeEnds (Iso.refl _) (idTensorComp a (tensorObj b d))
      (BicatSquare.paste A (unitRemoveSquare a (tensorObj b d)))).symm.paste hL.symm).trans
    ((isCompatible_paste_assoc A _ _).trans
      ((((isCompatible_paste_assoc (unitRemoveSquare a (tensorObj b d)) L₁ L₂).symm.trans
          ((hK.pasteRight L₂).trans
            (isCompatible_paste_assoc A₁ (unitRemoveSquare a (tensorObj d b)) L₂))).pasteLeft
          A).trans
        ((isCompatible_paste_assoc A A₁ _).symm.trans
          (((isCompatible_compTensorLeft (𝟙 a) (unitRemoveSquare b d) Lβ).trans
            ((isCompatible_refl _).tensor (isCompatible_changeEnds (Iso.refl _) (λ_ _) _))).paste
            (isCompatible_changeEnds (Iso.refl _) (λ_ _)
              (BicatSquare.paste (unitRemoveSquare a (tensorObj d b)) L₂))))))
  convert h using 1
  · simp only [pullExchangesIso, tensorIso_refl, Iso.trans_refl]
    generalize swapHeadNat (𝟙 a) (𝟙 (unit : M)) (braiding b d) = n
    generalize compTensorLeft (unit : M) (tensorHom (𝟙 a) (braiding b d)) _ = c₁
    generalize compTensorLeft a (swapHead b unit d) _ = c₂
    ext
    dsimp only [whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.refl, Iso.symm]
    bicategory
  · ext
    have k := compTensorLeft_id_comp a (braiding b d)
    dsimp only [whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.refl, Iso.symm, idTensorComp,
      Iso.prod_hom, PrelaxFunctor.map₂Iso_hom]
    generalize (compTensorLeft a (𝟙 (tensorObj b d)) (braiding b d)).hom = c at k ⊢
    generalize (tensorId a (tensorObj b d)).inv = e at k ⊢
    change _ ≫ c ≫ SymmetricMonoidalBicategoryData.tensor.map₂
      (𝟙 (𝟙 a) ×ₘ (λ_ (braiding b d)).hom) = _ at k
    symm
    calc
      _ = 𝟙 _ ⊗≫ (e ▷ tensorHom (𝟙 a) (braiding b d) ≫ c ≫
            SymmetricMonoidalBicategoryData.tensor.map₂
              (𝟙 (𝟙 a) ×ₘ (λ_ (braiding b d)).hom)) ▷ swapHead a d b ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [k]; bicategory

/-- The unitor squares commute with a square. -/
theorem isNatural_leftUnitorNat_square {a a' b b' : M} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'}
    {g : b ⟶ b'} (s : BicatSquare u v f g) :
    IsNatural
      (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 (unit : M))) s)
        (Iso.symm (leftUnitorNat v) : BicatSquare (tensorHom (𝟙 unit) v) v _ _))
      (BicatSquare.comp (Iso.symm (leftUnitorNat u) : BicatSquare (tensorHom (𝟙 unit) u) u _ _) s)
      (leftUnitorNat f).hom (leftUnitorNat g).hom := by
  have h := isCompatible_leftUnitorNat_squares s
  simp only [BicatSquare.IsCompatible, BicatSquare.IsNatural] at h ⊢
  generalize leftUnitorNat u = nu at h ⊢
  generalize leftUnitorNat v = nv at h ⊢
  generalize leftUnitorNat f = nf at h ⊢
  generalize leftUnitorNat g = ng at h ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 (unit : M))) s = T at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 unit) f ◁ nv.inv ⊗≫
          (((α_ _ _ _).inv ≫ T.hom ▷ (leftUnitor b').hom ≫ (α_ _ _ _).hom ≫
              tensorHom (𝟙 unit) u ◁ ng.hom ≫ (α_ _ _ _).inv)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 unit) f ◁ nv.inv ⊗≫
          (((α_ _ _ _).inv ≫ T.hom ▷ (leftUnitor b').hom ≫ (α_ _ _ _).hom ≫
              tensorHom (𝟙 unit) u ◁ ng.hom ≫ (α_ _ _ _).inv) ≫ nu.hom ▷ g) ⊗≫
          nu.inv ▷ g ⊗≫ 𝟙 _ := by
      simp only [Category.assoc]
      symm
      calc
        _ = 𝟙 _ ⊗≫ tensorHom (𝟙 unit) f ◁ nv.inv ⊗≫
              (((α_ _ _ _).inv ≫ T.hom ▷ (leftUnitor b').hom ≫ (α_ _ _ _).hom ≫
                  tensorHom (𝟙 unit) u ◁ ng.hom ≫ (α_ _ _ _).inv)) ⊗≫
              (nu.hom ≫ nu.inv) ▷ g ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 unit) f ◁ (nv.inv ≫ nv.hom) ⊗≫
          (nf.hom ▷ v ≫ (α_ _ _ _).hom ≫ (leftUnitor a).hom ◁ s.hom ≫ (α_ _ _ _).inv) ⊗≫
          nu.inv ▷ g ⊗≫ 𝟙 _ := by
      rw [← h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The braiding of the product of a pair, followed by the two splittings with the unit
removed. -/
theorem isNatural_blockPullShift_unit (a b d : M) :
    IsNatural
      (BicatSquare.comp (blockPullShift a b unit d) (unitRemoveExchanges a b d))
      (BicatSquare.comp (unitRemoveBraiding (tensorObj a b) d) (shiftSquare a b d))
      (associatorNatThird a b (leftUnitor d).hom).inv
      ((tensorId unit _).hom ▷ _ ≫ (λ_ _).hom ≫ (ρ_ _).inv) := by
  let H := hexagonSquare (tensorObj a b) unit d
  let U := unitRemoveExchanges a b d
  let S := shiftSquare a b d
  have k := (IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
      (isNatural_comp_assoc H (blockPullShift a b unit d) U)).trans
    (((isNatural_blockOrder a b unit d).comp (isNatural_refl U)).trans
      ((isNatural_comp_assoc _ _ U).trans
        (((isNatural_refl (shiftSquare a b (tensorObj unit d))).comp
            (isNatural_exchangesBlock_unit a b d)).trans
          ((isNatural_shiftSquare_unit a b d).trans
            (((IsNatural.inv_cells (p := λ_ _) (q := (leftUnit d (tensorObj a b)).symm)
                  (isNatural_hexagonSquare_unit (tensorObj a b) d)).comp (isNatural_refl S)).trans
              (isNatural_comp_assoc H (unitRemoveBraiding (tensorObj a b) d) S))))))
  refine IsNatural.of_comp_left (s := H) (λ_ (𝟙 _)) ?_
  convert k using 1
  · have e := compTensorLeft_id_comp a (tensorHom (𝟙 b) (leftUnitor d).hom)
    generalize associatorNatThird a b (leftUnitor d).hom = N
    generalize compTensorLeft a (𝟙 (tensorObj b (tensorObj unit d)))
      (tensorHom (𝟙 b) (leftUnitor d).hom) = C at e ⊢
    generalize tensorHom₂ (𝟙 (𝟙 a)) (λ_ (tensorHom (𝟙 b) (leftUnitor d).hom)).hom = T at e ⊢
    dsimp only [blockOrderSides, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm]
    generalize (tensorId a (tensorObj b (tensorObj (unit : M) d))).inv = I at e ⊢
    symm
    calc
      _ = 𝟙 _ ⊗≫ (associator a b (tensorObj unit d)).hom ◁ (I ▷ _ ≫ C.hom ≫ T) ⊗≫
            N.inv ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [e]; bicategory
  · generalize leftUnit d (tensorObj a b) = L
    dsimp only [blockOrderEnds, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm]
    generalize (tensorId (unit : M) (tensorObj d (tensorObj a b))).hom = I
    symm
    calc
      _ = 𝟙 _ ⊗≫ (associator unit d (tensorObj a b)).hom ◁
              I ▷ (leftUnitor (tensorObj d (tensorObj a b))).hom ⊗≫
            (L.inv ≫ L.hom) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A removed unit passes a product as it passes both factors. -/
theorem unitRemovalSplits (a b z : M) : UnitRemovalSplits a b z := by
  have cA := (isCompatible_changeEnds (Iso.refl _) (pullExchangesIso a b unit z)
    (BicatSquare.paste (blockPull unit a b z)
      (BicatSquare.tensor (BicatSquare.id (𝟙 unit)) (shiftSquare a b z)))).comp
        (isCompatible_unitRemovePull a b z)
  have cB := (isCompatible_changeEnds (Iso.refl _) (λ_ _)
    (BicatSquare.paste (unitRemoveSquare (tensorObj a b) z)
      (Iso.symm (leftUnitorNat (braiding (tensorObj a b) z)) :
        BicatSquare (tensorHom (𝟙 unit) (braiding (tensorObj a b) z)) (braiding (tensorObj a b) z)
          _ _))).comp (isCompatible_id_paste (shiftSquare a b z))
  rw [← BicatSquare.comp_paste] at cA cB
  have h := IsNatural.congr cA.symm cB.symm (isNatural_blockPullShift_unit a b z)
  have ht := isNatural_leftUnitorNat_square (shiftSquare a b z)
  rw [show (leftUnitorNat (𝟙 (tensorObj z (tensorObj a b)))).hom =
      (tensorId unit _).hom ▷ _ ≫ (λ_ _).hom ≫ (ρ_ _).inv by
    rw [isTransformation.leftUnitorNat_id]; simp] at ht
  exact IsNatural.of_paste_right
    ((WeakInverse.tensorLeft a (braidingInverse b z)).comp (swapHeadInverse a z b)).unit.symm
    ht h

/-- An inserted unit passes a product as it passes both factors. -/
theorem unitPassSplits (a b z : M) : UnitPassSplits a b z :=
  unitPassSplits_of_removal (unitRemovalSplits a b z)

end Canon.SymmetricMonoidalBicategoryData
