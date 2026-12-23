import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Cusp
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairSquare

/-!
# A factor passes a zigzag on the first letter

A factor passes an inserted pair behind another factor and a removed pair in front of one. The
passage of the zigzag on the first factor of a product is the composite of the two, along the
zigzag at the head.

## Main definitions

* `pairSecondBack`: the inverse bracketing of a pair passed with a further exchange behind it.
* `coevUnderPassage`, `evHeadPassage`: the two passages.

## Main results

* `isNatural_pass_zigzagFst`: the passage of a zigzag.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b p p' : M}

/-- An exchange with a pair and a further exchange behind it, with the bracketing undone. -/
abbrev pairSecondBack (x y a b z : M) :
    BicatSquare (swapHead x a (tensorObj b (tensorObj y z)) ≫ tensorHom (𝟙 a) (swapPair x b y z))
      (swapPair x (tensorObj a b) y z)
      (tensorHom (𝟙 x) (associator a b (tensorObj y z)).inv)
      (associator a b (tensorObj y (tensorObj x z))).inv :=
  changeEnds (exchangeRegroup x a _ _) (Iso.refl _)
    (paste (swapPairBack x a b (tensorObj y z))
      (Iso.symm (associatorInvNatThird a b (swapHead x y z)) :
        BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead x y z)))
          (tensorHom (𝟙 (tensorObj a b)) (swapHead x y z)) _ _))

/-- The two passages of a bracketing with a further exchange behind cancel. -/
theorem isNatural_pairSecond_unit (x y a b z : M) :
    IsNatural (passId (swapPair x (tensorObj a b) y z))
      (passComp (pairSecond x y a b z) (pairSecondBack x y a b z))
      (tensorHom₂ (𝟙 (𝟙 x)) (associator a b (tensorObj y z)).unit.hom)
      (associator a b (tensorObj y (tensorObj x z))).unit.hom := by
  have h₁ := (isNatural_changeSides (idSides (swapHead x (tensorObj a b) (tensorObj y z)))
    (tensorId x _).symm (Iso.refl _)).trans (isNatural_swapPair_unit x a b (tensorObj y z))
  have h₁' := h₁.trans ((isNatural_changeSides _ _ _).inv_cells)
  have h₂ := (isCompatible_associatorNatThird a b (swapHead x y z)).isNatural_symm
  rw [paste_symm, show Iso.symm (BicatSquare.id (tensorHom (𝟙 (tensorObj a b)) (swapHead x y z))) =
    idSides (tensorHom (𝟙 (tensorObj a b)) (swapHead x y z)) from by ext; simp] at h₂
  have h := h₁'.paste (t := idSides (tensorHom (𝟙 (tensorObj a b)) (swapHead x y z)))
    (r := (associator a b (tensorObj y (tensorObj x z))).unit.hom)
    (by convert h₂ using 1; simp)
  rw [paste_idSides, comp_paste] at h
  rw [pairSecond, pairSecondBack, passComp_changeEnds, changeEnds_refl]
  refine h.changeSides ?_ (by simp)
  simp
  erw [← tensor.map₂_comp, ← tensor.map₂_comp]
  simp

/-- The bracketing commutes with a 1-morphism on the first member. -/
theorem isNatural_passFirst_forward (g : p ⟶ p') (x b z : M) :
    IsNatural (passComp (passMap (tensorHom g (𝟙 b)) x z) (swapPairForward x p' b z))
      (passComp (swapPairForward x p b z) (passFirst g x b z))
      (tensorHom₂ (𝟙 (𝟙 x)) (associatorNatFirst g b z).hom)
      (associatorNatFirst g b (tensorObj x z)).hom := by
  have h₁ := isNatural_changeSides (swapHeadNat (𝟙 x) (tensorHom g (𝟙 b)) (𝟙 z)) (Iso.refl _)
    (tensorIso (Iso.refl (tensorHom g (𝟙 b))) (tensorId x z))
  rw [← passMap_eq] at h₁
  have k := (((IsNatural.inv_cells (p := Iso.refl _) h₁).comp
      (isNatural_refl (swapPairForward x p' b z))).trans
        (isNatural_swapPairForward_nat g (𝟙 b) x z)).trans
      ((isNatural_refl (swapPairForward x p b z)).comp (isNatural_passFirst g x b z))
  refine k.changeSides ?_ ?_
  · simp
    have e := HomFunctor.tensorComp_natural (𝟙 (𝟙 x)) (𝟙 (associator p b z).hom) (𝟙 (𝟙 x))
      (tensorHom₂ (𝟙 g) (tensorId b z).hom)
    simp [HomFunctor.tensorHom₂_id] at e
    erw [reassoc_of% e, ← tensor.map₂_comp, ← tensor.map₂_comp]
    simp
    erw [← tensor.map₂_comp]
    simp
  · have n := isTransformation.associatorNat_natural (𝟙 g) (𝟙 (𝟙 b)) (tensorId x z).hom
    simp [HomFunctor.tensorHom₂_id] at n ⊢
    have hs : ∀ {u w : tensorObj b (tensorObj x z) ⟶ tensorObj b (tensorObj x z)}
        (A : tensorHom (𝟙 b) (tensorHom (𝟙 x) (𝟙 z)) ⟶ u) (B : u ⟶ w),
        tensorHom₂ (𝟙 g) (A ≫ B) = tensorHom₂ (𝟙 g) A ≫ tensorHom₂ (𝟙 g) B :=
      fun A B => by rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]
    show _ = _ ≫ _ ≫ (associator p b (tensorObj x z)).hom ◁ tensorHom₂ (𝟙 g)
      (tensorHom₂ (𝟙 (𝟙 b)) (tensorId x z).hom ≫ (tensorId b (tensorObj x z)).hom)
    rw [hs]
    rw [Bicategory.whiskerLeft_comp]
    erw [← reassoc_of% n]
    rw [← Bicategory.comp_whiskerRight_assoc]
    erw [← tensor.map₂_comp]
    simp
    erw [tensor.map₂_id]
    simp

/-- A factor passes the middle unit cell. -/
theorem isNatural_pass_middleUnitCancel (x y z : M) :
    IsNatural
      (passComp (passMap (rightUnitor y).hom x z)
        (passComp (swapPairForward x y unit z) (unitFirst x y z)))
      (passId (swapHead x y z)) (tensorHom₂ (𝟙 (𝟙 x)) (middleUnit y z).hom)
      (middleUnit y (tensorObj x z)).hom := by
  rw [← middleUnitOver_cancel, ← middleUnitOver_cancel]
  refine IsNatural.passTrans ((isNatural_pass_middleUnit x y z).passSymm.passWhiskerLeft) ?_
  show IsNatural _ _ (tensorHom₂ (𝟙 (𝟙 x)) (cancelTensorRight (rightUnitor y).unit.symm z).hom) _
  simp only [cancelTensorRight]
  repeat' first
    | with_reducible first
      | exact isNatural_passMap_comp _ _ _ _
      | exact isNatural_passMap_id _ _
      | apply IsNatural.passTransIso
    | exact isNatural_passMap (rightUnitor _).unit.inv _ _

/-- A factor passes an inserted pair behind another factor. -/
abbrev coevUnderPassage (c : unit ⟶ tensorObj a b) (x y z : M) :
    BicatSquare (swapHead x y z)
      (swapHead x y (tensorObj a (tensorObj b z)) ≫ tensorHom (𝟙 y) (swapPair x a b z))
      (tensorHom (𝟙 x) (tensorHom (𝟙 y) (coevHead c z)))
      (tensorHom (𝟙 y) (coevHead c (tensorObj x z))) :=
  changeEnds (whiskerLeftIso _ (tensorId y (tensorObj x z)) ≪≫ ρ_ _) (Iso.refl _)
    (passUnder y (passComp (unitInsertSquare x z :
        BicatSquare (𝟙 (tensorObj x z)) (swapHead x unit z)
          (tensorHom (𝟙 x) (leftUnitor z).inv) (leftUnitor (tensorObj x z)).inv)
      (passComp (passMap c x z) (swapPairForward x a b z))))

/-- A factor passes a removed pair and the exchange behind it. -/
abbrev evHeadPassage (e : tensorObj a b ⟶ unit) (x y z : M) :
    BicatSquare (swapHead x a (tensorObj b (tensorObj y z)) ≫ tensorHom (𝟙 a) (swapPair x b y z))
      (swapHead x y z) (tensorHom (𝟙 x) (evHead e (tensorObj y z)))
      (evHead e (tensorObj y (tensorObj x z))) :=
  passComp (pairSecondBack x y a b z) (passComp (passFirst e x y z) (unitSecond x y z))

/-- A composite of passages behind a factor, with the first end changed. -/
theorem isNatural_passUnder_comp_changeEndsFst {q q' r r' : M} {x : M} {i : tensorObj x p ⟶ p'}
    {j : tensorObj x q ⟶ q'} {k : tensorObj x r ⟶ r'} {f : p ⟶ q} {g : p' ⟶ q'} {f' : q ⟶ r}
    {g' : q' ⟶ r'} (y : M) {i₁ : tensorObj x (tensorObj y p) ⟶ tensorObj y p'}
    (P : swapHead x y p ≫ tensorHom (𝟙 y) i ≅ i₁)
    (s : BicatSquare i j (tensorHom (𝟙 x) f) g) (s' : BicatSquare j k (tensorHom (𝟙 x) f') g') :
    IsNatural (passComp (changeEnds P (Iso.refl _) (passUnder y s)) (passUnder y s'))
      (changeEnds P (Iso.refl _) (passUnder y (passComp s s')))
      (tensorHom₂ (𝟙 (𝟙 x)) (compTensorLeft y f f').hom) (compTensorLeft y g g').hom := by
  have h := (isNatural_passUnder_comp y s s').changeEnds P (Iso.refl _)
  rw [← passComp_changeEnds _ (Iso.refl _), changeEnds_refl] at h
  exact h

/-- A factor passes a removed and an inserted unit behind another factor. -/
theorem isNatural_unitFirst_unitInsert (x y z : M) :
    IsNatural
      (passComp (unitFirst x y z)
        (changeEnds (whiskerLeftIso _ (tensorId y (tensorObj x z)) ≪≫ ρ_ _) (Iso.refl _)
          (passUnder y (unitInsertSquare x z :
            BicatSquare (𝟙 (tensorObj x z)) (swapHead x unit z)
              (tensorHom (𝟙 x) (leftUnitor z).inv) (leftUnitor (tensorObj x z)).inv))))
      (passId (swapHead x y (tensorObj unit z) ≫ tensorHom (𝟙 y) (swapHead x unit z)))
      (tensorHom₂ (𝟙 (𝟙 x))
        (WeakInverse.tensorLeft y (.ofEquivalence (leftUnitor z))).unit.symm.hom)
      (WeakInverse.tensorLeft y (.ofEquivalence (leftUnitor (tensorObj x z)))).unit.symm.hom := by
  rw [unitFirst, passComp_changeEnds, changeEnds_refl]
  have h₁ := (isCompatible_swapUnitSquare_insert x z).isNatural_symm
  rw [paste_symm, show Iso.symm (BicatSquare.id (swapHead x unit z)) =
    idSides (swapHead x unit z) from by ext; simp] at h₁
  have h₂ : IsNatural (passComp (Iso.symm (swapUnitSquare x z) :
        BicatSquare (swapHead x unit z) (𝟙 (tensorObj x z))
          (tensorHom (𝟙 x) (leftUnitor z).hom) (leftUnitor (tensorObj x z)).hom)
      (unitInsertSquare x z))
      (passId (swapHead x unit z)) (tensorHom₂ (𝟙 (𝟙 x)) (leftUnitor z).unit.symm.hom)
      (leftUnitor (tensorObj x z)).unit.symm.hom :=
    h₁.changeSides (by simp) (by simp)
  simp only [Iso.trans_symm, Iso.symm_symm_eq]
  exact (((isNatural_passUnder_comp y _ _).passTransIso
    (IsNatural.passUnderIso y h₂)).passTransIso (isNatural_passUnder_id y _))

set_option maxHeartbeats 1600000 in
/-- A factor passes a zigzag at the head on the first letter. -/
theorem isNatural_pass_zigzagFst (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) (x z : M) :
    IsNatural (passComp (coevUnderPassage c x a z) (evHeadPassage e x a z))
      (passMap (zigzagFst e c) x z)
      (tensorHom₂ (𝟙 (𝟙 x)) (zigzagFstHead e c z).hom)
      (zigzagFstHead e c (tensorObj x z)).hom := by
  simp only [zigzagFstHead, tensorLeftUnitorInv, pentagonatorMixed, comp₅TensorRight,
    comp₃TensorRight, comp₃TensorLeft, bicategoricalIsoComp,
    BicategoricalCoherence.iso]
  repeat' first
    | with_reducible first
      | exact isNatural_passUnder_comp_changeEndsFst _ _ _ _
      | apply isNatural_passUnder_comp
      | exact isNatural_unitFirst_unitInsert _ _ _
      | exact isNatural_pass_middleUnitCancel _ _ _
      | exact isNatural_passMap_comp _ _ _ _
      | exact isNatural_passMap_id _ _
      | exact isNatural_passUnder_forward _ _ _ _
      | exact isNatural_passFirst_forward _ _ _ _
      | exact isNatural_pass_leftUnit _ _ _
      | exact isNatural_pass_pentagonator _ _ _ _ _
      | exact isNatural_swapPair_counit _ _ _ _
      | exact isNatural_swapPair_unit _ _ _ _
      | exact isNatural_pairSecond_unit _ _ _ _ _
      | apply isNatural_pass_isoRefl
      | apply isNatural_passComp_id
      | apply isNatural_passId_comp
      | apply isNatural_passComp_assoc
      | apply IsNatural.passWhiskerLeftIso
      | apply IsNatural.passWhiskerRightIso
      | apply IsNatural.passTransIso
      | apply IsNatural.passSymm
    | exact isNatural_passMap (associator _ _ _).counit.hom _ _

end Canon.SymmetricMonoidalBicategoryData
