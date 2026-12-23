/-
Laws of 2-morphisms of a dicategory object beside identities.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Whiskers
import Canon.Lemmas.StatementNotions.Interchange
import Canon.StatementNotions.Dicategory.Passes

/-!
# Laws of identities beside a 2-morphism

Between cells with given ends, the coherence of a dicategory object that involves an identity beside
a 2-morphism reads as equations in the bicategories of morphisms.

## Main results

* `StatementNotions.HomBicategory.idBeside_comp`, `StatementNotions.HomBicategory.besideId_comp`:
  composites beside the identity of a 1-morphism.
* `StatementNotions.HomBicategory.passLeft_naturality`,
  `StatementNotions.HomBicategory.passRight_naturality`: naturality.
* `StatementNotions.HomBicategory.passLeft_id`, `StatementNotions.HomBicategory.passRight_id`:
  identities.
* `StatementNotions.HomBicategory.passLeft_comp`, `StatementNotions.HomBicategory.passRight_comp`:
  composites.
-/

universe u v

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

attribute [local instance] TwoCell.category

open TwoCell

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}
  {D D' D'' : HomBicategory C a b} {F F' F'' : HomBicategory C b c}

/-! ### Identities of 1-morphisms -/

/-- A 2-morphism beside an identity on its left is natural. -/
theorem idBeside_naturality (D : HomBicategory C a b) {k k' : F ⟶ F'} (g : k ⟶ k') :
    besideMap (𝟙 (𝟙 D)) g ≫ (idBeside D k').hom = (idBeside D k).hom ≫ whiskerLMap D g := by
  simp only [besideMap, idBeside, whiskerRMap_id, id_whiskerRight, Category.id_comp,
    Iso.trans_hom, whiskerRightIso_hom, Category.assoc, whisker_exchange_assoc,
    ← leftUnitor_naturality]

/-- A 2-morphism beside an identity on its right is natural. -/
theorem besideId_naturality {h h' : D ⟶ D'} (f : h ⟶ h') (F : HomBicategory C b c) :
    besideMap f (𝟙 (𝟙 F)) ≫ (besideId h' F).hom = (besideId h F).hom ≫ whiskerRMap f F := by
  simp only [besideMap, besideId, whiskerLMap_id, whiskerLeft_id, Category.comp_id,
    Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, ← whisker_exchange_assoc,
    ← rightUnitor_naturality]

/-- Two identities side by side are an identity in one way. -/
theorem besideId_id (D : HomBicategory C a b) (F : HomBicategory C b c) :
    (besideId (𝟙 D) F).hom ≫ (expandR D F).hom = (idBeside D (𝟙 F)).hom ≫ (expandL D F).hom := by
  simp only [besideId, idBeside, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, ← leftUnitor_naturality, ← rightUnitor_naturality, whisker_exchange_assoc,
    unitors_equal]

/-- A composite beside an identity on its left. -/
theorem idBeside_comp (D : HomBicategory C a b) (h : F ⟶ F') (k : F' ⟶ F'') :
    (besideMap (ρ_ (𝟙 D)).inv (𝟙 (h ≫ k)) ≫
      (interchange (dewhiskerR (𝟙 D) (𝟙 D) F) (dewhiskerL D h k) (switch (𝟙 D) h)).hom) ≫
        (idBeside D h).hom ▷ beside (𝟙 D) k ≫ whiskerL D h ◁ (idBeside D k).hom =
      (idBeside D (h ≫ k)).hom ≫ (dewhiskerL D h k).hom := by
  have := interchange_id_left (expandR D F) (expandR D F') _ (dewhiskerR (𝟙 D) (𝟙 D) F)
    (dewhiskerR_leftUnitor (𝟙 D) F) (dewhiskerL D h k) (switch (𝟙 D) h) (switch_id_left D h)
  have e : whiskerRMap (ρ_ (𝟙 D)).inv F ▷ whiskerL D (h ≫ k) ≫
      whiskerRMap (λ_ (𝟙 D)).hom F ▷ whiskerL D (h ≫ k) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← whiskerRMap_comp, unitors_equal, Iso.inv_hom_id, whiskerRMap_id,
      id_whiskerRight]
  rw [besideMap, whiskerLMap_id, whiskerLeft_id, Category.comp_id, Category.assoc]
  refine (congrArg _ this).trans ?_
  rw [reassoc_of% e]
  rfl

/-- A composite beside an identity on its right. -/
theorem besideId_comp (h : D ⟶ D') (k : D' ⟶ D'') (F : HomBicategory C b c) :
    (besideMap (𝟙 (h ≫ k)) (λ_ (𝟙 F)).inv ≫
      (interchange (dewhiskerR h k F) (dewhiskerL D'' (𝟙 F) (𝟙 F)) (switch k (𝟙 F))).hom) ≫
        (besideId h F).hom ▷ beside k (𝟙 F) ≫ whiskerR h F ◁ (besideId k F).hom =
      (besideId (h ≫ k) F).hom ≫ (dewhiskerR h k F).hom := by
  have := interchange_id_right (expandL D' F) (expandL D'' F) _ (dewhiskerR h k F)
    (dewhiskerL D'' (𝟙 F) (𝟙 F)) (dewhiskerL_rightUnitor D'' (𝟙 F)) (switch k (𝟙 F))
    (switch_id_right k F)
  have e : whiskerR (h ≫ k) F ◁ whiskerLMap D'' (λ_ (𝟙 F)).inv ≫
      whiskerR (h ≫ k) F ◁ whiskerLMap D'' (ρ_ (𝟙 F)).hom = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLMap_comp, ← unitors_equal, Iso.inv_hom_id, whiskerLMap_id,
      whiskerLeft_id]
  rw [besideMap, whiskerRMap_id, id_whiskerRight, Category.id_comp, Category.assoc]
  refine (congrArg _ this).trans ?_
  rw [reassoc_of% e]
  rfl

/-! ### The passes are those of the dicategory object -/

/-- The left pass is that of the dicategory object. -/
theorem isEqUpTo_passLeft (h : D ⟶ D') {h' : C.C₂.carrier} (hh : h.1 = h') :
    IsEqUpTo (passLeft h).hom.1 (C.passL h').hom := by
  subst hh
  exact isEqUpTo_isoMk ..

/-- The right pass is that of the dicategory object. -/
theorem isEqUpTo_passRight (h : D ⟶ D') {h' : C.C₂.carrier} (hh : h.1 = h') :
    IsEqUpTo (passRight h).hom.1 (C.passR h').hom := by
  subst hh
  exact isEqUpTo_isoMk ..

/-! ### Naturality -/

/-- The left pass is natural. -/
theorem passLeft_naturality {h k : D ⟶ D'} (f : h ⟶ k) :
    whiskerLMap (idOne C a) f ▷ leftOne D' ≫ (passLeft k).hom =
      (passLeft h).hom ≫ leftOne D ◁ f := by
  have := naturality_of_isTwoIso C.passL_isTwoIso f.1
  refine hom_ext (.trans (isEqUpTo_comp ?_ (isEqUpTo_passLeft k rfl))
    ((isEqUpTo_of_eq this).trans (isEqUpTo_comp (isEqUpTo_passLeft h rfl) ?_).symm))
  · exact isEqUpTo_vcompMap
      ((isEqUpTo_strictPullback (F := C.t₀.toFunctor) (G := (C.s₁ ≫ C.s₀).toFunctor)
        (((f.2.1.map C.s₀.toFunctor).map C.id₁.toFunctor).isEqUpTo'
          (congrArg C.idCell₁ (D.2.1.symm.trans (congrArg C.src₀ h.2.1.symm))))
        (isEqUpTo_refl f.1)).map C.whiskerL.toFunctor)
      ((f.2.2.map C.leftId.toFunctor).isEqUpTo' (congrArg C.leftIdCell h.2.2.symm))
  · exact isEqUpTo_vcompMap
      ((f.2.1.map C.leftId.toFunctor).isEqUpTo' (congrArg C.leftIdCell h.2.1.symm))
      (isEqUpTo_refl f.1)

/-- The right pass is natural. -/
theorem passRight_naturality {h k : D ⟶ D'} (f : h ⟶ k) :
    whiskerRMap f (idOne C b) ▷ rightOne D' ≫ (passRight k).hom =
      (passRight h).hom ≫ rightOne D ◁ f := by
  have := naturality_of_isTwoIso C.passR_isTwoIso f.1
  refine hom_ext (.trans (isEqUpTo_comp ?_ (isEqUpTo_passRight k rfl))
    ((isEqUpTo_of_eq this).trans (isEqUpTo_comp (isEqUpTo_passRight h rfl) ?_).symm))
  · exact isEqUpTo_vcompMap
      ((isEqUpTo_strictPullback (F := (C.t₁ ≫ C.t₀).toFunctor) (G := C.s₀.toFunctor)
        (isEqUpTo_refl f.1) (((f.2.2.map C.t₀.toFunctor).map C.id₁.toFunctor).isEqUpTo'
          (congrArg C.idCell₁ (D'.2.2.symm.trans (congrArg C.tgt₀ h.2.2.symm))))).map
            C.whiskerR.toFunctor)
      ((f.2.2.map C.rightId.toFunctor).isEqUpTo' (congrArg C.rightIdCell h.2.2.symm))
  · exact isEqUpTo_vcompMap
      ((f.2.1.map C.rightId.toFunctor).isEqUpTo' (congrArg C.rightIdCell h.2.1.symm))
      (isEqUpTo_refl f.1)

/-! ### Identities -/

/-- The left pass at an identity. -/
theorem passLeft_id (D : HomBicategory C a b) :
    (passLeft (𝟙 D)).hom ≫ (ρ_ (leftOne D)).hom =
      (expandL (idOne C a) D).hom ▷ leftOne D ≫ (λ_ (leftOne D)).hom := by
  have := C.pass.passL_id D.1
  exact hom_ext (.trans (isEqUpTo_glue (isEqUpTo_passLeft _ rfl) (isEqUpTo_bottomId _))
    ((isEqUpTo_of_agree this).trans (isEqUpTo_glue (isEqUpTo_vcompMap_id
      (isEqUpTo_expandL (idOne C a) D (congrArg C.idCell₁ D.2.1.symm) rfl) rfl)
        (isEqUpTo_topId (leftOne D))).symm))

/-- The right pass at an identity. -/
theorem passRight_id (D : HomBicategory C a b) :
    (passRight (𝟙 D)).hom ≫ (ρ_ (rightOne D)).hom =
      (expandR D (idOne C b)).hom ▷ rightOne D ≫ (λ_ (rightOne D)).hom := by
  have := C.pass.passR_id D.1
  exact hom_ext (.trans (isEqUpTo_glue (isEqUpTo_passRight _ rfl) (isEqUpTo_bottomId _))
    ((isEqUpTo_of_agree this).trans (isEqUpTo_glue (isEqUpTo_vcompMap_id
      (isEqUpTo_expandR D (idOne C b) rfl (congrArg C.idCell₁ D.2.2.symm)) rfl)
        (isEqUpTo_topId (rightOne D))).symm))

/-! ### Composites -/

/-- The left pass at a composite. -/
theorem passLeft_comp (h : D ⟶ D') (k : D' ⟶ D'') :
    (dewhiskerL (idOne C a) h k).hom ▷ leftOne D'' ≫
        (α_ (whiskerL (idOne C a) h) (whiskerL (idOne C a) k) (leftOne D'')).hom ≫
        whiskerL (idOne C a) h ◁ (passLeft k).hom ≫
        (α_ (whiskerL (idOne C a) h) (leftOne D') k).inv ≫ (passLeft h).hom ▷ k ≫
        (α_ (leftOne D) h k).hom =
      (passLeft (h ≫ k)).hom := by
  have := C.pass.passL_comp h.1 k.1 (h.2.2.trans k.2.1.symm)
  have e : (idOne C a).1 = C.idCell₁ (C.src₀ (C.src₁ h.1)) :=
    congrArg C.idCell₁ (D.2.1.symm.trans (congrArg C.src₀ h.2.1.symm))
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans
    (isEqUpTo_passLeft (h ≫ k) rfl).symm))
  exact isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_dewhiskerL _ _ _ e rfl rfl)
      (congrArg C.leftIdCell k.2.2.symm))
    (isEqUpTo_glue (isEqUpTo_vassoc (whiskerL_val _ _ e) (whiskerL_val _ _ e)
        (congrArg C.leftIdCell k.2.2.symm))
      (isEqUpTo_glue (isEqUpTo_id_vcompMap (isEqUpTo_passLeft k rfl) (whiskerL_val _ _ e))
        (isEqUpTo_glue (isEqUpTo_vassoc_inv (whiskerL_val _ _ e)
            (congrArg C.leftIdCell k.2.1.symm) rfl)
          (isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_passLeft h rfl) rfl)
            (isEqUpTo_vassoc (congrArg C.leftIdCell h.2.1.symm) rfl rfl)))))

/-- The right pass at a composite. -/
theorem passRight_comp (h : D ⟶ D') (k : D' ⟶ D'') :
    (dewhiskerR h k (idOne C b)).hom ▷ rightOne D'' ≫
        (α_ (whiskerR h (idOne C b)) (whiskerR k (idOne C b)) (rightOne D'')).hom ≫
        whiskerR h (idOne C b) ◁ (passRight k).hom ≫
        (α_ (whiskerR h (idOne C b)) (rightOne D') k).inv ≫ (passRight h).hom ▷ k ≫
        (α_ (rightOne D) h k).hom =
      (passRight (h ≫ k)).hom := by
  have := C.pass.passR_comp h.1 k.1 (h.2.2.trans k.2.1.symm)
  have e : (idOne C b).1 = C.idCell₁ (C.tgt₀ (C.src₁ h.1)) :=
    congrArg C.idCell₁ (D.2.2.symm.trans (congrArg C.tgt₀ h.2.1.symm))
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans
    (isEqUpTo_passRight (h ≫ k) rfl).symm))
  exact isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_dewhiskerR _ _ _ rfl rfl e)
      (congrArg C.rightIdCell k.2.2.symm))
    (isEqUpTo_glue (isEqUpTo_vassoc (whiskerR_val _ _ e) (whiskerR_val _ _ e)
        (congrArg C.rightIdCell k.2.2.symm))
      (isEqUpTo_glue (isEqUpTo_id_vcompMap (isEqUpTo_passRight k rfl) (whiskerR_val _ _ e))
        (isEqUpTo_glue (isEqUpTo_vassoc_inv (whiskerR_val _ _ e)
            (congrArg C.rightIdCell k.2.1.symm) rfl)
          (isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_passRight h rfl) rfl)
            (isEqUpTo_vassoc (congrArg C.rightIdCell h.2.1.symm) rfl rfl)))))

end StatementNotions.HomBicategory
