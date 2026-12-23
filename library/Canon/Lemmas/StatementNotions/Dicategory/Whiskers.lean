/-
Laws of horizontal composition with 1-morphisms in a dicategory object.
-/
import Canon.StatementNotions.Dicategory.Whiskers

/-!
# Laws of whiskers

Between cells with given ends, the coherence of a dicategory object that involves two adjacent
1-morphisms reads as equations in the bicategories of morphisms.

## Main results

* `StatementNotions.HomBicategory.dewhiskerR_assoc`, `StatementNotions.HomBicategory.dewhiskerL_assoc`:
  composites of three 2-morphisms.
* `StatementNotions.HomBicategory.switch_comp_left`, `StatementNotions.HomBicategory.switch_comp_right`:
  the interchange of a composite.
-/

universe u v

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

attribute [local instance] TwoCell.category

open TwoCell

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : C.C₀.carrier}
  {D D' D'' D₃ : HomBicategory C a b} {F F' F'' F₃ : HomBicategory C b c}

/-! ### The structure cells are those of the dicategory object -/

/-- The expansion on the right is that of the dicategory object. -/
theorem isEqUpTo_expandR (D : HomBicategory C a b) (F : HomBicategory C b c)
    {D' F' : C.C₁.carrier} (hD : D.1 = D') (hF : F.1 = F') {e : C.tgt₀ D' = C.src₀ F'} :
    IsEqUpTo (expandR D F).hom.1 (C.expandR D' F' e).hom := by
  subst hD hF
  exact isEqUpTo_isoMk ..

/-- The expansion on the left is that of the dicategory object. -/
theorem isEqUpTo_expandL (D : HomBicategory C a b) (F : HomBicategory C b c)
    {D' F' : C.C₁.carrier} (hD : D.1 = D') (hF : F.1 = F') {e : C.tgt₀ D' = C.src₀ F'} :
    IsEqUpTo (expandL D F).hom.1 (C.expandL D' F' e).hom := by
  subst hD hF
  exact isEqUpTo_isoMk ..

/-- The distribution over a 1-morphism on the right is that of the dicategory object. -/
theorem isEqUpTo_dewhiskerR (h : D ⟶ D') (k : D' ⟶ D'') (F : HomBicategory C b c)
    {h' k' : C.C₂.carrier} {F' : C.C₁.carrier} (hh : h.1 = h') (hk : k.1 = k') (hF : F.1 = F')
    {e : C.tgt₁ h' = C.src₁ k'} {e' : C.tgt₀ (C.src₁ h') = C.src₀ F'} :
    IsEqUpTo (dewhiskerR h k F).hom.1 (C.dewhiskerR h' k' F' e e').hom := by
  subst hh hk hF
  exact isEqUpTo_isoMk ..

/-- The distribution over a 1-morphism on the left is that of the dicategory object. -/
theorem isEqUpTo_dewhiskerL (D : HomBicategory C a b) (h : F ⟶ F') (k : F' ⟶ F'')
    {D' : C.C₁.carrier} {h' k' : C.C₂.carrier} (hD : D.1 = D') (hh : h.1 = h') (hk : k.1 = k')
    {e : C.tgt₁ h' = C.src₁ k'} {e' : C.tgt₀ D' = C.src₀ (C.src₁ h')} :
    IsEqUpTo (dewhiskerL D h k).hom.1 (C.dewhiskerL D' h' k' e e').hom := by
  subst hD hh hk
  exact isEqUpTo_isoMk ..

/-- The interchange is that of the dicategory object. -/
theorem isEqUpTo_switch (h : D ⟶ D') (k : F ⟶ F') {h' k' : C.C₂.carrier} (hh : h.1 = h')
    (hk : k.1 = k') {e : C.tgt₀ (C.src₁ h') = C.src₀ (C.src₁ k')} :
    IsEqUpTo (switch h k).hom.1 (C.switch h' k' e).hom := by
  subst hh hk
  exact isEqUpTo_isoMk ..

/-- A 2-morphism with a 1-morphism on its right is that of the dicategory object. -/
theorem whiskerR_val (h : D ⟶ D') (F : HomBicategory C b c) {E : C.C₁.carrier} (hF : F.1 = E)
    {e : C.tgt₀ (C.src₁ h.1) = C.src₀ E} : (whiskerR h F).1 = C.whR h.1 E e := by
  subst hF
  rfl

/-- A 2-morphism with a 1-morphism on its left is that of the dicategory object. -/
theorem whiskerL_val (D : HomBicategory C a b) (k : F ⟶ F') {E : C.C₁.carrier} (hD : D.1 = E)
    {e : C.tgt₀ E = C.src₀ (C.src₁ k.1)} : (whiskerL D k).1 = C.whL E k.1 e := by
  subst hD
  rfl

/-- A 3-morphism with a 1-morphism on its right is that of the dicategory object. -/
theorem isEqUpTo_whiskerRMap {h k : D ⟶ D'} {f : h ⟶ k} (F : HomBicategory C b c)
    {x y : C.C₂.carrier} {f' : x ≅ y} {E : C.C₁.carrier}
    [IsEqToHom (C.t₀.toFunctor.map (C.t₁.toFunctor.map f'.hom))]
    {e : C.tgt₀ (C.src₁ x) = C.src₀ E} (hf : IsEqUpTo f.1 f'.hom) (hF : F.1 = E) :
    IsEqUpTo (whiskerRMap f F).1 (C.mapRLeft f' E e).hom :=
  (isEqUpTo_strictPullback (F := (C.t₁ ≫ C.t₀).toFunctor) (G := C.s₀.toFunctor) hf
    (isEqUpTo_id hF)).map C.whiskerR.toFunctor

/-- A 3-morphism with a 1-morphism on its left is that of the dicategory object. -/
theorem isEqUpTo_whiskerLMap (D : HomBicategory C a b) {h k : F ⟶ F'} {f : h ⟶ k}
    {x y : C.C₂.carrier} {f' : x ≅ y} {E : C.C₁.carrier}
    [IsEqToHom (C.s₀.toFunctor.map (C.s₁.toFunctor.map f'.hom))]
    {e : C.tgt₀ E = C.src₀ (C.src₁ x)} (hf : IsEqUpTo f.1 f'.hom) (hD : D.1 = E) :
    IsEqUpTo (whiskerLMap D f).1 (C.mapLRight E f' e).hom :=
  (isEqUpTo_strictPullback (F := C.t₀.toFunctor) (G := (C.s₁ ≫ C.s₀).toFunctor)
    (isEqUpTo_id hD) hf).map C.whiskerL.toFunctor

/-! ### Functoriality and naturality -/

/-- Whiskers on the right preserve identities. -/
theorem whiskerRMap_id (h : D ⟶ D') (F : HomBicategory C b c) :
    whiskerRMap (𝟙 h) F = 𝟙 (whiskerR h F) :=
  Subtype.ext (C.whiskerR.toFunctor.map_id _)

/-- Whiskers on the left preserve identities. -/
theorem whiskerLMap_id (D : HomBicategory C a b) (k : F ⟶ F') :
    whiskerLMap D (𝟙 k) = 𝟙 (whiskerL D k) :=
  Subtype.ext (C.whiskerL.toFunctor.map_id _)

/-- Whiskers on the right preserve composites. -/
theorem whiskerRMap_comp {h k l : D ⟶ D'} (f : h ⟶ k) (g : k ⟶ l) (F : HomBicategory C b c) :
    whiskerRMap (f ≫ g) F = whiskerRMap f F ≫ whiskerRMap g F := by
  apply Subtype.ext
  refine Eq.trans ?_ (C.whiskerR.toFunctor.map_comp
    (X := ⟨h.1, F.1, Operations.tgt_left (composableR h F)⟩)
    (Y := ⟨k.1, F.1, Operations.tgt_left (composableR k F)⟩)
    (Z := ⟨l.1, F.1, Operations.tgt_left (composableR l F)⟩) _ _)
  exact congrArg C.whiskerR.toFunctor.map (StrictPullback.hom_ext rfl (Category.comp_id _).symm)

/-- Whiskers on the left preserve composites. -/
theorem whiskerLMap_comp (D : HomBicategory C a b) {h k l : F ⟶ F'} (f : h ⟶ k) (g : k ⟶ l) :
    whiskerLMap D (f ≫ g) = whiskerLMap D f ≫ whiskerLMap D g := by
  apply Subtype.ext
  refine Eq.trans ?_ (C.whiskerL.toFunctor.map_comp (X := ⟨D.1, h.1, composableL D h⟩)
    (Y := ⟨D.1, k.1, composableL D k⟩) (Z := ⟨D.1, l.1, composableL D l⟩) _ _)
  exact congrArg C.whiskerL.toFunctor.map (StrictPullback.hom_ext (Category.comp_id _).symm rfl)

/-- Distribution over a 1-morphism on the right is natural. -/
theorem dewhiskerR_naturality {h h' : D ⟶ D'} {k k' : D' ⟶ D''} (f : h ⟶ h') (g : k ⟶ k')
    (F : HomBicategory C b c) : whiskerRMap (vcompMap f g) F ≫ (dewhiskerR h' k' F).hom =
      (dewhiskerR h k F).hom ≫ vcompMap (whiskerRMap f F) (whiskerRMap g F) := by
  have := naturality_of_isTwoIso C.dewhiskerR_isTwoIso
    (x := ⟨⟨h.1, k.1, h.2.2.trans k.2.1.symm⟩, F.1, Operations.tgt_left (composableR k F)⟩)
    (y := ⟨⟨h'.1, k'.1, h'.2.2.trans k'.2.1.symm⟩, F.1, Operations.tgt_left (composableR k' F)⟩)
    { fst := { fst := f.1, snd := g.1, w := comp_eqToHom_of_isEqToHom f.2.2 g.2.1 _ _ }
      snd := 𝟙 F.1
      w := comp_eqToHom_of_isEqToHom (g.2.2.map C.t₀.toFunctor)
        ((IsEqToHom.refl F.1).map C.s₀.toFunctor) _ _ }
  refine hom_ext (.trans (isEqUpTo_comp (isEqUpTo_refl _) (isEqUpTo_isoMk ..))
    ((isEqUpTo_of_eq this).trans ?_))
  exact (isEqUpTo_comp (isEqUpTo_dewhiskerR h k F rfl rfl rfl)
    (isEqUpTo_refl (vcompMap (whiskerRMap f F) (whiskerRMap g F)).1)).symm

/-- Distribution over a 1-morphism on the left is natural. -/
theorem dewhiskerL_naturality (D : HomBicategory C a b) {h h' : F ⟶ F'} {k k' : F' ⟶ F''}
    (f : h ⟶ h') (g : k ⟶ k') : whiskerLMap D (vcompMap f g) ≫ (dewhiskerL D h' k').hom =
      (dewhiskerL D h k).hom ≫ vcompMap (whiskerLMap D f) (whiskerLMap D g) := by
  have := naturality_of_isTwoIso C.dewhiskerL_isTwoIso
    (x := ⟨⟨D.1, h.1, composableL D h⟩, k.1, h.2.2.trans k.2.1.symm⟩)
    (y := ⟨⟨D.1, h'.1, composableL D h'⟩, k'.1, h'.2.2.trans k'.2.1.symm⟩)
    { fst :=
        { fst := 𝟙 D.1
          snd := f.1
          w := comp_eqToHom_of_isEqToHom ((IsEqToHom.refl D.1).map C.t₀.toFunctor)
            (f.2.1.map C.s₀.toFunctor) _ _ }
      snd := g.1
      w := comp_eqToHom_of_isEqToHom f.2.2 g.2.1 _ _ }
  refine hom_ext (.trans (isEqUpTo_comp (isEqUpTo_refl _) (isEqUpTo_isoMk ..))
    ((isEqUpTo_of_eq this).trans ?_))
  exact (isEqUpTo_comp (isEqUpTo_dewhiskerL D h k rfl rfl rfl)
    (isEqUpTo_refl (vcompMap (whiskerLMap D f) (whiskerLMap D g)).1)).symm

/-- The interchange is natural. -/
theorem switch_naturality {h h' : D ⟶ D'} {k k' : F ⟶ F'} (f : h ⟶ h') (g : k ⟶ k') :
    vcompMap (whiskerRMap f F) (whiskerLMap D' g) ≫ (switch h' k').hom =
      (switch h k).hom ≫ vcompMap (whiskerLMap D g) (whiskerRMap f F') := by
  have := naturality_of_isTwoIso C.switch_isTwoIso
    (x := ⟨h.1, k.1, (C.tgt₀_tgt₁ _).trans
      ((composableR h F).trans (congrArg C.src₀ k.2.1.symm))⟩)
    (y := ⟨h'.1, k'.1, (C.tgt₀_tgt₁ _).trans
      ((composableR h' F).trans (congrArg C.src₀ k'.2.1.symm))⟩)
    { fst := f.1
      snd := g.1
      w := comp_eqToHom_of_isEqToHom (f.2.2.map C.t₀.toFunctor) (g.2.1.map C.s₀.toFunctor) _ _ }
  refine hom_ext (.trans (isEqUpTo_comp ?_ (isEqUpTo_switch h' k' rfl rfl))
    ((isEqUpTo_of_eq this).trans (isEqUpTo_comp (isEqUpTo_switch h k rfl rfl) ?_).symm))
  · exact isEqUpTo_vcompMap
      ((isEqUpTo_strictPullback (F := (C.t₁ ≫ C.t₀).toFunctor) (G := C.s₀.toFunctor)
        (isEqUpTo_refl f.1) (g.2.1.isEqUpTo' k.2.1.symm)).map C.whiskerR.toFunctor)
      ((isEqUpTo_strictPullback (F := C.t₀.toFunctor) (G := (C.s₁ ≫ C.s₀).toFunctor)
        (f.2.2.isEqUpTo' h.2.2.symm) (isEqUpTo_refl g.1)).map C.whiskerL.toFunctor)
  · exact isEqUpTo_vcompMap
      ((isEqUpTo_strictPullback (F := C.t₀.toFunctor) (G := (C.s₁ ≫ C.s₀).toFunctor)
        (f.2.1.isEqUpTo' h.2.1.symm) (isEqUpTo_refl g.1)).map C.whiskerL.toFunctor)
      ((isEqUpTo_strictPullback (F := (C.t₁ ≫ C.t₀).toFunctor) (G := C.s₀.toFunctor)
        (isEqUpTo_refl f.1) (g.2.2.isEqUpTo' k.2.2.symm)).map C.whiskerR.toFunctor)

/-- Distribution on the right is natural in the first 2-morphism. -/
theorem whiskerRMap_whiskerRight {h h' : D ⟶ D'} (f : h ⟶ h') (k : D' ⟶ D'')
    (F : HomBicategory C b c) : whiskerRMap (f ▷ k) F ≫ (dewhiskerR h' k F).hom =
      (dewhiskerR h k F).hom ≫ whiskerRMap f F ▷ whiskerR k F := by
  refine (dewhiskerR_naturality f (𝟙 k) F).trans ?_
  rw [whiskerRMap_id]
  rfl

/-- Distribution on the right is natural in the second 2-morphism. -/
theorem whiskerRMap_whiskerLeft (h : D ⟶ D') {k k' : D' ⟶ D''} (g : k ⟶ k')
    (F : HomBicategory C b c) : whiskerRMap (h ◁ g) F ≫ (dewhiskerR h k' F).hom =
      (dewhiskerR h k F).hom ≫ whiskerR h F ◁ whiskerRMap g F := by
  refine (dewhiskerR_naturality (𝟙 h) g F).trans ?_
  rw [whiskerRMap_id]
  rfl

/-- Distribution on the left is natural in the first 2-morphism. -/
theorem whiskerLMap_whiskerRight (D : HomBicategory C a b) {h h' : F ⟶ F'} (f : h ⟶ h')
    (k : F' ⟶ F'') : whiskerLMap D (f ▷ k) ≫ (dewhiskerL D h' k).hom =
      (dewhiskerL D h k).hom ≫ whiskerLMap D f ▷ whiskerL D k := by
  refine (dewhiskerL_naturality D f (𝟙 k)).trans ?_
  rw [whiskerLMap_id]
  rfl

/-- Distribution on the left is natural in the second 2-morphism. -/
theorem whiskerLMap_whiskerLeft (D : HomBicategory C a b) (h : F ⟶ F') {k k' : F' ⟶ F''}
    (g : k ⟶ k') : whiskerLMap D (h ◁ g) ≫ (dewhiskerL D h k').hom =
      (dewhiskerL D h k).hom ≫ whiskerL D h ◁ whiskerLMap D g := by
  refine (dewhiskerL_naturality D (𝟙 h) g).trans ?_
  rw [whiskerLMap_id]
  rfl

/-- The interchange is natural in the left 2-morphism. -/
theorem switch_naturality_left {h h' : D ⟶ D'} (f : h ⟶ h') (k : F ⟶ F') :
    whiskerRMap f F ▷ whiskerL D' k ≫ (switch h' k).hom =
      (switch h k).hom ≫ whiskerL D k ◁ whiskerRMap f F' := by
  have := switch_naturality f (𝟙 k)
  rw [whiskerLMap_id, whiskerLMap_id] at this
  exact this

/-- The interchange is natural in the right 2-morphism. -/
theorem switch_naturality_right (h : D ⟶ D') {k k' : F ⟶ F'} (g : k ⟶ k') :
    whiskerR h F ◁ whiskerLMap D' g ≫ (switch h k').hom =
      (switch h k).hom ≫ whiskerLMap D g ▷ whiskerR h F' := by
  have := switch_naturality (𝟙 h) g
  rw [whiskerRMap_id, whiskerRMap_id] at this
  exact this

/-! ### Units -/

/-- An identity above, with a 1-morphism on the right. -/
theorem dewhiskerR_leftUnitor (h : D ⟶ D') (F : HomBicategory C b c) :
    (dewhiskerR (𝟙 D) h F).hom ≫ (expandR D F).hom ▷ whiskerR h F ≫ (λ_ (whiskerR h F)).hom =
      whiskerRMap (λ_ h).hom F := by
  have := C.vertical.dewhiskerR_top h.1 F.1 (composableR h F)
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans
    (isEqUpTo_whiskerRMap F (isEqUpTo_topId h) rfl).symm))
  exact isEqUpTo_glue (isEqUpTo_dewhiskerR _ _ _ (congrArg C.id₂.toFunctor.obj h.2.1.symm) rfl rfl)
    (isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_expandR _ _ h.2.1.symm rfl) rfl)
      (isEqUpTo_topId _))

/-- An identity below, with a 1-morphism on the right. -/
theorem dewhiskerR_rightUnitor (h : D ⟶ D') (F : HomBicategory C b c) :
    (dewhiskerR h (𝟙 D') F).hom ≫ whiskerR h F ◁ (expandR D' F).hom ≫ (ρ_ (whiskerR h F)).hom =
      whiskerRMap (ρ_ h).hom F := by
  have := C.vertical.dewhiskerR_bottom h.1 F.1 (composableR h F)
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans
    (isEqUpTo_whiskerRMap F (isEqUpTo_bottomId h) rfl).symm))
  exact isEqUpTo_glue (isEqUpTo_dewhiskerR _ _ _ rfl (congrArg C.id₂.toFunctor.obj h.2.2.symm) rfl)
    (isEqUpTo_glue (isEqUpTo_id_vcompMap (isEqUpTo_expandR _ _ h.2.2.symm rfl) rfl)
      (isEqUpTo_bottomId _))

/-- An identity above, with a 1-morphism on the left. -/
theorem dewhiskerL_leftUnitor (D : HomBicategory C a b) (k : F ⟶ F') :
    (dewhiskerL D (𝟙 F) k).hom ≫ (expandL D F).hom ▷ whiskerL D k ≫ (λ_ (whiskerL D k)).hom =
      whiskerLMap D (λ_ k).hom := by
  have := C.vertical.dewhiskerL_top D.1 k.1 (composableL D k)
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans
    (isEqUpTo_whiskerLMap D (isEqUpTo_topId k) rfl).symm))
  exact isEqUpTo_glue (isEqUpTo_dewhiskerL _ _ _ rfl (congrArg C.id₂.toFunctor.obj k.2.1.symm) rfl)
    (isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_expandL _ _ rfl k.2.1.symm) rfl)
      (isEqUpTo_topId _))

/-- An identity below, with a 1-morphism on the left. -/
theorem dewhiskerL_rightUnitor (D : HomBicategory C a b) (k : F ⟶ F') :
    (dewhiskerL D k (𝟙 F')).hom ≫ whiskerL D k ◁ (expandL D F').hom ≫ (ρ_ (whiskerL D k)).hom =
      whiskerLMap D (ρ_ k).hom := by
  have := C.vertical.dewhiskerL_bottom D.1 k.1 (composableL D k)
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans
    (isEqUpTo_whiskerLMap D (isEqUpTo_bottomId k) rfl).symm))
  exact isEqUpTo_glue (isEqUpTo_dewhiskerL _ _ _ rfl rfl (congrArg C.id₂.toFunctor.obj k.2.2.symm))
    (isEqUpTo_glue (isEqUpTo_id_vcompMap (isEqUpTo_expandL _ _ rfl k.2.2.symm) rfl)
      (isEqUpTo_bottomId _))

/-- The interchange with an identity on the right. -/
theorem switch_id_right (h : D ⟶ D') (F : HomBicategory C b c) :
    (switch h (𝟙 F)).hom ≫ (expandL D F).hom ▷ whiskerR h F ≫ (λ_ (whiskerR h F)).hom =
      whiskerR h F ◁ (expandL D' F).hom ≫ (ρ_ (whiskerR h F)).hom := by
  have := C.vertical.switch_id_right h.1 F.1 (composableR h F)
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))
  · exact isEqUpTo_glue (isEqUpTo_switch _ _ rfl rfl) (isEqUpTo_glue
      (isEqUpTo_vcompMap_id (isEqUpTo_expandL _ _ h.2.1.symm rfl) rfl) (isEqUpTo_topId _))
  · exact (isEqUpTo_glue (isEqUpTo_id_vcompMap (isEqUpTo_expandL D' F h.2.2.symm rfl) rfl)
      (isEqUpTo_bottomId (whiskerR h F))).symm

/-- The interchange with an identity on the left. -/
theorem switch_id_left (D : HomBicategory C a b) (k : F ⟶ F') :
    (switch (𝟙 D) k).hom ≫ whiskerL D k ◁ (expandR D F').hom ≫ (ρ_ (whiskerL D k)).hom =
      (expandR D F).hom ▷ whiskerL D k ≫ (λ_ (whiskerL D k)).hom := by
  have := C.vertical.switch_id_left D.1 k.1 (composableL D k)
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))
  · exact isEqUpTo_glue (isEqUpTo_switch _ _ rfl rfl) (isEqUpTo_glue
      (isEqUpTo_id_vcompMap (isEqUpTo_expandR _ _ rfl k.2.2.symm) rfl) (isEqUpTo_bottomId _))
  · exact (isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_expandR D F rfl k.2.1.symm) rfl)
      (isEqUpTo_topId (whiskerL D k))).symm

/-! ### Composites of three 2-morphisms -/

/-- Three composed 2-morphisms with a 1-morphism on the right. -/
theorem dewhiskerR_assoc (h : D ⟶ D') (k : D' ⟶ D'') (l : D'' ⟶ D₃) (F : HomBicategory C b c) :
    whiskerRMap (α_ h k l).hom F ≫ (dewhiskerR h (k ≫ l) F).hom ≫
        whiskerR h F ◁ (dewhiskerR k l F).hom =
      (dewhiskerR (h ≫ k) l F).hom ≫ (dewhiskerR h k F).hom ▷ whiskerR l F ≫
        (α_ (whiskerR h F) (whiskerR k F) (whiskerR l F)).hom := by
  have := C.composition.dewhiskerR_vassoc h.1 k.1 l.1 F.1 (h.2.2.trans k.2.1.symm)
    (k.2.2.trans l.2.1.symm) (composableR h F)
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))
  · exact isEqUpTo_glue (isEqUpTo_whiskerRMap F (isEqUpTo_vassoc rfl rfl rfl) rfl) (isEqUpTo_glue
      (isEqUpTo_dewhiskerR _ _ _ rfl rfl rfl)
      (isEqUpTo_id_vcompMap (isEqUpTo_dewhiskerR _ _ _ rfl rfl rfl) rfl))
  · exact (isEqUpTo_glue (isEqUpTo_dewhiskerR _ _ _ rfl rfl rfl) (isEqUpTo_glue
      (isEqUpTo_vcompMap_id (isEqUpTo_dewhiskerR _ _ _ rfl rfl rfl) rfl)
      (isEqUpTo_vassoc rfl rfl rfl))).symm

/-- Three composed 2-morphisms with a 1-morphism on the left. -/
theorem dewhiskerL_assoc (D : HomBicategory C a b) (h : F ⟶ F') (k : F' ⟶ F'') (l : F'' ⟶ F₃) :
    whiskerLMap D (α_ h k l).hom ≫ (dewhiskerL D h (k ≫ l)).hom ≫
        whiskerL D h ◁ (dewhiskerL D k l).hom =
      (dewhiskerL D (h ≫ k) l).hom ≫ (dewhiskerL D h k).hom ▷ whiskerL D l ≫
        (α_ (whiskerL D h) (whiskerL D k) (whiskerL D l)).hom := by
  have := C.composition.dewhiskerL_vassoc D.1 h.1 k.1 l.1 (h.2.2.trans k.2.1.symm)
    (k.2.2.trans l.2.1.symm) (composableL D h)
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))
  · exact isEqUpTo_glue (isEqUpTo_whiskerLMap D (isEqUpTo_vassoc rfl rfl rfl) rfl) (isEqUpTo_glue
      (isEqUpTo_dewhiskerL _ _ _ rfl rfl rfl)
      (isEqUpTo_id_vcompMap (isEqUpTo_dewhiskerL _ _ _ rfl rfl rfl) rfl))
  · exact (isEqUpTo_glue (isEqUpTo_dewhiskerL _ _ _ rfl rfl rfl) (isEqUpTo_glue
      (isEqUpTo_vcompMap_id (isEqUpTo_dewhiskerL _ _ _ rfl rfl rfl) rfl)
      (isEqUpTo_vassoc rfl rfl rfl))).symm

/-- The interchange of a composite on the left. -/
theorem switch_comp_left (h : D ⟶ D') (h' : D' ⟶ D'') (k : F ⟶ F') :
    (dewhiskerR h h' F).hom ▷ whiskerL D'' k ≫
        (α_ (whiskerR h F) (whiskerR h' F) (whiskerL D'' k)).hom ≫
        whiskerR h F ◁ (switch h' k).hom ≫
          (α_ (whiskerR h F) (whiskerL D' k) (whiskerR h' F')).inv ≫
          (switch h k).hom ▷ whiskerR h' F' ≫
            (α_ (whiskerL D k) (whiskerR h F') (whiskerR h' F')).hom =
      (switch (h ≫ h') k).hom ≫ whiskerL D k ◁ (dewhiskerR h h' F').hom := by
  have := C.composition.switch_comp_left h.1 h'.1 k.1 (h.2.2.trans h'.2.1.symm)
    ((composableR h F).trans (congrArg C.src₀ k.2.1.symm))
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))
  · exact isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_dewhiskerR _ _ _ rfl rfl k.2.1.symm)
      (whiskerL_val _ _ h'.2.2.symm))
      (isEqUpTo_glue (isEqUpTo_vassoc (whiskerR_val _ _ k.2.1.symm) (whiskerR_val _ _ k.2.1.symm)
          (whiskerL_val _ _ h'.2.2.symm))
        (isEqUpTo_glue (isEqUpTo_id_vcompMap (isEqUpTo_switch _ _ rfl rfl)
            (whiskerR_val _ _ k.2.1.symm))
          (isEqUpTo_glue (isEqUpTo_vassoc_inv (whiskerR_val _ _ k.2.1.symm)
              (whiskerL_val _ _ h'.2.1.symm) (whiskerR_val _ _ k.2.2.symm))
            (isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_switch _ _ rfl rfl)
                (whiskerR_val _ _ k.2.2.symm))
              (isEqUpTo_vassoc (whiskerL_val _ _ h.2.1.symm) (whiskerR_val _ _ k.2.2.symm)
                (whiskerR_val _ _ k.2.2.symm))))))
  · exact (isEqUpTo_glue (isEqUpTo_switch (h ≫ h') k rfl rfl)
      (isEqUpTo_id_vcompMap (isEqUpTo_dewhiskerR _ _ _ rfl rfl k.2.2.symm)
        (whiskerL_val _ _ h.2.1.symm))).symm

/-- The interchange of a composite on the right. -/
theorem switch_comp_right (h : D ⟶ D') (k : F ⟶ F') (k' : F' ⟶ F'') :
    whiskerR h F ◁ (dewhiskerL D' k k').hom ≫
        (α_ (whiskerR h F) (whiskerL D' k) (whiskerL D' k')).inv ≫
        (switch h k).hom ▷ whiskerL D' k' ≫
          (α_ (whiskerL D k) (whiskerR h F') (whiskerL D' k')).hom ≫
          whiskerL D k ◁ (switch h k').hom =
      (switch h (k ≫ k')).hom ≫ (dewhiskerL D k k').hom ▷ whiskerR h F'' ≫
        (α_ (whiskerL D k) (whiskerL D k') (whiskerR h F'')).hom := by
  have := C.composition.switch_comp_right h.1 k.1 k'.1 (k.2.2.trans k'.2.1.symm)
    ((composableR h F).trans (congrArg C.src₀ k.2.1.symm))
  refine hom_ext (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))
  · exact isEqUpTo_glue (isEqUpTo_id_vcompMap (isEqUpTo_dewhiskerL _ _ _ h.2.2.symm rfl rfl)
      (whiskerR_val _ _ k.2.1.symm))
      (isEqUpTo_glue (isEqUpTo_vassoc_inv (whiskerR_val _ _ k.2.1.symm)
          (whiskerL_val _ _ h.2.2.symm) (whiskerL_val _ _ h.2.2.symm))
        (isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_switch _ _ rfl rfl)
            (whiskerL_val _ _ h.2.2.symm))
          (isEqUpTo_glue (isEqUpTo_vassoc (whiskerL_val _ _ h.2.1.symm)
              (whiskerR_val _ _ k.2.2.symm) (whiskerL_val _ _ h.2.2.symm))
            (isEqUpTo_id_vcompMap (isEqUpTo_switch _ _ rfl rfl) (whiskerL_val _ _ h.2.1.symm)))))
  · exact (isEqUpTo_glue (isEqUpTo_switch h (k ≫ k') rfl rfl)
      (isEqUpTo_glue (isEqUpTo_vcompMap_id (isEqUpTo_dewhiskerL _ _ _ h.2.1.symm rfl rfl)
        (whiskerR_val _ _ k'.2.2.symm)) (isEqUpTo_vassoc (whiskerL_val _ _ h.2.1.symm)
          (whiskerL_val _ _ h.2.1.symm) (whiskerR_val _ _ k'.2.2.symm)))).symm

end StatementNotions.HomBicategory
