/-
The associators of whiskers of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorValues
import Canon.Lemmas.StatementNotions.Dicategory.Whiskers

/-!
# Associators of whiskers

A 2-morphism of a dicategory object beside two 1-morphisms has the same composite, up to an
isomorphism of 2-cells over the associators of 1-cells, for either bracketing. These isomorphisms
are compatible with identities, composites and interchanges.

## Main results

* `StatementNotions.HomBicategory.corresponds_whiskerAssocR`: 3-morphisms with two 1-morphisms on
  their right, and likewise with `M` and `L` for those in the middle and on the right.
* `StatementNotions.HomBicategory.corresponds_whiskerAssocR_id`: identities, likewise.
* `StatementNotions.HomBicategory.corresponds_whiskerAssocR_comp`: composites, likewise.
* `StatementNotions.HomBicategory.corresponds_switch_right`,
  `StatementNotions.HomBicategory.corresponds_switch_left`,
  `StatementNotions.HomBicategory.corresponds_switch_middle`: interchanges.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

attribute [local instance] TwoCell.category

open TwoCell

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}
  {D D' D'' : HomBicategory C a b} {F F' F'' : HomBicategory C b c} {G G' G'' : HomBicategory C c d}

/-! ### Naturality -/

/-- The associator on the right is natural. -/
theorem corresponds_whiskerAssocR {f f' : D ⟶ D'} (x : f ⟶ f') (F : HomBicategory C b c)
    (G : HomBicategory C c d) : Corresponds (whiskerAssocR f F G).hom (whiskerAssocR f' F G).hom
      (whiskerRMap (whiskerRMap x F) G) (whiskerRMap x (hcomp F G)) := by
  have := naturality_of_isTwoIso C.whiskerAssocR_isTwoIso
    (x := ⟨⟨f.1, F.1, Operations.tgt_left (composableR f F)⟩, G.1, composable F G⟩)
    (y := ⟨⟨f'.1, F.1, Operations.tgt_left (composableR f' F)⟩, G.1, composable F G⟩)
    { fst :=
        { fst := x.1
          snd := 𝟙 F.1
          w := comp_eqToHom_of_isEqToHom (x.2.2.map C.t₀.toFunctor)
            ((IsEqToHom.refl F.1).map C.s₀.toFunctor) _ _ }
      snd := 𝟙 G.1
      w := comp_eqToHom_of_isEqToHom ((IsEqToHom.refl F.1).map C.t₀.toFunctor)
        ((IsEqToHom.refl G.1).map C.s₀.toFunctor) _ _ }
  refine this.trans (congrArg _ ?_)
  exact congrArg C.whiskerR.toFunctor.map (StrictPullback.hom_ext rfl (C.hcomp.toFunctor.map_id _))

/-- The associator in the middle is natural. -/
theorem corresponds_whiskerAssocM (D : HomBicategory C a b) {g g' : F ⟶ F'} (y : g ⟶ g')
    (G : HomBicategory C c d) : Corresponds (whiskerAssocM D g G).hom (whiskerAssocM D g' G).hom
      (whiskerRMap (whiskerLMap D y) G) (whiskerLMap D (whiskerRMap y G)) :=
  naturality_of_isTwoIso C.whiskerAssocM_isTwoIso
    (x := ⟨⟨D.1, g.1, composableL D g⟩, G.1, Operations.tgt_left (composableR g G)⟩)
    (y := ⟨⟨D.1, g'.1, composableL D g'⟩, G.1, Operations.tgt_left (composableR g' G)⟩)
    { fst :=
        { fst := 𝟙 D.1
          snd := y.1
          w := comp_eqToHom_of_isEqToHom ((IsEqToHom.refl D.1).map C.t₀.toFunctor)
            (y.2.1.map C.s₀.toFunctor) _ _ }
      snd := 𝟙 G.1
      w := comp_eqToHom_of_isEqToHom (y.2.2.map C.t₀.toFunctor)
        ((IsEqToHom.refl G.1).map C.s₀.toFunctor) _ _ }

/-- The associator on the left is natural. -/
theorem corresponds_whiskerAssocL (D : HomBicategory C a b) (F : HomBicategory C b c)
    {h h' : G ⟶ G'} (z : h ⟶ h') : Corresponds (whiskerAssocL D F h).hom (whiskerAssocL D F h').hom
      (whiskerLMap (hcomp D F) z) (whiskerLMap D (whiskerLMap F z)) := by
  have := naturality_of_isTwoIso C.whiskerAssocL_isTwoIso
    (x := ⟨⟨D.1, F.1, composable D F⟩, h.1, composableL F h⟩)
    (y := ⟨⟨D.1, F.1, composable D F⟩, h'.1, composableL F h'⟩)
    { fst :=
        { fst := 𝟙 D.1
          snd := 𝟙 F.1
          w := comp_eqToHom_of_isEqToHom ((IsEqToHom.refl D.1).map C.t₀.toFunctor)
            ((IsEqToHom.refl F.1).map C.s₀.toFunctor) _ _ }
      snd := z.1
      w := comp_eqToHom_of_isEqToHom ((IsEqToHom.refl F.1).map C.t₀.toFunctor)
        (z.2.1.map C.s₀.toFunctor) _ _ }
  refine Eq.trans (congrArg (· ≫ _) ?_) this
  exact congrArg C.whiskerL.toFunctor.map
    (StrictPullback.hom_ext (C.hcomp.toFunctor.map_id _).symm rfl)

/-! ### Identities -/

/-- An identity with two 1-morphisms on the right. -/
theorem corresponds_whiskerAssocR_id (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) : Corresponds (g' := 𝟙 (hcomp D (hcomp F G)))
      (whiskerAssocR (𝟙 D) F G).hom (C.id₂.toFunctor.map (assocTight D F G).1.hom)
      (whiskerRMap (expandR D F).hom G ≫ (expandR (hcomp D F) G).hom)
      (expandR D (hcomp F G)).hom := by
  have := C.associator.expandR_assoc D.1 F.1 G.1 (composable D F) (composable F G)
  refine (Category.assoc _ _ _).trans (eq_of_isEqUpTo (.trans ?_
    ((isEqUpTo_of_agree this).trans ?_)))
  · exact isEqUpTo_glue (isEqUpTo_whiskerRMap G (isEqUpTo_expandR D F rfl rfl) rfl)
      (isEqUpTo_glue (isEqUpTo_expandR _ _ rfl rfl) (isEqUpTo_refl _))
  · exact (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_expandR _ _ rfl rfl)).symm

/-- An identity between two 1-morphisms. -/
theorem corresponds_whiskerAssocM_id (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) : Corresponds (g' := 𝟙 (hcomp D (hcomp F G)))
      (whiskerAssocM D (𝟙 F) G).hom (C.id₂.toFunctor.map (assocTight D F G).1.hom)
      (whiskerRMap (expandL D F).hom G ≫ (expandR (hcomp D F) G).hom)
      (whiskerLMap D (expandR F G).hom ≫ (expandL D (hcomp F G)).hom) := by
  have := C.associator.expand_middle_assoc D.1 F.1 G.1 (composable D F) (composable F G)
  refine (Category.assoc _ _ _).trans (eq_of_isEqUpTo (.trans ?_
    ((isEqUpTo_of_agree this).trans ?_)))
  · exact isEqUpTo_glue (isEqUpTo_whiskerRMap G (isEqUpTo_expandL D F rfl rfl) rfl)
      (isEqUpTo_glue (isEqUpTo_expandR _ _ rfl rfl) (isEqUpTo_refl _))
  · exact (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_glue (isEqUpTo_whiskerLMap D
      (isEqUpTo_expandR F G rfl rfl) rfl) (isEqUpTo_expandL _ _ rfl rfl))).symm

/-- An identity with two 1-morphisms on the left. -/
theorem corresponds_whiskerAssocL_id (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) : Corresponds (g' := 𝟙 (hcomp D (hcomp F G)))
      (whiskerAssocL D F (𝟙 G)).hom (C.id₂.toFunctor.map (assocTight D F G).1.hom)
      (expandL (hcomp D F) G).hom
      (whiskerLMap D (expandL F G).hom ≫ (expandL D (hcomp F G)).hom) := by
  have := C.associator.expandL_assoc D.1 F.1 G.1 (composable D F) (composable F G)
  refine eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))
  · exact isEqUpTo_glue (isEqUpTo_expandL _ _ rfl rfl) (isEqUpTo_refl _)
  · exact (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_glue (isEqUpTo_whiskerLMap D
      (isEqUpTo_expandL F G rfl rfl) rfl) (isEqUpTo_expandL _ _ rfl rfl))).symm

/-! ### Composites -/

/-- A composite with two 1-morphisms on the right. -/
theorem corresponds_whiskerAssocR_comp (f : D ⟶ D') (f' : D' ⟶ D'') (F : HomBicategory C b c)
    (G : HomBicategory C c d) (w) : Corresponds (whiskerAssocR (f ≫ f') F G).hom
      (stack (whiskerAssocR f F G).hom (whiskerAssocR f' F G).hom w)
      (whiskerRMap (dewhiskerR f f' F).hom G ≫ (dewhiskerR (whiskerR f F) (whiskerR f' F) G).hom)
      (dewhiskerR f f' (hcomp F G)).hom := by
  have := C.associator.dewhiskerR_assoc f.1 f'.1 F.1 G.1 (f.2.2.trans f'.2.1.symm)
    (composableR f F) (composable F G)
  refine (Category.assoc _ _ _).trans (eq_of_isEqUpTo (.trans ?_
    ((isEqUpTo_of_agree this).trans ?_)))
  · exact isEqUpTo_glue (isEqUpTo_whiskerRMap G (isEqUpTo_dewhiskerR f f' F rfl rfl rfl) rfl)
      (isEqUpTo_glue (isEqUpTo_dewhiskerR _ _ _ rfl rfl rfl) (isEqUpTo_refl _))
  · exact (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_dewhiskerR _ _ _ rfl rfl rfl)).symm

/-- A composite between two 1-morphisms. -/
theorem corresponds_whiskerAssocM_comp (D : HomBicategory C a b) (g : F ⟶ F') (g' : F' ⟶ F'')
    (G : HomBicategory C c d) (w) : Corresponds (whiskerAssocM D (g ≫ g') G).hom
      (stack (whiskerAssocM D g G).hom (whiskerAssocM D g' G).hom w)
      (whiskerRMap (dewhiskerL D g g').hom G ≫ (dewhiskerR (whiskerL D g) (whiskerL D g') G).hom)
      (whiskerLMap D (dewhiskerR g g' G).hom ≫
        (dewhiskerL D (whiskerR g G) (whiskerR g' G)).hom) := by
  have := C.associator.dewhisker_middle_assoc D.1 g.1 g'.1 G.1 (g.2.2.trans g'.2.1.symm)
    (composableL D g) (composableR g G)
  refine (Category.assoc _ _ _).trans (eq_of_isEqUpTo (.trans ?_
    ((isEqUpTo_of_agree this).trans ?_)))
  · exact isEqUpTo_glue (isEqUpTo_whiskerRMap G (isEqUpTo_dewhiskerL D g g' rfl rfl rfl) rfl)
      (isEqUpTo_glue (isEqUpTo_dewhiskerR _ _ _ rfl rfl rfl) (isEqUpTo_refl _))
  · exact (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_glue (isEqUpTo_whiskerLMap D
      (isEqUpTo_dewhiskerR g g' G rfl rfl rfl) rfl)
        (isEqUpTo_dewhiskerL _ _ _ rfl rfl rfl))).symm

/-- A composite with two 1-morphisms on the left. -/
theorem corresponds_whiskerAssocL_comp (D : HomBicategory C a b) (F : HomBicategory C b c)
    (h : G ⟶ G') (h' : G' ⟶ G'') (w) : Corresponds (whiskerAssocL D F (h ≫ h')).hom
      (stack (whiskerAssocL D F h).hom (whiskerAssocL D F h').hom w)
      (dewhiskerL (hcomp D F) h h').hom
      (whiskerLMap D (dewhiskerL F h h').hom ≫
        (dewhiskerL D (whiskerL F h) (whiskerL F h')).hom) := by
  have := C.associator.dewhiskerL_assoc D.1 F.1 h.1 h'.1 (h.2.2.trans h'.2.1.symm)
    (composable D F) (composableL F h)
  refine (eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))).symm
  · exact isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_glue (isEqUpTo_whiskerLMap D
      (isEqUpTo_dewhiskerL F h h' rfl rfl rfl) rfl) (isEqUpTo_dewhiskerL _ _ _ rfl rfl rfl))
  · exact (isEqUpTo_glue (isEqUpTo_dewhiskerL _ _ _ rfl rfl rfl)
      (isEqUpTo_stackIso (w := w) (isEqUpTo_refl _) (isEqUpTo_refl _))).symm

/-! ### Interchanges -/

/-- An interchange with a 1-morphism on the right. -/
theorem corresponds_switch_right (f : D ⟶ D') (g : F ⟶ F') (G : HomBicategory C c d) (w w') :
    Corresponds (stack (whiskerAssocR f F G).hom (whiskerAssocM D' g G).hom w)
      (stack (whiskerAssocM D g G).hom (whiskerAssocR f F' G).hom w')
      ((dewhiskerR (whiskerR f F) (whiskerL D' g) G).inv ≫ whiskerRMap (switch f g).hom G ≫
        (dewhiskerR (whiskerL D g) (whiskerR f F') G).hom)
      (switch f (whiskerR g G)).hom := by
  have := C.associator.switch_whiskerR f.1 g.1 G.1
    ((composableR f F).trans (congrArg C.src₀ g.2.1.symm)) (composableR g G)
  have key : (whiskerRMap (switch f g).hom G).1 ≫
      (dewhiskerR (whiskerL D g) (whiskerR f F') G).hom.1 ≫
        (stackIso (whiskerAssocM D g G) (whiskerAssocR f F' G) w').hom =
      (dewhiskerR (whiskerR f F) (whiskerL D' g) G).hom.1 ≫
        (stackIso (whiskerAssocR f F G) (whiskerAssocM D' g G) w).hom ≫
          (switch f (whiskerR g G)).hom.1 := by
    refine eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))
    · exact isEqUpTo_glue (isEqUpTo_whiskerRMap G (isEqUpTo_switch f g rfl rfl) rfl)
        (isEqUpTo_glue (isEqUpTo_dewhiskerR _ _ _ (whiskerL_val _ _ f.2.1.symm)
          (whiskerR_val _ _ g.2.2.symm) rfl) (isEqUpTo_stackIso
            (isEqUpTo_whiskerAssocM D g G f.2.1.symm rfl rfl)
              (isEqUpTo_whiskerAssocR f F' G rfl g.2.2.symm rfl)))
    · exact (isEqUpTo_glue (isEqUpTo_dewhiskerR _ _ _ (whiskerR_val _ _ g.2.1.symm)
          (whiskerL_val _ _ f.2.2.symm) rfl) (isEqUpTo_glue (isEqUpTo_stackIso
            (isEqUpTo_whiskerAssocR f F G rfl g.2.1.symm rfl)
              (isEqUpTo_whiskerAssocM D' g G f.2.2.symm rfl rfl))
                (isEqUpTo_switch _ _ rfl rfl))).symm
  show ((toCellIso (dewhiskerR (whiskerR f F) (whiskerL D' g) G)).inv ≫ _ ≫ _) ≫ _ = _
  rw [Category.assoc, Iso.inv_comp_eq]
  exact (Category.assoc _ _ _).trans key

/-- An interchange with a 1-morphism on the left. -/
theorem corresponds_switch_left (D : HomBicategory C a b) (g : F ⟶ F') (h : G ⟶ G') (w w') :
    Corresponds (stack (whiskerAssocM D g G).hom (whiskerAssocL D F' h).hom w)
      (stack (whiskerAssocL D F h).hom (whiskerAssocM D g G').hom w') (switch (whiskerL D g) h).hom
      ((dewhiskerL D (whiskerR g G) (whiskerL F' h)).inv ≫ whiskerLMap D (switch g h).hom ≫
        (dewhiskerL D (whiskerL F h) (whiskerR g G')).hom) := by
  have := C.associator.switch_whiskerL D.1 g.1 h.1 (composableL D g)
    ((composableR g G).trans (congrArg C.src₀ h.2.1.symm))
  have key : (whiskerLMap D (switch g h).hom).1 ≫
      (dewhiskerL D (whiskerL F h) (whiskerR g G')).hom.1 ≫
        (stackIso (whiskerAssocL D F h) (whiskerAssocM D g G') w').inv =
      (dewhiskerL D (whiskerR g G) (whiskerL F' h)).hom.1 ≫
        (stackIso (whiskerAssocM D g G) (whiskerAssocL D F' h) w).inv ≫
          (switch (whiskerL D g) h).hom.1 := by
    refine eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))
    · exact isEqUpTo_glue (isEqUpTo_whiskerLMap D (isEqUpTo_switch g h rfl rfl) rfl)
        (isEqUpTo_glue (isEqUpTo_dewhiskerL _ _ _ rfl (whiskerL_val _ _ g.2.1.symm)
          (whiskerR_val _ _ h.2.2.symm)) (isEqUpTo_stackIso_inv (p' := Iso.symm _)
            (q' := Iso.symm _) (isEqUpTo_whiskerAssocL D F h rfl g.2.1.symm rfl).isoInv
              (isEqUpTo_whiskerAssocM D g G' rfl rfl h.2.2.symm).isoInv))
    · exact (isEqUpTo_glue (isEqUpTo_dewhiskerL _ _ _ rfl (whiskerR_val _ _ h.2.1.symm)
          (whiskerL_val _ _ g.2.2.symm)) (isEqUpTo_glue (isEqUpTo_stackIso_inv
            (p' := Iso.symm _) (q' := Iso.symm _)
              (isEqUpTo_whiskerAssocM D g G rfl rfl h.2.1.symm).isoInv
                (isEqUpTo_whiskerAssocL D F' h rfl g.2.2.symm rfl).isoInv)
                  (isEqUpTo_switch _ _ rfl rfl))).symm
  have e : (switch (whiskerL D g) h).hom.1 =
      (stackIso (whiskerAssocM D g G) (whiskerAssocL D F' h) w).hom ≫
        (toCellIso (dewhiskerL D (whiskerR g G) (whiskerL F' h))).inv ≫
          (whiskerLMap D (switch g h).hom).1 ≫
            (dewhiskerL D (whiskerL F h) (whiskerR g G')).hom.1 ≫
              (stackIso (whiskerAssocL D F h) (whiskerAssocM D g G') w').inv := by
    rw [key]
    exact ((Iso.hom_inv_id_assoc _ _).symm.trans (congrArg _ (Iso.inv_hom_id_assoc _ _).symm))
  show _ ≫ (stackIso (whiskerAssocL D F h) (whiskerAssocM D g G') w').hom = _
  rw [e]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- An interchange with a 1-morphism in the middle. -/
theorem corresponds_switch_middle (f : D ⟶ D') (F : HomBicategory C b c) (h : G ⟶ G') (w w') :
    Corresponds (stack (whiskerAssocR f F G).hom (whiskerAssocL D' F h).hom w)
      (stack (whiskerAssocL D F h).hom (whiskerAssocR f F G').hom w') (switch (whiskerR f F) h).hom
      (switch f (whiskerL F h)).hom := by
  have := C.pentagon.switch_middle f.1 F.1 h.1 (composableR f F) (composableL F h)
  refine eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).trans ?_))
  · exact isEqUpTo_glue (isEqUpTo_switch _ _ rfl rfl) (isEqUpTo_stackIso (w := w')
      (isEqUpTo_whiskerAssocL D F h f.2.1.symm rfl rfl)
        (isEqUpTo_whiskerAssocR f F G' rfl rfl h.2.2.symm))
  · exact (isEqUpTo_glue (isEqUpTo_stackIso (w := w)
      (isEqUpTo_whiskerAssocR f F G rfl rfl h.2.1.symm)
        (isEqUpTo_whiskerAssocL D' F h f.2.2.symm rfl rfl)) (isEqUpTo_switch _ _ rfl rfl)).symm

end StatementNotions.HomBicategory
