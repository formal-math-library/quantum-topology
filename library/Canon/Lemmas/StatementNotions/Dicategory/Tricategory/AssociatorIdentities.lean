/-
The associator of a dicategory object at identities.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorLaws
import Canon.StatementNotions.Dicategory.Passes

/-!
# The associator at identities

The associator of three 2-morphisms of a dicategory object side by side is made of three parts, one
for each 2-morphism. If one of the 2-morphisms is an identity, its part disappears.

## Main results

* `StatementNotions.HomBicategory.corresponds_assocCell_id_left`,
  `StatementNotions.HomBicategory.corresponds_assocCell_id_middle`,
  `StatementNotions.HomBicategory.corresponds_assocCell_id_right`: one identity.
* `StatementNotions.HomBicategory.corresponds_assocCell_left`,
  `StatementNotions.HomBicategory.corresponds_assocCell_middle`,
  `StatementNotions.HomBicategory.corresponds_assocCell_right`: two identities.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}
  {D D' : HomBicategory C a b} {F F' : HomBicategory C b c} {G G' : HomBicategory C c d}

/-- Three 2-morphisms side by side, the last two first, with the first two together. -/
def regroupBeside (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') :
    beside f (beside g h) ≅ beside f (whiskerR g G) ≫ whiskerL D' (whiskerL F' h) :=
  whiskerLeftIso _ (dewhiskerL D' (whiskerR g G) (whiskerL F' h)) ≪≫ (α_ _ _ _).symm

/-- The associator is made of those of the first two 2-morphisms and of the last one. -/
theorem corresponds_assocCell (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') :
    Corresponds (assocCell f g h).hom (stackIso (assocPair f g G) (whiskerAssocL D' F' h)
      ((isOver_assocPair f g G).composable (isOver_whiskerAssocL D' F' h))).hom (𝟙 _)
        (regroupBeside f g h).hom := by
  rw [assocCell_hom]
  exact (Category.id_comp _).trans ((Category.assoc _ _ _).trans ((congrArg _
    (toCellIso (regroupBeside f g h)).inv_hom_id).trans (Category.comp_id _))).symm

/-- The associator of the first two 2-morphisms, the first an identity. -/
theorem corresponds_assocPair_id_left (D : HomBicategory C a b) (g : F ⟶ F')
    (G : HomBicategory C c d) : Corresponds (assocPair (𝟙 D) g G).hom (whiskerAssocM D g G).hom
      (whiskerRMap (idBeside D g).hom G) (idBeside D (whiskerR g G)).hom := by
  have i := isOver_idMap (assocTight D F G).1.hom
  have k := ((corresponds_whiskerAssocR_id D F G).whiskerRight
    ((isOver_whiskerAssocR (𝟙 D) F G).composable (isOver_whiskerAssocM D g G))
    (i.composable (isOver_whiskerAssocM D g G))).comp (corresponds_leftUnitor _
      (isOver_whiskerAssocM D g G).1 (i.composable (isOver_whiskerAssocM D g G)))
  refine ((corresponds_assocPair (𝟙 D) g G).comp k).congr' ?_ (Category.id_comp _)
  rw [idBeside, Iso.trans_hom, whiskerRightIso_hom, whiskerRMap_comp, comp_whiskerRight,
    Category.assoc, ← dewhiskerR_leftUnitor, ← reassoc_of% whiskerRMap_whiskerRight]

/-- The associator of the first two 2-morphisms, the second an identity. -/
theorem corresponds_assocPair_id_right (f : D ⟶ D') (F : HomBicategory C b c)
    (G : HomBicategory C c d) : Corresponds (assocPair f (𝟙 F) G).hom (whiskerAssocR f F G).hom
      (whiskerRMap (besideId f F).hom G)
      (besideMap (𝟙 f) (expandR F G).hom ≫ (besideId f (hcomp F G)).hom) := by
  have i := isOver_idMap (assocTight D' F G).1.hom
  have k := ((corresponds_whiskerAssocM_id D' F G).whiskerLeft
    ((isOver_whiskerAssocR f F G).composable (isOver_whiskerAssocM D' (𝟙 F) G))
    ((isOver_whiskerAssocR f F G).composable i)).comp (corresponds_rightUnitor _
      (isOver_whiskerAssocR f F G).2 ((isOver_whiskerAssocR f F G).composable i))
  refine ((corresponds_assocPair f (𝟙 F) G).comp k).congr' ?_ ((Category.id_comp _).trans ?_)
  · rw [besideId, Iso.trans_hom, whiskerLeftIso_hom, whiskerRMap_comp, whiskerLeft_comp,
      Category.assoc, ← dewhiskerR_rightUnitor, ← reassoc_of% whiskerRMap_whiskerLeft]
  · simp only [besideMap, besideId, whiskerRMap_id, id_whiskerRight, Category.id_comp,
      Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]

/-- The associator, the third 2-morphism an identity. -/
theorem corresponds_assocCell_id_right (f : D ⟶ D') (g : F ⟶ F') (G : HomBicategory C c d) :
    Corresponds (assocCell f g (𝟙 G)).hom (assocPair f g G).hom (besideId (beside f g) G).hom
      (besideMap (𝟙 f) (besideId g G).hom) := by
  have i := isOver_idMap (assocTight D' F' G).1.hom
  have k := ((corresponds_whiskerAssocL_id D' F' G).whiskerLeft
    ((isOver_assocPair f g G).composable (isOver_whiskerAssocL D' F' (𝟙 G)))
    ((isOver_assocPair f g G).composable i)).comp (corresponds_rightUnitor _
      (isOver_assocPair f g G).2 ((isOver_assocPair f g G).composable i))
  refine ((corresponds_assocCell f g (𝟙 G)).comp k).congr' (Category.id_comp _) ?_
  have h : (dewhiskerL D' (whiskerR g G) (whiskerL F' (𝟙 G))).hom ≫ whiskerL D' (whiskerR g G) ◁
      (whiskerLMap D' (expandL F' G).hom ≫ (expandL D' (hcomp F' G)).hom) ≫ (ρ_ _).hom =
        whiskerLMap D' (besideId g G).hom := by
    rw [besideId, Iso.trans_hom, whiskerLeftIso_hom, whiskerLMap_comp, whiskerLeft_comp,
      Category.assoc, ← dewhiskerL_rightUnitor, ← reassoc_of% whiskerLMap_whiskerLeft]
  rw [besideMap, whiskerRMap_id, id_whiskerRight, Category.id_comp, ← h, regroupBeside,
    Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  bicategory

/-- The associator, the first 2-morphism an identity. -/
theorem corresponds_assocCell_id_left (D : HomBicategory C a b) (g : F ⟶ F') (h : G ⟶ G') :
    Corresponds (assocCell (𝟙 D) g h).hom (stackIso (whiskerAssocM D g G) (whiskerAssocL D F' h)
        ((isOver_whiskerAssocM D g G).composable (isOver_whiskerAssocL D F' h))).hom
      (whiskerRMap (idBeside D g).hom G ▷ whiskerL (hcomp D F') h)
      ((idBeside D (beside g h)).hom ≫ (dewhiskerL D (whiskerR g G) (whiskerL F' h)).hom) := by
  have k := (corresponds_assocPair_id_left D g G).whiskerRight
    ((isOver_assocPair (𝟙 D) g G).composable (isOver_whiskerAssocL D F' h))
    ((isOver_whiskerAssocM D g G).composable (isOver_whiskerAssocL D F' h))
  refine ((corresponds_assocCell (𝟙 D) g h).comp k).congr' (Category.id_comp _) ?_
  simp only [idBeside, regroupBeside, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, comp_whiskerRight, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
  bicategory

/-- The associator, the second 2-morphism an identity. -/
theorem corresponds_assocCell_id_middle (f : D ⟶ D') (F : HomBicategory C b c) (h : G ⟶ G') :
    Corresponds (assocCell f (𝟙 F) h).hom (stackIso (whiskerAssocR f F G) (whiskerAssocL D' F h)
        ((isOver_whiskerAssocR f F G).composable (isOver_whiskerAssocL D' F h))).hom
      (whiskerRMap (besideId f F).hom G ▷ whiskerL (hcomp D' F) h)
      (whiskerR f (hcomp F G) ◁ whiskerLMap D' (idBeside F h).hom) := by
  have k := (corresponds_assocPair_id_right f F G).whiskerRight
    ((isOver_assocPair f (𝟙 F) G).composable (isOver_whiskerAssocL D' F h))
    ((isOver_whiskerAssocR f F G).composable (isOver_whiskerAssocL D' F h))
  refine ((corresponds_assocCell f (𝟙 F) h).comp k).congr' (Category.id_comp _) ?_
  rw [idBeside, Iso.trans_hom, whiskerRightIso_hom, whiskerLMap_comp, ← dewhiskerL_leftUnitor,
    reassoc_of% whiskerLMap_whiskerRight, besideMap, whiskerRMap_id, id_whiskerRight,
    Category.id_comp, besideId, regroupBeside, Iso.trans_hom, whiskerLeftIso_hom, Iso.trans_hom,
    whiskerLeftIso_hom, Iso.symm_hom]
  bicategory

/-- The associator, the second and the third 2-morphism identities. -/
theorem corresponds_assocCell_left (f : D ⟶ D') (F : HomBicategory C b c)
    (G : HomBicategory C c d) : Corresponds (assocCell f (𝟙 F) (𝟙 G)).hom (whiskerAssocR f F G).hom
      ((besideId (beside f (𝟙 F)) G).hom ≫ whiskerRMap (besideId f F).hom G)
      (besideMap (𝟙 f) (besideId (𝟙 F) G).hom ≫ besideMap (𝟙 f) (expandR F G).hom ≫
        (besideId f (hcomp F G)).hom) :=
  (corresponds_assocCell_id_right f (𝟙 F) G).comp (corresponds_assocPair_id_right f F G)

/-- The associator, the first and the third 2-morphism identities. -/
theorem corresponds_assocCell_middle (D : HomBicategory C a b) (g : F ⟶ F')
    (G : HomBicategory C c d) : Corresponds (assocCell (𝟙 D) g (𝟙 G)).hom (whiskerAssocM D g G).hom
      ((besideId (beside (𝟙 D) g) G).hom ≫ whiskerRMap (idBeside D g).hom G)
      (besideMap (𝟙 (𝟙 D)) (besideId g G).hom ≫ (idBeside D (whiskerR g G)).hom) :=
  (corresponds_assocCell_id_right (𝟙 D) g G).comp (corresponds_assocPair_id_left D g G)

/-- The associator, the first and the second 2-morphism identities. -/
theorem corresponds_assocCell_right (D : HomBicategory C a b) (F : HomBicategory C b c)
    (h : G ⟶ G') : Corresponds (assocCell (𝟙 D) (𝟙 F) h).hom (whiskerAssocL D F h).hom
      (besideMap ((idBeside D (𝟙 F)).hom ≫ (expandL D F).hom) (𝟙 h) ≫ (idBeside (hcomp D F) h).hom)
      ((idBeside D (beside (𝟙 F) h)).hom ≫ whiskerLMap D (idBeside F h).hom) := by
  have i := isOver_idMap (assocTight D F G).1.hom
  have k := ((corresponds_whiskerAssocM_id D F G).whiskerRight
    ((isOver_whiskerAssocM D (𝟙 F) G).composable (isOver_whiskerAssocL D F h))
    (i.composable (isOver_whiskerAssocL D F h))).comp (corresponds_leftUnitor _
      (isOver_whiskerAssocL D F h).1 (i.composable (isOver_whiskerAssocL D F h)))
  refine ((corresponds_assocCell_id_left D (𝟙 F) h).comp k).congr' ?_ ?_
  · rw [besideMap, whiskerLMap_id, whiskerLeft_id, Category.comp_id, whiskerRMap_comp,
      idBeside.eq_def (hcomp D F)]
    simp
  · rw [idBeside.eq_def F h, Iso.trans_hom, whiskerRightIso_hom, whiskerLMap_comp,
      ← dewhiskerL_leftUnitor, reassoc_of% whiskerLMap_whiskerRight]
    simp

end StatementNotions.HomBicategory
