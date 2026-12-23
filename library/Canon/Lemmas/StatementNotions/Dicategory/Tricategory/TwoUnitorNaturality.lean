/-
The 2-unitors of a dicategory object are natural.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.Associator
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorIdentities
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.TwoUnitorLaws

/-!
# The 2-unitors are natural

The 2-unitors of a dicategory object commute with two 2-morphisms side by side, as the components of
a modification must. This follows from the laws for one 2-morphism, because the squares of the
associator, of composition and of the unitors at two 2-morphisms are stacks of squares at one.

## Main results

* `StatementNotions.HomBicategory.commutes_left`, `StatementNotions.HomBicategory.commutes_middle`,
  `StatementNotions.HomBicategory.commutes_right`: the laws of the three 2-unitors.
-/

universe u v

noncomputable section

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open CategoryTheory.Bicategory hiding pasteNat idNat
open AlgebraicTricategory (pasteNat compNat idNat)
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}
  {D D' : HomBicategory C a b} {F F' : HomBicategory C b c} {G G' : HomBicategory C c d}

/-! ### The associator at an identity -/

/-- Corresponding isomorphisms of 2-morphisms make conjugate squares. -/
theorem Corresponds.areConjugate {X Y X' Y' : HomBicategory C a b} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'}
    {φ : Tight X X'} {ψ : Tight Y Y'} {p : f.1 ≅ g.1} {p' : f'.1 ≅ g'.1} {i : f ≅ f'} {j : g ≅ g'}
    (k : Corresponds p.hom p'.hom i.hom j.hom) (h : IsOver φ.1.hom ψ.1.hom p.hom)
    (h' : IsOver φ.1.hom ψ.1.hom p'.hom) :
    AreConjugate i j (Iso.refl _) (Iso.refl _) (companionCell φ ψ p h)
      (companionCell φ ψ p' h') := by
  have := companionCell_naturality h h' k
  simp only [AreConjugate, Iso.refl_hom, whiskerLeft_id, id_whiskerRight, Category.comp_id,
    Category.id_comp, this]

/-- The square of two isomorphisms of 2-cells, one above the other. -/
theorem companionCell_stackIso {X Y Z X' Y' Z' : HomBicategory C a b} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight Z Z'}
    {p : f.1 ≅ f'.1} {q : g.1 ≅ g'.1} (h : IsOver φ.1.hom ψ.1.hom p.hom)
    (h' : IsOver ψ.1.hom χ.1.hom q.hom) :
    companionCell φ χ (stackIso p q (h.composable h')) (h.stack h') =
      stackNat (companionCell φ ψ p h) (companionCell ψ χ q h') := by
  ext
  rw [companionCell_stack h h']
  simp [stackNat]

/-- The associator at three 2-morphisms, the first an identity. -/
theorem areConjugate_assocSquare_id_left (D : HomBicategory C a b) (g : F ⟶ F') (h : G ⟶ G') :
    AreConjugate (whiskerRightIso (whiskerRIso (idBeside D g) G) (whiskerL (hcomp D F') h))
      (idBeside D (beside g h) ≪≫ dewhiskerL D (whiskerR g G) (whiskerL F' h)) (Iso.refl _)
      (Iso.refl _) (assocSquare (𝟙 D) g h) (stackNat (assocNatM D g G) (assocNatL D F' h)) := by
  have := Corresponds.areConjugate
    (i := whiskerRightIso (whiskerRIso (idBeside D g) G) (whiskerL (hcomp D F') h))
    (j := idBeside D (beside g h) ≪≫ dewhiskerL D (whiskerR g G) (whiskerL F' h))
    (corresponds_assocCell_id_left D g h) (isOver_assocCell _ _ _)
    ((isOver_whiskerAssocM D g G).stack (isOver_whiskerAssocL D F' h))
  rwa [companionCell_stackIso] at this

/-- The associator at three 2-morphisms, the second an identity. -/
theorem areConjugate_assocSquare_id_middle (f : D ⟶ D') (F : HomBicategory C b c) (h : G ⟶ G') :
    AreConjugate (whiskerRightIso (whiskerRIso (besideId f F) G) (whiskerL (hcomp D' F) h))
      (whiskerLeftIso (whiskerR f (hcomp F G)) (whiskerLIso D' (idBeside F h))) (Iso.refl _)
      (Iso.refl _) (assocSquare f (𝟙 F) h) (stackNat (assocNatR f F G) (assocNatL D' F h)) := by
  have := Corresponds.areConjugate
    (i := whiskerRightIso (whiskerRIso (besideId f F) G) (whiskerL (hcomp D' F) h))
    (j := whiskerLeftIso (whiskerR f (hcomp F G)) (whiskerLIso D' (idBeside F h)))
    (corresponds_assocCell_id_middle f F h) (isOver_assocCell _ _ _)
    ((isOver_whiskerAssocR f F G).stack (isOver_whiskerAssocL D' F h))
  rwa [companionCell_stackIso] at this

/-- The associator at three 2-morphisms, the third an identity. -/
theorem areConjugate_assocSquare_id_right (f : D ⟶ D') (g : F ⟶ F') (G : HomBicategory C c d) :
    AreConjugate (besideId (beside f g) G ≪≫ dewhiskerR (whiskerR f F) (whiskerL D' g) G)
      (whiskerLeftIso (whiskerR f (hcomp F G)) (whiskerLIso D' (besideId g G))) (Iso.refl _)
      (Iso.refl _) (assocSquare f g (𝟙 G)) (stackNat (assocNatR f F G) (assocNatM D' g G)) := by
  have e : besideMap (𝟙 f) (besideId g G).hom ≫ 𝟙 (beside f (whiskerR g G)) =
      (whiskerLeftIso (whiskerR f (hcomp F G)) (whiskerLIso D' (besideId g G))).hom := by
    rw [besideMap, whiskerRMap_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    rfl
  have k : Corresponds (assocCell f g (𝟙 G)).hom
      (stackIso (whiskerAssocR f F G) (whiskerAssocM D' g G)
        ((isOver_whiskerAssocR f F G).composable (isOver_whiskerAssocM D' g G))).hom
      (besideId (beside f g) G ≪≫ dewhiskerR (whiskerR f F) (whiskerL D' g) G).hom
      (whiskerLeftIso (whiskerR f (hcomp F G)) (whiskerLIso D' (besideId g G))).hom :=
    ((corresponds_assocCell_id_right f g G).comp (corresponds_assocPair f g G)).congr' rfl e
  have := k.areConjugate (isOver_assocCell _ _ _)
    ((isOver_whiskerAssocR f F G).stack (isOver_whiskerAssocM D' g G))
  rwa [companionCell_stackIso] at this

/-! ### Squares side by side -/

section

variable {X X' Y Y' : HomBicategory C a b} {V V' W W' : HomBicategory C b c}

/-- Conjugate squares with a 1-morphism on the right. -/
theorem areConjugate_whiskerRNat {u u₀ : X ⟶ X'} {u' : Y ⟶ Y'} {x : X ⟶ Y} {x' : X' ⟶ Y'}
    (i : u ≅ u₀) (n : u₀ ≫ x' ≅ x ≫ u') (F : HomBicategory C b c) :
    AreConjugate (whiskerRIso i F) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (whiskerRNat (whiskerRightIso i x' ≪≫ n) F) (whiskerRNat n F) := by
  show (whiskerRMap i.hom F ▷ whiskerR x' F ≫ _ ◁ 𝟙 _) ≫ (dewhiskerR u₀ x' F).inv ≫
      whiskerRMap n.hom F ≫ (dewhiskerR x u' F).hom =
    ((dewhiskerR u x' F).inv ≫ whiskerRMap (i.hom ▷ x' ≫ n.hom) F ≫ (dewhiskerR x u' F).hom) ≫
      𝟙 _ ▷ _ ≫ _ ◁ 𝟙 _
  rw [whiskerRMap_comp, whiskerLeft_id, whiskerLeft_id, id_whiskerRight, Category.comp_id,
    Category.comp_id, Category.comp_id, Iso.eq_inv_comp, ← reassoc_of% whiskerRMap_whiskerRight,
    Iso.hom_inv_id_assoc, Category.assoc]

/-- Conjugate squares with a 1-morphism on the left. -/
theorem areConjugate_whiskerLNat (D : HomBicategory C a b) {u u₀ : V ⟶ V'} {u' : W ⟶ W'} {x : V ⟶ W}
    {x' : V' ⟶ W'} (i : u ≅ u₀) (n : u₀ ≫ x' ≅ x ≫ u') :
    AreConjugate (whiskerLIso D i) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (whiskerLNat D (whiskerRightIso i x' ≪≫ n)) (whiskerLNat D n) := by
  show (whiskerLMap D i.hom ▷ whiskerL D x' ≫ _ ◁ 𝟙 _) ≫ (dewhiskerL D u₀ x').inv ≫
      whiskerLMap D n.hom ≫ (dewhiskerL D x u').hom =
    ((dewhiskerL D u x').inv ≫ whiskerLMap D (i.hom ▷ x' ≫ n.hom) ≫ (dewhiskerL D x u').hom) ≫
      𝟙 _ ▷ _ ≫ _ ◁ 𝟙 _
  rw [whiskerLMap_comp, whiskerLeft_id, whiskerLeft_id, id_whiskerRight, Category.comp_id,
    Category.comp_id, Category.comp_id, Iso.eq_inv_comp, ← reassoc_of% whiskerLMap_whiskerRight,
    Iso.hom_inv_id_assoc, Category.assoc]

/-- Two squares of 2-morphisms side by side. -/
def besideNat {u : X ⟶ X'} {u' : Y ⟶ Y'} {x : X ⟶ Y} {x' : X' ⟶ Y'} {v : V ⟶ V'} {v' : W ⟶ W'}
    {y : V ⟶ W} {y' : V' ⟶ W'} (m : u ≫ x' ≅ x ≫ u') (n : v ≫ y' ≅ y ≫ v') :
    beside u v ≫ beside x' y' ≅ beside x y ≫ beside u' v' :=
  compNat (composition C) m n

/-- A square beside an identity square on its right. -/
theorem areConjugate_besideNat_idNat {u u₀ : X ⟶ X'} {u' : Y ⟶ Y'} {x : X ⟶ Y} {x' : X' ⟶ Y'}
    (i : u ≅ u₀) (n : u₀ ≫ x' ≅ x ≫ u') (g : F ⟶ F') :
    AreConjugate (whiskerRightIso (whiskerRIso i F) (whiskerL X' g)) (Iso.refl (beside u' g))
      (besideId x F) (besideId x' F') (besideNat (whiskerRightIso i x' ≪≫ n) (idNat g))
      (stackNat (whiskerRNat n F) (switch x' g).symm) := by
  have k : AreConjugate (Iso.refl (beside u g)) (Iso.refl (beside u' g)) (besideId x F)
      (besideId x' F') (besideNat (whiskerRightIso i x' ≪≫ n) (idNat g))
      (stackNat (whiskerRNat (whiskerRightIso i x' ≪≫ n) F) (switch x' g).symm) :=
    areConjugate_compNat_idNat _ g
  exact (k.trans ((areConjugate_whiskerRNat i n F).stack_left (switch x' g).symm)).congr

/-- A square beside an identity square on its left. -/
theorem areConjugate_idNat_besideNat {v v₀ : V ⟶ V'} {v' : W ⟶ W'} {y : V ⟶ W} {y' : V' ⟶ W'}
    (f : D ⟶ D') (i : v ≅ v₀) (n : v₀ ≫ y' ≅ y ≫ v') :
    AreConjugate (whiskerLeftIso (whiskerR f V) (whiskerLIso D' i)) (Iso.refl (beside f v'))
      (idBeside D y) (idBeside D' y') (besideNat (idNat f) (whiskerRightIso i y' ≪≫ n))
      (stackNat (switch f y) (whiskerLNat D' n)) := by
  have k : AreConjugate (Iso.refl (beside f v)) (Iso.refl (beside f v')) (idBeside D y)
      (idBeside D' y') (besideNat (idNat f) (whiskerRightIso i y' ≪≫ n))
      (stackNat (switch f y) (whiskerLNat D' (whiskerRightIso i y' ≪≫ n))) :=
    areConjugate_idNat_compNat f _
  exact (k.trans ((areConjugate_whiskerLNat D' i n).stack_right (switch f y))).congr

end

/-! ### The laws of the 2-unitors -/

/-- The naturality of the left unitor. -/
def leftNat (f : D ⟶ D') : beside (𝟙 (idOne C a)) f ≫ leftOne D' ≅ leftOne D ≫ f :=
  (leftUnitor C a b).hom.naturality f

/-- The naturality of the right unitor. -/
def rightNat (f : D ⟶ D') : beside f (𝟙 (idOne C b)) ≫ rightOne D' ≅ rightOne D ≫ f :=
  (rightUnitor C a b).hom.naturality f

/-- The naturality of the left unitor at two 2-morphisms side by side. -/
theorem areConjugate_leftNat (f : D ⟶ D') (g : F ⟶ F') :
    AreConjugate (idBeside _ (beside f g) ≪≫ dewhiskerL _ (whiskerR f F) (whiskerL D' g))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (leftNat (beside f g))
        (stackNat (passLeft (whiskerR f F)) (passLeft (whiskerL D' g))) :=
  areConjugate_leftUnitor_comp (whiskerR f F) (whiskerL D' g)

/-- The naturality of the right unitor at two 2-morphisms side by side. -/
theorem areConjugate_rightNat (f : D ⟶ D') (g : F ⟶ F') :
    AreConjugate (besideId (beside f g) _ ≪≫ dewhiskerR (whiskerR f F) (whiskerL D' g) _)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (rightNat (beside f g))
        (stackNat (passRight (whiskerR f F)) (passRight (whiskerL D' g))) :=
  areConjugate_rightUnitor_comp (whiskerR f F) (whiskerL D' g)

/-- The left 2-unitor is natural. -/
theorem commutes_left (f : D ⟶ D') (g : F ⟶ F') :
    Commutes (besideNat (leftNat f) (idNat g))
      (pasteNat (assocSquare (𝟙 (idOne C a)) f g) (leftNat (beside f g)))
      (besideId (leftOne D) F ≪≫ leftSide D F) (besideId (leftOne D') F' ≪≫ leftSide D' F') := by
  have k := areConjugate_besideNat_idNat (idBeside (idOne C a) f) (passLeft f) g
  have l : AreConjugate _ _ (Iso.refl (assocOne (idOne C a) D F ≫ leftOne (hcomp D F)))
      (Iso.refl (assocOne (idOne C a) D' F' ≫ leftOne (hcomp D' F'))) _ _ :=
    ((areConjugate_assocSquare_id_left (idOne C a) f g).paste (areConjugate_leftNat f g)).congr
      rfl rfl
  rw [pasteNat_stackNat] at l
  exact (Commutes.of_conjugate k l ((commutes_leftSide_whiskerR f F).stack
    (commutes_leftSide_whiskerL D' g))).congr (congrArg (_ ≫ ·) (Category.comp_id _))
      (congrArg (_ ≫ ·) (Category.comp_id _))

/-- The middle 2-unitor is natural. -/
theorem commutes_middle (f : D ⟶ D') (g : F ⟶ F') :
    Commutes (besideNat (rightNat f) (idNat g))
      (pasteNat (assocSquare f (𝟙 (idOne C b)) g) (besideNat (idNat f) (leftNat g)))
      (besideId (rightOne D) F ≪≫ middleSide D F ≪≫ whiskerLeftIso _ (idBeside D (leftOne F)).symm)
      (besideId (rightOne D') F' ≪≫ middleSide D' F' ≪≫
        whiskerLeftIso _ (idBeside D' (leftOne F')).symm) := by
  have k := areConjugate_besideNat_idNat (besideId f (idOne C b)) (passRight f) g
  have l : AreConjugate _ _ (whiskerLeftIso (assocOne D (idOne C b) F) (idBeside D (leftOne F)))
      (whiskerLeftIso (assocOne D' (idOne C b) F') (idBeside D' (leftOne F'))) _ _ :=
    ((areConjugate_assocSquare_id_middle f (idOne C b) g).paste
      (areConjugate_idNat_besideNat f (idBeside (idOne C b) g) (passLeft g))).congr rfl rfl
  rw [pasteNat_stackNat] at l
  exact (Commutes.of_conjugate k l ((commutes_middleSide_whiskerR f F).stack
    (commutes_middleSide_whiskerL D' g))).congr rfl rfl

/-- The right 2-unitor is natural. -/
theorem commutes_right (f : D ⟶ D') (g : F ⟶ F') :
    Commutes (rightNat (beside f g))
      (pasteNat (assocSquare f g (𝟙 (idOne C c))) (besideNat (idNat f) (rightNat g)))
      (rightSide D F ≪≫ whiskerLeftIso _ (idBeside D (rightOne F)).symm)
      (rightSide D' F' ≪≫ whiskerLeftIso _ (idBeside D' (rightOne F')).symm) := by
  have k := areConjugate_rightNat f g
  have l : AreConjugate _ _ (whiskerLeftIso (assocOne D F (idOne C c)) (idBeside D (rightOne F)))
      (whiskerLeftIso (assocOne D' F' (idOne C c)) (idBeside D' (rightOne F'))) _ _ :=
    ((areConjugate_assocSquare_id_right f g (idOne C c)).paste
      (areConjugate_idNat_besideNat f (besideId g (idOne C c)) (passRight g))).congr rfl rfl
  rw [pasteNat_stackNat] at l
  exact (Commutes.of_conjugate k l ((commutes_rightSide_whiskerR f F).stack
    (commutes_rightSide_whiskerL D' g))).congr (Category.id_comp _) (Category.id_comp _)

end StatementNotions.HomBicategory
