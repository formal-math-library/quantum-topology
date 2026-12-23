/-
Squares of 2-morphisms of a dicategory object beside identity squares.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.StatementNotions.Tricategory.InterchangeSquares
import Canon.StatementNotions.Dicategory.Tricategory.Unitors

/-!
# Squares beside a 1-morphism of a dicategory object

A square of 2-morphisms filled by an isomorphism gives one beside a 1-morphism. A square beside an
identity square of a 2-morphism is, up to isomorphisms of its sides, that square beside a 1-morphism
stacked on an interchange. The naturality squares of the unitors at a composite are stacked as well.

## Main definitions

* `StatementNotions.HomBicategory.whiskerRNat`, `StatementNotions.HomBicategory.whiskerLNat`: a square
  with a 1-morphism on its right or left.

## Main results

* `StatementNotions.HomBicategory.areConjugate_compNat_idNat`,
  `StatementNotions.HomBicategory.areConjugate_idNat_compNat`: a square beside an identity square.
* `StatementNotions.HomBicategory.areConjugate_leftUnitor_comp`,
  `StatementNotions.HomBicategory.areConjugate_rightUnitor_comp`: the unitors at a composite.
-/

universe u v

noncomputable section

open CategoryTheory AlgebraicTricategory FieldTheoryResults
open CategoryTheory.Bicategory hiding pasteNat idNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}

/-- An isomorphism of 2-morphisms with a 1-morphism on its right. -/
def whiskerRIso {D D' : HomBicategory C a b} {h k : D ⟶ D'} (e : h ≅ k) (F : HomBicategory C b c) :
    whiskerR h F ≅ whiskerR k F where
  hom := whiskerRMap e.hom F
  inv := whiskerRMap e.inv F
  hom_inv_id := by rw [← whiskerRMap_comp, e.hom_inv_id, whiskerRMap_id]
  inv_hom_id := by rw [← whiskerRMap_comp, e.inv_hom_id, whiskerRMap_id]

/-- An isomorphism of 2-morphisms with a 1-morphism on its left. -/
def whiskerLIso (D : HomBicategory C a b) {F F' : HomBicategory C b c} {h k : F ⟶ F'} (e : h ≅ k) :
    whiskerL D h ≅ whiskerL D k where
  hom := whiskerLMap D e.hom
  inv := whiskerLMap D e.inv
  hom_inv_id := by rw [← whiskerLMap_comp, e.hom_inv_id, whiskerLMap_id]
  inv_hom_id := by rw [← whiskerLMap_comp, e.inv_hom_id, whiskerLMap_id]

section Right

variable {D D' E E' : HomBicategory C a b} {u : D ⟶ D'} {u' : E ⟶ E'} {x : D ⟶ E} {x' : D' ⟶ E'}

/-- A square of 2-morphisms with a 1-morphism on its right. -/
def whiskerRNat (n : u ≫ x' ≅ x ≫ u') (F : HomBicategory C b c) :
    whiskerR u F ≫ whiskerR x' F ≅ whiskerR x F ≫ whiskerR u' F :=
  (dewhiskerR u x' F).symm ≪≫ whiskerRIso n F ≪≫ dewhiskerR x u' F

/-- A square beside an identity square on its right is the square with a 1-morphism on its right,
stacked on an interchange. -/
theorem areConjugate_compNat_idNat (n : u ≫ x' ≅ x ≫ u') {F F' : HomBicategory C b c}
    (g : F ⟶ F') :
    AreConjugate (Iso.refl _) (Iso.refl _) (besideId x F) (besideId x' F')
      (compNat (composition C) n (idNat g))
      (stackNat (whiskerRNat n F) (switch x' g).symm) := by
  have hT : whiskerLMap E' (idNat g).hom ≫ (dewhiskerL E' (𝟙 F) g).hom ≫
      (expandL E' F).hom ▷ whiskerL E' g ≫ (λ_ (whiskerL E' g)).hom =
        (dewhiskerL E' g (𝟙 F')).hom ≫ whiskerL E' g ◁ (expandL E' F').hom ≫
          (ρ_ (whiskerL E' g)).hom := by
    rw [dewhiskerL_leftUnitor, dewhiskerL_rightUnitor, ← whiskerLMap_comp, idNat, Iso.trans_hom,
      Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have := interchange_square_right (dewhiskerR u x' F) (dewhiskerR x u' F) (whiskerRIso n F)
    (expandL E' F') (expandL E' F) (expandL E F) (dewhiskerL E' g (𝟙 F')) (dewhiskerL E' (𝟙 F) g)
    (whiskerLMap E' (idNat g).hom) hT (switch x' g) (switch u' (𝟙 F)) (switch_id_right u' F)
  show (𝟙 (beside u g) ▷ _ ≫ beside u g ◁ (besideId x' F').hom) ≫
      (stackNat (whiskerRNat n F) (switch x' g).symm).hom =
    ((interchange (dewhiskerR u x' F) (dewhiskerL E' g (𝟙 F')) (switch x' g)).inv ≫
      besideMap n.hom (idNat g).hom ≫
        (interchange (dewhiskerR x u' F) (dewhiskerL E' (𝟙 F) g) (switch u' (𝟙 F))).hom) ≫
      (besideId x F).hom ▷ beside u' g ≫ _ ◁ 𝟙 _
  rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id, Category.assoc,
    Iso.eq_inv_comp, Category.assoc]
  exact this

end Right

section Left

variable {F F' E E' : HomBicategory C b c} {v : F ⟶ F'} {v' : E ⟶ E'} {y : F ⟶ E} {y' : F' ⟶ E'}

/-- A square of 2-morphisms with a 1-morphism on its left. -/
def whiskerLNat (D : HomBicategory C a b) (m : v ≫ y' ≅ y ≫ v') :
    whiskerL D v ≫ whiskerL D y' ≅ whiskerL D y ≫ whiskerL D v' :=
  (dewhiskerL D v y').symm ≪≫ whiskerLIso D m ≪≫ dewhiskerL D y v'

/-- A square beside an identity square on its left is an interchange stacked on the square with a
1-morphism on its left. -/
theorem areConjugate_idNat_compNat {D D' : HomBicategory C a b} (f : D ⟶ D')
    (m : v ≫ y' ≅ y ≫ v') :
    AreConjugate (Iso.refl _) (Iso.refl _) (idBeside D y) (idBeside D' y')
      (compNat (composition C) (idNat f) m) (stackNat (switch f y) (whiskerLNat D' m)) := by
  have hT : whiskerRMap (idNat f).hom F ≫ (dewhiskerR (𝟙 D) f F).hom ≫
      (expandR D F).hom ▷ whiskerR f F ≫ (λ_ (whiskerR f F)).hom =
        (dewhiskerR f (𝟙 D') F).hom ≫ whiskerR f F ◁ (expandR D' F).hom ≫
          (ρ_ (whiskerR f F)).hom := by
    rw [dewhiskerR_leftUnitor, dewhiskerR_rightUnitor, ← whiskerRMap_comp, idNat, Iso.trans_hom,
      Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have := interchange_square_left (expandR D' F) (expandR D' F') (expandR D F)
    (dewhiskerR f (𝟙 D') F) (dewhiskerR (𝟙 D) f F) (whiskerRMap (idNat f).hom F) hT
    (dewhiskerL D' v y') (dewhiskerL D' y v') (whiskerLIso D' m) (switch (𝟙 D') v) (switch f y)
    (switch_id_left D' v)
  show (𝟙 (beside f v) ▷ _ ≫ beside f v ◁ (idBeside D' y').hom) ≫
      (stackNat (switch f y) (whiskerLNat D' m)).hom =
    ((interchange (dewhiskerR f (𝟙 D') F) (dewhiskerL D' v y') (switch (𝟙 D') v)).inv ≫
      besideMap (idNat f).hom m.hom ≫
        (interchange (dewhiskerR (𝟙 D) f F) (dewhiskerL D' y v') (switch f y)).hom) ≫
      (idBeside D y).hom ▷ beside f v' ≫ _ ◁ 𝟙 _
  rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id, Category.assoc,
    Iso.eq_inv_comp, Category.assoc]
  exact this

end Left

section Unitors

variable {D D' D'' : HomBicategory C a b}

/-- The naturality of the left unitor at a composite is stacked. -/
theorem areConjugate_leftUnitor_comp (h : D ⟶ D') (k : D' ⟶ D'') :
    AreConjugate (idBeside _ (h ≫ k) ≪≫ dewhiskerL _ h k) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((leftUnitor C a b).hom.naturality (h ≫ k)) (stackNat (passLeft h) (passLeft k)) := by
  show (((idBeside _ (h ≫ k)).hom ≫ (dewhiskerL _ h k).hom) ▷ leftOne D'' ≫ _ ◁ 𝟙 _) ≫
      (stackNat (passLeft h) (passLeft k)).hom =
    ((idBeside _ (h ≫ k)).hom ▷ leftOne D'' ≫ (passLeft (h ≫ k)).hom) ≫ 𝟙 _ ▷ _ ≫ _ ◁ 𝟙 _
  rw [← passLeft_comp]
  simp [stackNat]

/-- The naturality of the right unitor at a composite is stacked. -/
theorem areConjugate_rightUnitor_comp (h : D ⟶ D') (k : D' ⟶ D'') :
    AreConjugate (besideId (h ≫ k) _ ≪≫ dewhiskerR h k _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((rightUnitor C a b).hom.naturality (h ≫ k)) (stackNat (passRight h) (passRight k)) := by
  show (((besideId (h ≫ k) _).hom ≫ (dewhiskerR h k _).hom) ▷ rightOne D'' ≫ _ ◁ 𝟙 _) ≫
      (stackNat (passRight h) (passRight k)).hom =
    ((besideId (h ≫ k) _).hom ▷ rightOne D'' ≫ (passRight (h ≫ k)).hom) ≫ 𝟙 _ ▷ _ ≫ _ ◁ 𝟙 _
  rw [← passRight_comp]
  simp [stackNat]

end Unitors

end StatementNotions.HomBicategory
