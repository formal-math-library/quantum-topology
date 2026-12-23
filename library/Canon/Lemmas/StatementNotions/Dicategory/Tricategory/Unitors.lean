/-
Laws of the unitors of the tricategory of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Passes
import Canon.StatementNotions.Dicategory.Composition

/-!
# Laws of the unitors

An identity 1-morphism beside a 2-morphism of a dicategory object is absorbed after it or before it.
This is natural and compatible with identities and composites, as a transformation between
pseudofunctors must be.

## Main results

* `StatementNotions.HomBicategory.leftOne_naturality`, `StatementNotions.HomBicategory.leftOne_id`,
  `StatementNotions.HomBicategory.leftOne_comp`: an identity on the left.
* `StatementNotions.HomBicategory.rightOne_naturality`, `StatementNotions.HomBicategory.rightOne_id`,
  `StatementNotions.HomBicategory.rightOne_comp`: an identity on the right.
-/

universe u v

open CategoryTheory Bicategory FieldTheoryResults
open scoped CategoryTheory.Prod

namespace StatementNotions.HomBicategory

attribute [local instance] TwoCell.category

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}
  {D D' D'' : HomBicategory C a b}

/-- The unit constraint of composition with a fixed 1-morphism on the left. -/
theorem sectR_comp_composition_mapId (D : HomBicategory C a b) (F : HomBicategory C b c) :
    (((Prod.sectR D (HomBicategory C b c)).toPseudofunctor.comp
      (composition C a b c)).mapId F).hom = (idBeside D (𝟙 F)).hom ≫ (expandL D F).hom :=
  (congrArg (· ≫ ((composition C a b c).mapId (D, F)).hom) ((composition C a b c).map₂_id _)).trans
    ((Category.id_comp _).trans (Category.assoc _ _ _).symm)

/-- The unit constraint of composition with a fixed 1-morphism on the right. -/
theorem sectL_comp_composition_mapId (D : HomBicategory C a b) (F : HomBicategory C b c) :
    (((Prod.sectL (HomBicategory C a b) F).toPseudofunctor.comp
      (composition C a b c)).mapId D).hom = (besideId (𝟙 D) F).hom ≫ (expandR D F).hom :=
  (congrArg (· ≫ ((composition C a b c).mapId (D, F)).hom) ((composition C a b c).map₂_id _)).trans
    ((Category.id_comp _).trans ((Category.assoc _ _ _).symm.trans (besideId_id D F).symm))

/-! ### Identities on the left -/

/-- Absorbing an identity on the left is natural in 3-morphisms. -/
theorem leftOne_naturality {h k : D ⟶ D'} (f : h ⟶ k) :
    besideMap (𝟙 (𝟙 (idOne C a))) f ▷ leftOne D' ≫ (idBeside _ k).hom ▷ leftOne D' ≫
        (passLeft k).hom =
      ((idBeside _ h).hom ▷ leftOne D' ≫ (passLeft h).hom) ≫ leftOne D ◁ f := by
  rw [← comp_whiskerRight_assoc, idBeside_naturality, comp_whiskerRight_assoc, passLeft_naturality,
    Category.assoc]

/-- Absorbing an identity on the left of an identity. -/
theorem leftOne_id (D : HomBicategory C a b) :
    (idBeside _ (𝟙 D)).hom ▷ leftOne D ≫ (passLeft (𝟙 D)).hom =
      ((idBeside _ (𝟙 D)).hom ≫ (expandL (idOne C a) D).hom) ▷ leftOne D ≫ (λ_ (leftOne D)).hom ≫
        (ρ_ (leftOne D)).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, comp_whiskerRight, Category.assoc, Category.assoc,
    passLeft_id]

/-- Absorbing an identity on the left of a composite. -/
theorem leftOne_comp (h : D ⟶ D') (k : D' ⟶ D'') :
    (idBeside _ (h ≫ k)).hom ▷ leftOne D'' ≫ (passLeft (h ≫ k)).hom =
      (besideMap (ρ_ (𝟙 (idOne C a))).inv (𝟙 (h ≫ k)) ≫
        (interchange (dewhiskerR (𝟙 (idOne C a)) (𝟙 (idOne C a)) D) (dewhiskerL (idOne C a) h k)
          (switch (𝟙 (idOne C a)) h)).hom) ▷ leftOne D'' ≫ (α_ _ _ _).hom ≫
        beside (𝟙 (idOne C a)) h ◁ ((idBeside _ k).hom ▷ leftOne D'' ≫ (passLeft k).hom) ≫
          (α_ _ _ _).inv ≫ ((idBeside _ h).hom ▷ leftOne D' ≫ (passLeft h).hom) ▷ k ≫
            (α_ _ _ _).hom := by
  rw [← passLeft_comp]
  exact squares_side_by_side (idBeside_comp (idOne C a) h k) (passLeft h).hom (passLeft k).hom

/-! ### Identities on the right -/

/-- Absorbing an identity on the right is natural in 3-morphisms. -/
theorem rightOne_naturality {h k : D ⟶ D'} (f : h ⟶ k) :
    besideMap f (𝟙 (𝟙 (idOne C b))) ▷ rightOne D' ≫ (besideId k _).hom ▷ rightOne D' ≫
        (passRight k).hom =
      ((besideId h _).hom ▷ rightOne D' ≫ (passRight h).hom) ≫ rightOne D ◁ f := by
  rw [← comp_whiskerRight_assoc, besideId_naturality, comp_whiskerRight_assoc,
    passRight_naturality, Category.assoc]

/-- Absorbing an identity on the right of an identity. -/
theorem rightOne_id (D : HomBicategory C a b) :
    (besideId (𝟙 D) _).hom ▷ rightOne D ≫ (passRight (𝟙 D)).hom =
      ((besideId (𝟙 D) _).hom ≫ (expandR D (idOne C b)).hom) ▷ rightOne D ≫
        (λ_ (rightOne D)).hom ≫ (ρ_ (rightOne D)).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, comp_whiskerRight, Category.assoc, Category.assoc,
    passRight_id]

/-- Absorbing an identity on the right of a composite. -/
theorem rightOne_comp (h : D ⟶ D') (k : D' ⟶ D'') :
    (besideId (h ≫ k) _).hom ▷ rightOne D'' ≫ (passRight (h ≫ k)).hom =
      (besideMap (𝟙 (h ≫ k)) (λ_ (𝟙 (idOne C b))).inv ≫
        (interchange (dewhiskerR h k (idOne C b)) (dewhiskerL D'' (𝟙 (idOne C b)) (𝟙 (idOne C b)))
          (switch k (𝟙 (idOne C b)))).hom) ▷ rightOne D'' ≫ (α_ _ _ _).hom ≫
        beside h (𝟙 (idOne C b)) ◁ ((besideId k _).hom ▷ rightOne D'' ≫ (passRight k).hom) ≫
          (α_ _ _ _).inv ≫ ((besideId h _).hom ▷ rightOne D' ≫ (passRight h).hom) ▷ k ≫
            (α_ _ _ _).hom := by
  rw [← passRight_comp]
  exact squares_side_by_side (besideId_comp h k (idOne C b)) (passRight h).hom (passRight k).hom

end StatementNotions.HomBicategory
