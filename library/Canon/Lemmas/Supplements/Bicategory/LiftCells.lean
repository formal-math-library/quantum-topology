import Canon.Lemmas.Bicategory.OverCell

/-!
# Homomorphisms of bicategories with given cells

Let `F : A ⥤ᵖ D` and `G : C ⥤ᵖ D` be homomorphisms of bicategories, with objects, 1-cells and
2-cells of `A` given over those of `G`.  If `F` is bijective on the 2-cells between the 1-cells of
`A`, seen from the values of `G`, then the given cells are those of a homomorphism `C ⥤ᵖ A`: its
comparisons are the unique 2-cells over those of `G`.

## Main definitions

* `Supplements.LiftCells F G`: cells of `A` over those of `G`.
* `Supplements.LiftCells.lift`: the homomorphism with these values.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

noncomputable section

namespace Supplements

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- Objects, 1-cells and 2-cells of `A` over those of `G`, where every 2-cell of `D` between 1-cells
of `A` comes from exactly one of `A`. -/
structure LiftCells (F : A ⥤ᵖ D) (G : C ⥤ᵖ D) where
  /-- The object over the value of `G`. -/
  obj : C → A
  /-- The 1-cell over the value of `G`. -/
  map {a b : C} : (a ⟶ b) → (obj a ⟶ obj b)
  /-- The 2-cell over the value of `G`. -/
  map₂ {a b : C} {f g : a ⟶ b} : (f ⟶ g) → (map f ⟶ map g)
  /-- The 1-cell from the value of `G` to that of `F`. -/
  app (c : C) : G.obj c ⟶ F.obj (obj c)
  /-- The square under the 1-cell over the value of `G`. -/
  square {a b : C} (f : a ⟶ b) : G.map f ≫ app b ≅ app a ≫ F.map (map f)
  /-- The 2-cells lie over those of `G`. -/
  overCell {a b : C} {f g : a ⟶ b} (η : f ⟶ g) :
    F.OverCell (square f) (square g) (G.map₂ η) (map₂ η)
  /-- Seen from the values of `G`, the homomorphism `F` is bijective on 2-cells. -/
  bijective {a b : C} (p q : obj a ⟶ obj b) : Function.Bijective fun s : p ⟶ q => app a ◁ F.map₂ s

namespace LiftCells

variable {F : A ⥤ᵖ D} {G : C ⥤ᵖ D} (E : LiftCells F G)

section Reflect

variable {a b : C} {u u' : G.obj a ⟶ G.obj b} {p p' : E.obj a ⟶ E.obj b}
  (n : u ≫ E.app b ≅ E.app a ≫ F.map p) (n' : u' ≫ E.app b ≅ E.app a ≫ F.map p')

/-- Exactly one 2-cell lies over a given one. -/
theorem existsUnique_overCell (t : u ⟶ u') : ∃! s : p ⟶ p', F.OverCell n n' t s := by
  have key : ∀ s : p ⟶ p', F.OverCell n n' t s ↔
      E.app a ◁ F.map₂ s = n.inv ≫ t ▷ E.app b ≫ n'.hom := fun s =>
    ⟨fun h => (Iso.eq_inv_comp n).2 h.symm, fun h => ((Iso.eq_inv_comp n).1 h).symm⟩
  simpa only [key] using (E.bijective p p').existsUnique (n.inv ≫ t ▷ E.app b ≫ n'.hom)

/-- The 2-cell over a given one. -/
def over (t : u ⟶ u') : p ⟶ p' :=
  (E.existsUnique_overCell n n' t).choose

/-- The chosen 2-cell lies over the given one. -/
theorem overCell_over (t : u ⟶ u') : F.OverCell n n' t (E.over n n' t) :=
  (E.existsUnique_overCell n n' t).choose_spec.1

variable {n n'} in
/-- Two 2-cells over the same one are equal. -/
theorem unique {t t' : u ⟶ u'} {s s' : p ⟶ p'} (h : F.OverCell n n' t s)
    (h' : F.OverCell n n' t' s') (ht : t = t') : s = s' := by
  subst ht
  exact (E.existsUnique_overCell n n' t).unique h h'

/-- The invertible 2-cell over a given one. -/
@[simps]
def overIso (t : u ≅ u') : p ≅ p' where
  hom := E.over n n' t.hom
  inv := E.over n' n t.inv
  hom_inv_id := E.unique ((E.overCell_over n n' t.hom).comp (E.overCell_over n' n t.inv))
    (.refl n) t.hom_inv_id
  inv_hom_id := E.unique ((E.overCell_over n' n t.inv).comp (E.overCell_over n n' t.hom))
    (.refl n') t.inv_hom_id

end Reflect

/-- The homomorphism with the given cells. -/
def lift : C ⥤ᵖ A where
  obj := E.obj
  map := E.map
  map₂ := E.map₂
  map₂_id _ := E.unique (E.overCell _) (.refl _) (G.map₂_id _)
  map₂_comp η θ := E.unique (E.overCell _) ((E.overCell η).comp (E.overCell θ)) (G.map₂_comp η θ)
  mapId a := E.overIso (E.square (𝟙 a)) (F.idOver (E.app a)) (G.mapId a)
  mapComp f g := E.overIso (E.square (f ≫ g)) (F.compOver (E.square f) (E.square g))
    (G.mapComp f g)
  map₂_whisker_left f _ _ η := E.unique (E.overCell _)
    ((E.overCell_over _ _ _).comp (((E.overCell η).whiskerLeft (E.square f)).comp
      (E.overCell_over _ _ _))) (G.map₂_whisker_left f η)
  map₂_whisker_right η h := E.unique (E.overCell _)
    ((E.overCell_over _ _ _).comp (((E.overCell η).whiskerRight (E.square h)).comp
      (E.overCell_over _ _ _))) (G.map₂_whisker_right η h)
  map₂_associator f g h := E.unique (E.overCell _)
    ((E.overCell_over _ _ _).comp <| ((E.overCell_over _ _ _).whiskerRight _).comp <|
      (Pseudofunctor.OverCell.associator_hom (E.square f) (E.square g) (E.square h)).comp <|
      ((E.overCell_over _ _ _).whiskerLeft _).comp (E.overCell_over _ _ _))
    (G.map₂_associator f g h)
  map₂_left_unitor f := E.unique (E.overCell _)
    ((E.overCell_over _ _ _).comp <| ((E.overCell_over _ _ _).whiskerRight _).comp
      (Pseudofunctor.OverCell.leftUnitor_hom (E.square f))) (G.map₂_left_unitor f)
  map₂_right_unitor f := E.unique (E.overCell _)
    ((E.overCell_over _ _ _).comp <| ((E.overCell_over _ _ _).whiskerLeft _).comp
      (Pseudofunctor.OverCell.rightUnitor_hom (E.square f))) (G.map₂_right_unitor f)

end LiftCells

end Supplements

end
