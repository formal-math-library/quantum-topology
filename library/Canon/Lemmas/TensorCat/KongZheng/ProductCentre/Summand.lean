/-
Components of the unit object under a monoidal functor, and the restriction of a monoidal functor
out of a product category to a pair of diagonal components.
-/
import Canon.Lemmas.TensorCat.Component
import Canon.TensorCat.ComponentCategory
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Summands of the unit object under a monoidal functor out of a product

A monoidal functor `F` carries an endomorphism `p` of the unit object to `ε ≫ F p ≫ η`, and the
component cut out by `p` and `q` to the component cut out by their images. For a monoidal functor
`T : C × D ⥤ E` and summands `U`, `V` of the two unit objects, `T (U, V)` is therefore a summand
of the unit object of `E`, and `T` restricts to a monoidal functor between the diagonal
components.

* `TensorCat.componentSubcategory_map`: the components under a monoidal functor.
* `TensorCat.prodRetract`: `T (U, V)` as a summand of the unit object.
* `TensorCat.diagProd`: the restriction of `T` to the diagonal components.
-/

universe v u₁ u₂ u₃

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace TensorCat

section Map

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] {E : Type u₃} [Category.{v} E]
  [MonoidalCategory E] (F : C ⥤ E) [F.Monoidal]

/-- The endomorphism of the unit object that a monoidal functor makes of an endomorphism of the
unit object. -/
abbrev mapUnitEnd (p : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ E ⟶ 𝟙_ E := ε F ≫ F.map p ≫ η F

/-- The action of the image from the left is the image of the action from the left. -/
theorem leftUnitor_conj_map (p : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    (λ_ (F.obj X)).inv ≫ mapUnitEnd F p ▷ F.obj X ≫ (λ_ (F.obj X)).hom =
      F.map ((λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom) := by
  rw [F.map_comp, F.map_comp, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_whiskerRight]
  simp only [mapUnitEnd, comp_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc]

/-- The action of the image from the right is the image of the action from the right. -/
theorem rightUnitor_conj_map (q : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    (ρ_ (F.obj X)).inv ≫ F.obj X ◁ mapUnitEnd F q ≫ (ρ_ (F.obj X)).hom =
      F.map ((ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom) := by
  rw [F.map_comp, F.map_comp, Functor.Monoidal.map_rightUnitor,
    Functor.Monoidal.map_rightUnitor_inv, Functor.Monoidal.map_whiskerLeft]
  simp only [mapUnitEnd, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]

/-- A monoidal functor carries a component to the component cut out by the images of the two
endomorphisms. -/
theorem componentSubcategory_map {p q : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (h : componentSubcategory p q X) :
    componentSubcategory (mapUnitEnd F p) (mapUnitEnd F q) (F.obj X) := by
  rw [componentSubcategory_iff_unitor] at h ⊢
  rw [leftUnitor_conj_map, rightUnitor_conj_map, h.1, h.2, F.map_id]
  exact ⟨rfl, rfl⟩

end Map

section Prod

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v} D]
  [MonoidalCategory D]

/-- A component of a product category is the product of the components. -/
theorem componentSubcategory_prodMk {p q : 𝟙_ C ⟶ 𝟙_ C} {p' q' : 𝟙_ D ⟶ 𝟙_ D} {X : C} {Y : D}
    (hX : componentSubcategory p q X) (hY : componentSubcategory p' q' Y) :
    componentSubcategory (C := C × D) (Prod.mkHom p p') (Prod.mkHom q q') (X, Y) :=
  ⟨Prod.hom_ext hX.1 hY.1, Prod.hom_ext hX.2 hY.2⟩

variable {E : Type u₃} [Category.{v} E] [MonoidalCategory E] (T : C × D ⥤ E) [T.Monoidal]
  {U : C} (R : Retract U (𝟙_ C)) {V : D} (S : Retract V (𝟙_ D))

/-- The image of a pair of summands of the unit objects, as a summand of the unit object. -/
@[simps]
def prodRetract : Retract (T.obj (U, V)) (𝟙_ E) where
  i := T.map (Prod.mkHom R.i S.i) ≫ η T
  r := ε T ≫ T.map (Prod.mkHom R.r S.r)
  retract := by
    rw [Category.assoc, Functor.Monoidal.η_ε_assoc, ← T.map_comp]
    have h : Prod.mkHom R.i S.i ≫ Prod.mkHom R.r S.r = 𝟙 ((U, V) : C × D) :=
      Prod.hom_ext R.retract S.retract
    rw [h, T.map_id]

/-- The idempotent of the image summand is the image of the pair of idempotents. -/
theorem prodRetract_idem :
    (prodRetract T R S).r ≫ (prodRetract T R S).i =
      mapUnitEnd T (Prod.mkHom (R.r ≫ R.i) (S.r ≫ S.i)) := by
  simp only [prodRetract_r, prodRetract_i, mapUnitEnd, Category.assoc]
  rw [← T.map_comp_assoc]
  rfl

/-- The image of a pair of objects of the diagonal components lies in the diagonal component of
the image summand. -/
theorem componentSubcategory_prodRetract {X : C} {Y : D}
    (hX : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) X)
    (hY : componentSubcategory (S.r ≫ S.i) (S.r ≫ S.i) Y) :
    componentSubcategory ((prodRetract T R S).r ≫ (prodRetract T R S).i)
      ((prodRetract T R S).r ≫ (prodRetract T R S).i) (T.obj (X, Y)) := by
  rw [prodRetract_idem]
  exact componentSubcategory_map T (componentSubcategory_prodMk hX hY)

/-- The restriction of a functor out of a product to a pair of diagonal components. -/
@[simps]
def diagProd :
    (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ×
        (componentSubcategory (S.r ≫ S.i) (S.r ≫ S.i)).FullSubcategory ⥤
      (componentSubcategory ((prodRetract T R S).r ≫ (prodRetract T R S).i)
        ((prodRetract T R S).r ≫ (prodRetract T R S).i)).FullSubcategory where
  obj p := ⟨T.obj (p.1.obj, p.2.obj),
    componentSubcategory_prodRetract T R S p.1.property p.2.property⟩
  map f := ObjectProperty.homMk (T.map (Prod.mkHom f.1.hom f.2.hom))
  map_id p := ObjectProperty.hom_ext _ (T.map_id (p.1.obj, p.2.obj))
  map_comp f g := ObjectProperty.hom_ext _
    (T.map_comp (Prod.mkHom f.1.hom f.2.hom) (Prod.mkHom g.1.hom g.2.hom))

/-- The restriction to the diagonal components is monoidal. -/
instance diagProdMonoidal : (diagProd T R S).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ (Iso.refl _)
      μIso := fun p q => ObjectProperty.isoMk _
        (Functor.Monoidal.μIso T (p.1.obj, p.2.obj) (q.1.obj, q.2.obj))
      μIso_hom_natural_left := fun {p p'} f q => ObjectProperty.hom_ext _
        (μ_natural_left (F := T) (Prod.mkHom f.1.hom f.2.hom) (q.1.obj, q.2.obj))
      μIso_hom_natural_right := fun {p p'} q f => ObjectProperty.hom_ext _
        (μ_natural_right (F := T) (q.1.obj, q.2.obj) (Prod.mkHom f.1.hom f.2.hom))
      associativity := fun p q r => ObjectProperty.hom_ext _
        (associativity (F := T) (p.1.obj, p.2.obj) (q.1.obj, q.2.obj) (r.1.obj, r.2.obj))
      left_unitality := fun p => ObjectProperty.hom_ext _ (by
        change (T.map (Prod.mkHom R.i S.i) ≫ η T) ▷ T.obj (p.1.obj, p.2.obj) ≫
            (λ_ (T.obj (p.1.obj, p.2.obj))).hom =
          𝟙 (T.obj (U, V)) ▷ T.obj (p.1.obj, p.2.obj) ≫ μ T (U, V) (p.1.obj, p.2.obj) ≫
            T.map (Prod.mkHom R.i S.i ▷ (p.1.obj, p.2.obj) ≫
              (λ_ ((p.1.obj, p.2.obj) : C × D)).hom)
        rw [id_whiskerRight, Category.id_comp, T.map_comp, ← μ_natural_left_assoc,
          Functor.Monoidal.map_leftUnitor, comp_whiskerRight, Category.assoc]
        exact congrArg (T.map (Prod.mkHom R.i S.i) ▷ _ ≫ ·)
          (Functor.Monoidal.μ_δ_assoc T (𝟙_ (C × D)) _ _).symm)
      right_unitality := fun p => ObjectProperty.hom_ext _ (by
        change T.obj (p.1.obj, p.2.obj) ◁ (T.map (Prod.mkHom R.i S.i) ≫ η T) ≫
            (ρ_ (T.obj (p.1.obj, p.2.obj))).hom =
          T.obj (p.1.obj, p.2.obj) ◁ 𝟙 (T.obj (U, V)) ≫ μ T (p.1.obj, p.2.obj) (U, V) ≫
            T.map ((p.1.obj, p.2.obj) ◁ Prod.mkHom R.i S.i ≫
              (ρ_ ((p.1.obj, p.2.obj) : C × D)).hom)
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, T.map_comp,
          ← μ_natural_right_assoc, Functor.Monoidal.map_rightUnitor,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
        exact congrArg (_ ◁ T.map (Prod.mkHom R.i S.i) ≫ ·)
          (Functor.Monoidal.μ_δ_assoc T _ (𝟙_ (C × D)) _).symm) }

end Prod

end TensorCat
