import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Filtration
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Objects over a point of a product with a chain

In the product of a chain with `D`, the objects over a point `(i, d)` whose second component is in
the image of a full and faithful functor `j : D₀ ⥤ D` are those of the product of the objects of
`D₀` over `d` with `{0, ..., i}`.

## Main definitions

* `Canon.NerveSplit.imageObjects`, `Canon.NerveSplit.prefixOf`, `Canon.NerveSplit.prefixParts`

## Main results

* `Canon.NerveSplit.prefixParts_prefixOf`
-/

open CategoryTheory

namespace Canon.NerveSplit

variable {D D₀ : Type} [SmallCategory D] [SmallCategory D₀] (k : ℕ) (j : D₀ ⥤ D)

/-- The second part of the arrow underlying an equality of objects of a full subcategory. -/
theorem snd_eqToHom {C C' : Type} [SmallCategory C] [SmallCategory C']
    {P : ObjectProperty (C × C')} {x y : P.FullSubcategory} (h : x = y) :
    (eqToHom h).hom.2 = eqToHom (congrArg (fun z : P.FullSubcategory ↦ z.obj.2) h) := by
  subst h
  rfl

/-- The objects of the product with a chain over the image of `j`. -/
def imageObjects : ObjectProperty (Fin (k + 1) × D) := fun e ↦ e.2 ∈ Set.range j.obj

variable {k}

/-- An object of `D₀` over `d` and a place up to `i` give an object over `(i, d)`. -/
def prefixOf (a : Fin (k + 1) × D) :
    CostructuredArrow j a.2 × Fin ((a.1 : ℕ) + 1) ⥤ Prefix (imageObjects k j) a where
  obj w := CostructuredArrow.mk
    (Y := (⟨(⟨w.2, w.2.2.trans_le a.1.2⟩, j.obj w.1.left), ⟨_, rfl⟩⟩ :
      (imageObjects k j).FullSubcategory))
    (CategoryTheory.Prod.mkHom (homOfLE (show (⟨w.2, w.2.2.trans_le a.1.2⟩ : Fin (k + 1)) ≤ a.1
      from Fin.le_def.2 (Nat.le_of_lt_succ w.2.2))) w.1.hom)
  map {w w'} f := CostructuredArrow.homMk
    (ObjectProperty.homMk (CategoryTheory.Prod.mkHom (homOfLE (show (⟨w.2, w.2.2.trans_le a.1.2⟩ :
        Fin (k + 1)) ≤
      ⟨w'.2, w'.2.2.trans_le a.1.2⟩ from Fin.le_def.2 (Fin.le_def.1 f.2.le :))) (j.map f.1.left)))
    (CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) (CostructuredArrow.w f.1))
  map_id w := by
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    refine CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) ?_
    exact j.map_id _
  map_comp f g := by
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    refine CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) ?_
    exact j.map_comp _ _

variable [j.Full] [j.Faithful]

/-- An object over `(i, d)` gives an object of `D₀` over `d` and a place up to `i`. -/
noncomputable def prefixParts (a : Fin (k + 1) × D) :
    Prefix (imageObjects k j) a ⥤ CostructuredArrow j a.2 × Fin ((a.1 : ℕ) + 1) where
  obj c := (CostructuredArrow.mk (Y := c.left.property.choose)
      (eqToHom c.left.property.choose_spec ≫ (c.hom : c.left.obj ⟶ a).2),
    ⟨c.left.obj.1, Nat.lt_succ_of_le (Fin.le_def.1 (c.hom : c.left.obj ⟶ a).1.le)⟩)
  map {c c'} f :=
    (CostructuredArrow.homMk (j.preimage (eqToHom c.left.property.choose_spec ≫ f.left.hom.2 ≫
        eqToHom c'.left.property.choose_spec.symm)) (by
      have h : f.left.hom.2 ≫ (c'.hom : c'.left.obj ⟶ a).2 = (c.hom : c.left.obj ⟶ a).2 :=
        congrArg (fun z : c.left.obj ⟶ a ↦ z.2) (CostructuredArrow.w f)
      simp only [CostructuredArrow.mk_hom_eq_self, Functor.map_preimage, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, h]),
    homOfLE (Fin.le_def.2 (Fin.le_def.1 f.left.hom.1.le)))
  map_id c := by
    refine CategoryTheory.Prod.hom_ext ?_ (Subsingleton.elim _ _)
    ext
    exact j.map_injective (by simp)
  map_comp f g := by
    refine CategoryTheory.Prod.hom_ext ?_ (Subsingleton.elim _ _)
    ext
    exact j.map_injective (by simp)

/-- The parts of an object over `(i, d)` give it back. -/
theorem prefixParts_prefixOf (a : Fin (k + 1) × D) : prefixParts j a ⋙ prefixOf j a = 𝟭 _ := by
  have hobj : ∀ c, (prefixParts j a ⋙ prefixOf j a).obj c = c := fun c ↦ by
    refine CostructuredArrow.obj_ext _ _
      (ObjectProperty.FullSubcategory.ext (Prod.ext (by rfl) (by exact
          c.left.property.choose_spec))) ?_
    refine CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) ?_
    exact congrArg (· ≫ _) (snd_eqToHom _)
  have key : ∀ {x y : Prefix (imageObjects k j) a} (h : x = y), (eqToHom h).left.hom.2 =
      eqToHom (congrArg (fun z : Prefix (imageObjects k j) a ↦ z.left.obj.2) h) := by
    rintro x _ rfl
    rfl
  refine CategoryTheory.Functor.ext hobj fun c c' f ↦ ?_
  apply CostructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  refine CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) ?_
  simp [prefixOf, prefixParts]
  exact (congrArg₂ (fun u v ↦ u ≫ f.left.hom.2 ≫ v) (key (hobj c)) (key (hobj c').symm)).symm

end Canon.NerveSplit
