import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismFamilies

/-!
# Strict fibres over constant cells

Let `q : E ⟶ D` be a map of 3-uple simplicial spaces.  A simplex of objects of `E` is a family of
objects, and `D` has a constant family of cells at their images for every multi-index.  The families
of cells of `E` that lie over these form a 3-uple simplicial space, which is functorial in the
simplex.

## Main definition

* `Supplements.strictFibres q`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open InfinityCat (mapOver)

noncomputable section

namespace Supplements

variable {E D : NUpleSimplicialSpace.{u} 3} (q : E ⟶ D)

/-- The constant family of cells of `D` at the images of a simplex of objects of `E`. -/
abbrev constantCells (a : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.stdSimplex.obj a.1.1.unop ⟶ D.obj a.2 :=
  SSet.yonedaEquiv.symm a.1.2 ≫ (degenerateCells E ≫ q).app a.2

/-- Constant families restrict to constant families. -/
theorem map_comp_constantCells {a b : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ} (f : a ⟶ b) :
    SSet.stdSimplex.map f.1.1.unop ≫ constantCells q a ≫ D.map f.2 = constantCells q b := by
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (((degenerateCells E ≫ q).naturality f.2).symm.trans (Category.id_comp _))))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
  exact (SSet.yonedaEquiv_symm_naturality_left (X := E.core) f.1.1.unop a.1.2).trans
    (congrArg SSet.yonedaEquiv.symm f.1.2)

/-- Restricted families of cells lie over constant families. -/
theorem map_ev_comp {a b : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ} (f : a ⟶ b) :
    (SSet.stdSimplex.map f.1.1.unop ▷ _ ≫ mapOver.ev (constantCells q a) (q.app a.2) ≫
      E.map f.2) ≫ q.app b.2 = fst _ _ ≫ constantCells q b := by
  rw [Category.assoc, Category.assoc, q.naturality, ← Category.assoc (mapOver.ev _ _),
    mapOver.ev_comp, Category.assoc, whiskerRight_fst_assoc, map_comp_constantCells]

/-- The families of cells of `E` over the constant families of cells of `D`, for the simplices of
objects of `E` and the multi-indices. -/
def strictFibres : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj a := mapOver (constantCells q a) (q.app a.2)
  map f := mapOver.curry _ _ _ (map_ev_comp q f)
  map_id a := mapOver.hom_ext _ _ (by
    rw [mapOver.whiskerLeft_curry_ev]
    have h : SSet.stdSimplex.{u}.map (𝟙 a.1.1.unop) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    refine (congrArg (· ▷ _ ≫ mapOver.ev _ _ ≫ E.map (𝟙 a.2)) h).trans ?_
    simp)
  map_comp {a b c} f g := mapOver.hom_ext _ _ (by
    have h : SSet.stdSimplex.{u}.map (g.1.1.unop ≫ f.1.1.unop) =
        SSet.stdSimplex.map g.1.1.unop ≫ SSet.stdSimplex.map f.1.1.unop :=
      CategoryTheory.Functor.map_comp _ _ _
    rw [mapOver.whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_curry_ev, whisker_exchange_assoc,
      ← Category.assoc (SSet.stdSimplex.obj _ ◁ _), mapOver.whiskerLeft_curry_ev]
    refine (congrArg (· ▷ _ ≫ mapOver.ev _ _ ≫ E.map (f.2 ≫ g.2)) h).trans ?_
    simp)

end Supplements

end
