/-
The invertible 2-morphisms of a bicategory.
-/
import Canon.Lemmas.StatementNotions.HomotopyBicategory.MapComposition
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid

/-!
# The pith of a bicategory as a functor

* `StatementNotions.pith`: the functor that keeps only the invertible 2-morphisms of a bicategory.
-/

universe w v u

open CategoryTheory Bicategory

namespace StatementNotions

/-- The functor that keeps only the invertible 2-morphisms of a bicategory. -/
noncomputable def pith : Bicat.{w, v, u} ⥤ Bicat.{w, v, u} where
  obj B := .of (Pith B)
  map {B _} F := Pith.pseudofunctorToPith (B' := Pith B) ((Pith.inclusion B).comp F)
  map_id _ := pseudofunctor_ext_mapFunctor rfl
    (fun _ _ => heq_of_eq (CategoryTheory.Functor.hext (fun _ => rfl)
      fun _ _ _ => heq_of_eq (Pith.hom₂_ext _ rfl)))
    (fun _ => heq_of_eq (Iso.ext (Pith.hom₂_ext _ (Category.comp_id _))))
    fun _ _ => heq_of_eq (Iso.ext (Pith.hom₂_ext _ (Category.comp_id _)))
  map_comp F G := by
    refine pseudofunctor_ext_mapFunctor rfl (fun _ _ => heq_of_eq rfl)
      (fun _ => heq_of_eq (Iso.ext (Pith.hom₂_ext _ ?_)))
      fun _ _ => heq_of_eq (Iso.ext (Pith.hom₂_ext _ ?_))
    · change G.map₂ (F.map₂ (𝟙 _)) ≫ G.map₂ (F.mapId _).hom ≫ (G.mapId _).hom =
        G.map₂ (F.map₂ (𝟙 _) ≫ (F.mapId _).hom) ≫ G.map₂ (𝟙 _) ≫ (G.mapId _).hom
      simp
    · change G.map₂ (F.map₂ (𝟙 _)) ≫ G.map₂ (F.mapComp _ _).hom ≫ (G.mapComp _ _).hom =
        G.map₂ (F.map₂ (𝟙 _) ≫ (F.mapComp _ _).hom) ≫ G.map₂ (𝟙 _) ≫ (G.mapComp _ _).hom
      simp

end StatementNotions
