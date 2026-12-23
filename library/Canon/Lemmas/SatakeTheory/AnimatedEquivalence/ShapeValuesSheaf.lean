import Canon.Lemmas.InfinityCat.CatColimits.CylinderSheaf
import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.CatColimits.LevelwiseSheaf
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.ShapeValues

/-!
# Maps out of the values of a diagram are glued on simplices

The values of a diagram of Kan complexes over a shape are glued from the values over its simplices,
so a compatible family of simplices of maps out of the latter is one simplex of maps out of the
former.

## Main definitions and results

* `SatakeTheory.AnimatedEquivalence.mapsFunctor G T`: the maps to `T`, as a functor of the shapes.
* `SatakeTheory.AnimatedEquivalence.existsUnique_maps`: they are glued on simplices.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {A : Type} [Category.{u} A] (G : A ⥤ Kan.{u}) (T : Kan.{u})

/-- The maps out of the values, as a functor of the shapes. -/
abbrev mapsFunctor : (Over (nerve A))ᵒᵖ ⥤ SSet.{u} :=
  (shapeValuesFunctor G).op ⋙ MonoidalClosed.internalHom.flip.obj T.obj

variable {G} {T} {C : Over (nerve A)} {d : SimplexCategoryᵒᵖ}
  (x : ∀ (n : ℕ) (t : (Δ[n] : SSet.{u}) ⟶ C.left),
    ((mapsFunctor G T).obj (op (Over.mk (t ≫ C.hom)))).obj d)

/-- The element over the simplex of an element. -/
def topValue {e : SimplexCategoryᵒᵖ} (z : (shapeValues G C).obj e) :
    (shapeValues G (Over.mk ((SSet.yonedaEquiv.symm z.1.1 : (Δ[e.unop.len] : SSet.{u}) ⟶ C.left) ≫
      C.hom))).obj e :=
  ⟨(SSet.yonedaEquiv (𝟙 (Δ[e.unop.len] : SSet.{u})), z.1.2),
    z.2.trans (congrArg (C.hom.app e) (SSet.app_top z.1.1).symm)⟩

theorem map_topValue {e : SimplexCategoryᵒᵖ} (z : (shapeValues G C).obj e) :
    ((shapeValuesFunctor G).map (Over.homMk (SSet.yonedaEquiv.symm z.1.1) :
      Over.mk (SSet.yonedaEquiv.symm z.1.1 ≫ C.hom) ⟶ C)).app e (topValue z) = z :=
  shapeValues_ext (SSet.app_top z.1.1) rfl

/-- The value at an element of maps over the simplices of a shape. -/
def glueValue {e : SimplexCategoryᵒᵖ} (φ : d ⟶ e) (z : (shapeValues G C).obj e) : T.obj.obj e :=
  Functor.HomObj.app (x _ (SSet.yonedaEquiv.symm z.1.1)) e φ (topValue z)

variable (hx : ∀ (m n : ℕ) (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (t : Δ[n] ⟶ C.left),
    ((mapsFunctor G T).map (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶
      Over.mk (t ≫ C.hom)).op).app d (x n t) = x m (θ ≫ t))

include hx in
theorem glueValue_map {n : ℕ} (t : (Δ[n] : SSet.{u}) ⟶ C.left) {e : SimplexCategoryᵒᵖ}
    (φ : d ⟶ e) (u : (shapeValues G (Over.mk (t ≫ C.hom))).obj e) :
    glueValue x φ (((shapeValuesFunctor G).map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C)).app e u) =
      Functor.HomObj.app (x n t) e φ u := by
  let θ : (Δ[e.unop.len] : SSet.{u}) ⟶ Δ[n] := SSet.yonedaEquiv.symm u.1.1
  have hθ : SSet.yonedaEquiv.symm (t.app e u.1.1) = θ ≫ t :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      ((SSet.yonedaEquiv_comp θ t).trans
        (congrArg (t.app e) (Equiv.apply_symm_apply _ u.1.1))).symm)
  have key : ∀ (r : (Δ[e.unop.len] : SSet.{u}) ⟶ C.left) (_ : r = θ ≫ t)
      (z : (shapeValues G (Over.mk (r ≫ C.hom))).obj e)
      (_ : z.1 = (SSet.yonedaEquiv (𝟙 (Δ[e.unop.len] : SSet.{u})), u.1.2)),
      Functor.HomObj.app (x _ r) e φ z = Functor.HomObj.app (x n t) e φ u := by
    rintro _ rfl z hz
    rw [← hx _ n θ t]
    refine (pre_app_app _ (x n t) φ z).trans (congrArg _ ?_)
    have hz₂ := congrArg Prod.snd hz
    refine shapeValues_ext ?_ hz₂
    exact (congrArg (θ.app e) (congrArg Prod.fst hz)).trans (SSet.app_top u.1.1)
  exact key _ hθ _ rfl

/-- The maps glued from maps over the simplices of a shape. -/
def glueMaps : ((ihom (shapeValues G C)).obj T.obj).obj d where
  app e φ := ↾glueValue x φ
  naturality {e e'} ψ φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    let t : (Δ[e.unop.len] : SSet.{u}) ⟶ C.left := SSet.yonedaEquiv.symm z.1.1
    have h := map_app_map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C) ψ (topValue z)
    rw [map_topValue] at h
    have h₁ := glueValue_map x hx t (φ ≫ ψ) ((shapeValues G _).map ψ (topValue z))
    rw [h] at h₁
    exact h₁.trans
      (ConcreteCategory.congr_hom (Functor.HomObj.naturality (x _ t) ψ φ) (topValue z))

include hx in
/-- Maps out of the values over the simplices of a shape are glued. -/
theorem existsUnique_maps : ∃! a : ((mapsFunctor G T).obj (op C)).obj d,
    ∀ (n : ℕ) (t : (Δ[n] : SSet.{u}) ⟶ C.left),
      ((mapsFunctor G T).map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C).op).app d a = x n t := by
  refine ⟨glueMaps x hx, fun n t => ?_, fun b hb => ?_⟩
  · refine Functor.functorHom_ext fun e φ => ConcreteCategory.hom_ext _ _ fun u => ?_
    exact (pre_app_app _ (glueMaps x hx) φ u).trans (glueValue_map x hx t φ u)
  · refine Functor.functorHom_ext fun e φ => ConcreteCategory.hom_ext _ _ fun z => ?_
    let t : (Δ[e.unop.len] : SSet.{u}) ⟶ C.left := SSet.yonedaEquiv.symm z.1.1
    have h₁ := (pre_app_app ((shapeValuesFunctor G).map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C))
      b φ (topValue z)).trans (congrArg (Functor.HomObj.app b e φ) (map_topValue z))
    have h₂ := ConcreteCategory.congr_hom (Functor.HomObj.congr_app (hb _ t) e φ) (topValue z)
    exact h₁.symm.trans h₂

end SatakeTheory.AnimatedEquivalence

end
