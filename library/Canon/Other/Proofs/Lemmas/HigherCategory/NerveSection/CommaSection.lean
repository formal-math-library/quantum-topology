import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CommaSpace

/-!
# Sections of diagrams of comma spaces

The paths of a section of a diagram of comma spaces are a family over the interval: a section over
the products of the simplices with simplices of the interval. Over the nerve of a category it is a
section over the product of that category with an arrow.

## Main definitions

* `Canon.NerveSection.pathValue`
* `Canon.NerveSection.pathFamily`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F G : I ⥤ SSet.{u}}
  {φ : F ⟶ G} (c : NerveSection p (SSet.commaDiagram φ))

/-- The value of the paths of a section at a simplex and a simplex of the interval. -/
noncomputable def pathValue {m : SimplexCategoryᵒᵖ} (x : X.obj m) (e : (Δ[1] : SSet.{u}).obj m) :
    (G.obj (chain p x).right).obj m :=
  (SSet.commaSpace.cylinder
    (SSet.yonedaEquiv.symm (c.app x : (SSet.commaSpace (φ.app (chain p x).right) :
      SSet.{u}).obj m))).app m (e, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))

omit [SmallCategory I] in
/-- Maps of prisms on simplices compatible with restriction agree at the top of the smaller one. -/
theorem app_id_whisker {T Y Y' : SSet.{u}} {m m' : SimplexCategoryᵒᵖ}
    (k : T ⊗ SSet.stdSimplex.obj m'.unop ⟶ Y) (h : T ⊗ SSet.stdSimplex.obj m.unop ⟶ Y')
    (a : Y ⟶ Y') (g : m ⟶ m') (key : k ≫ a = T ◁ SSet.stdSimplex.map g.unop ≫ h) (e : T.obj m') :
    a.app m' (k.app m' (e, SSet.stdSimplex.objEquiv.symm (𝟙 m'.unop))) =
      h.app m' (e, SSet.stdSimplex.objEquiv.symm g.unop) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app key m') _).trans (congrArg (h.app m')
    (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (Category.id_comp g.unop))))

omit [SmallCategory I] in
/-- Maps of prisms on simplices compatible with restriction have compatible values at the top. -/
theorem app_id_naturality {T Y Y' : SSet.{u}} {m m' : SimplexCategoryᵒᵖ}
    (k : T ⊗ SSet.stdSimplex.obj m'.unop ⟶ Y) (h : T ⊗ SSet.stdSimplex.obj m.unop ⟶ Y')
    (a : Y ⟶ Y') (g : m ⟶ m') (key : k ≫ a = T ◁ SSet.stdSimplex.map g.unop ≫ h) (e : T.obj m) :
    a.app m' (k.app m' (T.map g e, SSet.stdSimplex.objEquiv.symm (𝟙 m'.unop))) =
      Y'.map g (h.app m (e, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))) := by
  refine (app_id_whisker k h a g key (T.map g e)).trans (Eq.trans ?_
    (NatTrans.naturality_apply h g
      ((e, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)) : (T ⊗ SSet.stdSimplex.obj m.unop).obj m)))
  exact congrArg (h.app m') (Prod.ext rfl
    (SSet.stdSimplex.objEquiv.injective (Category.comp_id g.unop).symm))

/-- The prisms of the paths are natural. -/
theorem cylinder_compat {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : X.obj m) :
    SSet.commaSpace.cylinder (SSet.yonedaEquiv.symm (c.app (X.map g x) :
        (SSet.commaSpace (φ.app (chain p (X.map g x)).right) : SSet.{u}).obj m')) ≫
          G.map (lastHom p g x) =
      (Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map g.unop ≫ SSet.commaSpace.cylinder
        (SSet.yonedaEquiv.symm (c.app x :
          (SSet.commaSpace (φ.app (chain p x).right) : SSet.{u}).obj m)) := by
  let f := φ.app (chain p x).right
  let y : (SSet.commaSpace (φ.app (chain p (X.map g x)).right) : SSet.{u}).obj m' :=
    c.app (X.map g x)
  let z : (SSet.commaSpace f : SSet.{u}).obj m := c.app x
  let W : SSet.stdSimplex.obj m'.unop ⟶
      (SSet.commaSpace (φ.app (chain p (X.map g x)).right) : SSet.{u}) := SSet.yonedaEquiv.symm y
  let V : SSet.stdSimplex.obj m.unop ⟶ (SSet.commaSpace f : SSet.{u}) := SSet.yonedaEquiv.symm z
  have hz : W ≫ (SSet.commaDiagram φ).map (lastHom p g x) = SSet.stdSimplex.map g.unop ≫ V :=
    (SSet.yonedaEquiv_symm_comp y _).trans ((congrArg SSet.yonedaEquiv.symm (c.compat g x)).trans
      (SSet.yonedaEquiv_symm_naturality_left g.unop z).symm)
  have hp : SSet.commaSpace.path _ ≫ (ihom (Δ[1] : SSet.{u})).map (G.map (lastHom p g x)) =
      (SSet.commaDiagram φ).map (lastHom p g x) ≫ SSet.commaSpace.path f := rfl
  exact (uncurry_natural_right _ _).symm.trans ((congrArg uncurry ((Category.assoc _ _ _).trans
      ((congrArg (W ≫ ·) hp).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ SSet.commaSpace.path f) hz).trans (Category.assoc _ _ _)))))).trans
      (uncurry_natural_left _ _))

/-- The values of the paths are natural. -/
theorem pathValue_compat {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : X.obj m)
    (e : (Δ[1] : SSet.{u}).obj m) :
    (G.map (lastHom p g x)).app m' (c.pathValue (X.map g x) ((Δ[1] : SSet.{u}).map g e)) =
      (G.obj (chain p x).right).map g (c.pathValue x e) :=
  app_id_naturality _ _ _ g (c.cylinder_compat g x) e

/-- The paths at a simplex equal to a restriction are those of the restricted one. -/
theorem map_pathValue_of_eq {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : X.obj m) {y : X.obj m'}
    (h : y = X.map g x) {a : (chain p y).right ⟶ (chain p x).right}
    (ha : a = eqToHom (congrArg (fun z ↦ (chain p z).right) h) ≫ lastHom p g x)
    (τ : (Δ[1] : SSet.{u}).obj m') :
    (G.map a).app m' (c.pathValue y τ) = (SSet.commaSpace.cylinder (SSet.yonedaEquiv.symm
      (c.app x : (SSet.commaSpace (φ.app (chain p x).right) : SSet.{u}).obj m))).app m'
        (τ, SSet.stdSimplex.objEquiv.symm g.unop) := by
  subst h
  rw [ha, eqToHom_refl, Category.id_comp]
  exact app_id_whisker _ _ _ g (c.cylinder_compat g x) τ

/-- At the start the paths are the images of the starts. -/
theorem pathValue_zero {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    c.pathValue x (SSet.stdSimplex.const 1 0 m) =
      (φ.app _).app m ((c.push (SSet.commaDiagramStart φ)).app x) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.commaSpace.atTime_zero_cylinder
    (SSet.yonedaEquiv.symm (c.app x : (SSet.commaSpace (φ.app (chain p x).right) :
      SSet.{u}).obj m))) m) _).trans ?_
  refine congrArg (fun z ↦ (φ.app (chain p x).right).app m
    ((SSet.commaSpace.start _).app m z)) ?_
  exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ (𝟙 m.unop)).trans
    ((((SSet.commaDiagram φ).obj _).map_id_apply _ _))

/-- At the end the paths are the ends. -/
theorem pathValue_one {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    c.pathValue x (SSet.stdSimplex.const 1 1 m) =
      (c.push (SSet.commaDiagramEnd φ)).app x := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.commaSpace.atTime_one_cylinder
    (SSet.yonedaEquiv.symm (c.app x : (SSet.commaSpace (φ.app (chain p x).right) :
      SSet.{u}).obj m))) m) _).trans ?_
  refine congrArg ((SSet.commaSpace.finish (φ.app (chain p x).right)).app m) ?_
  exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ (𝟙 m.unop)).trans
    ((((SSet.commaDiagram φ).obj _).map_id_apply _ _))

section Category

variable {D : Type} [SmallCategory D]

/-- The times of a chain in the product with an arrow. -/
def timeSimplex {m : SimplexCategoryᵒᵖ} (σ : ComposableArrows (D × Fin 2) m.unop.len) :
    (Δ[1] : SSet.{u}).obj m :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ⟨fun i ↦ (σ.obj i).2, fun _ _ h ↦ leOfHom (σ.map (homOfLE h)).2⟩)

/-- The paths of a section over the nerve of a category, as a section over the product of the
category with an arrow. -/
noncomputable def pathFamily {G₀ : D ⥤ I}
    (c : NerveSection (nerveMap G₀) (SSet.commaDiagram φ)) :
    NerveSection (nerveMap (CategoryTheory.Prod.fst D (Fin 2) ⋙ G₀)) G where
  app {m} σ := c.pathValue (m := m) (σ ⋙ CategoryTheory.Prod.fst D (Fin 2)) (timeSimplex σ)
  compat {m _} g σ :=
    c.pathValue_compat g (σ ⋙ CategoryTheory.Prod.fst D (Fin 2) : (nerve D).obj m) (timeSimplex σ)

end Category

end Canon.NerveSection
