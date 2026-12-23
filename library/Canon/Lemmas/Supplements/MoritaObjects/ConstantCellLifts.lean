/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.CobordismAction.StrictFibres
import Canon.Lemmas.Supplements.MoritaObjects.ChainStart
import Canon.Lemmas.Supplements.MoritaObjects.FamilyLifts

/-!
# Cells over constant cells as lifts of diagrams

Let a map `q` of 3-uple simplicial spaces lie over composition with `π` on the diagrams of all
shapes.  The diagram of a constant cell is the restriction of the diagram of its object.  So a cell
over a constant cell gives a lift of this diagram along `π`.  If lifts along `q` are lifts along
`π`, the cells over constant cells are all lifts.

## Main definition and result

* `Supplements.fibreLifts`
* `Supplements.isWeakEquivalence_fibreLifts`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open InfinityCat
open MonoidalClosed (uncurry pre)

noncomputable section

namespace Supplements

variable {X B : SSet.{u}} {n : ℕ}

/-- Two functors to the category over an object with at most one map from every object agree if
they agree after forgetting the maps. -/
theorem functor_ext_over {C D : Type*} [Category* C] [Category* D] {Z : D}
    (hZ : ∀ Y : D, Subsingleton (Y ⟶ Z)) {F G : C ⥤ Over Z}
    (h : F ⋙ Over.forget Z = G ⋙ Over.forget Z) : F = G := by
  have h₁ (c : C) : F.obj c = G.obj c := by
    have e : (F.obj c).left = (G.obj c).left := Functor.congr_obj h c
    revert e
    generalize F.obj c = x
    generalize G.obj c = y
    intro e
    obtain ⟨x, ⟨⟨⟩⟩, p⟩ := x
    obtain ⟨y, ⟨⟨⟩⟩, q⟩ := y
    obtain rfl : x = y := e
    exact congrArg Over.mk ((hZ x).elim p q)
  refine CategoryTheory.Functor.ext h₁ fun c c' f => Over.OverMorphism.ext ?_
  rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
  exact Functor.congr_hom h f

/-- The zero multi-index is terminal, so an object over it is an object of `Δⁿ`. -/
instance mono_overProj_zeroIndex : Mono (NDelta.overProj.{u} (zeroIndex n)) := by
  have h (Y : DeltaN.{u} n) : Subsingleton (Y ⟶ DeltaN.of.{u} (zeroIndex n)) :=
    ⟨fun a b => funext fun i => Subsingleton.elim (α := Y.shape i ⟶ ⦋0⦌) (a i) (b i)⟩
  have (k : SimplexCategoryᵒᵖ) : Mono ((NDelta.overProj.{u} (zeroIndex n)).app k) :=
    (mono_iff_injective _).2 fun x y e => congrArg Functor.rightOp
      (functor_ext_over h (F := x.leftOp) (G := y.leftOp) (congrArg Functor.leftOp e))
  exact NatTrans.mono_of_mono_app _

/-- Every object has one map to the zero multi-index. -/
theorem overProj_comp_toOver (I : Fin n → SimplexCategory) :
    NDelta.overProj.{u} I ≫ NDelta.toOver (zeroIndex n) = NDelta.overMap (toZero I) :=
  (cancel_mono (NDelta.overProj (zeroIndex n))).1 rfl

/-- The family of diagrams of a map to the diagrams of shape zero. -/
def familyOfMaps {C : SSet.{u}} (v : C ⟶ (ihom (NDelta.over.{u} (zeroIndex n))).obj B) :
    C ⊗ NDelta.{u} n ⟶ B :=
  (β_ _ _).hom ≫ uncurry (v ≫ (pre (NDelta.toOver (zeroIndex n))).app B)

/-- The members of the family, over the objects of `Δⁿ_{/I}`. -/
theorem tensorHom_comp_familyOfMaps {A C : SSet.{u}}
    (v : C ⟶ (ihom (NDelta.over.{u} (zeroIndex n))).obj B) (a : A ⟶ C)
    (I : Fin n → SimplexCategory) :
    (a ⊗ₘ NDelta.overProj I) ≫ familyOfMaps v =
      (β_ _ _).hom ≫ uncurry (a ≫ v ≫ (pre (NDelta.overMap (toZero I))).app B) := by
  rw [familyOfMaps, BraidedCategory.braiding_naturality_assoc, MonoidalCategory.tensorHom_def,
    Category.assoc, ← MonoidalClosed.uncurry_natural_left, ← Category.assoc a,
    MonoidalClosed.uncurry_pre_app, ← Category.assoc a, MonoidalClosed.uncurry_pre_app,
    ← overProj_comp_toOver, comp_whiskerRight, Category.assoc]

/-- Restriction of the lifts of a family of diagrams. -/
theorem map_liftFamilies (π : X ⟶ B) {C : SSet.{u}} (F : C ⊗ NDelta.{u} n ⟶ B)
    {a b : C.Elements × (Fin n → SimplexCategory)ᵒᵖ} (f : a ⟶ b)
    (h : (SSet.stdSimplex.map f.1.1.unop ⊗ₘ NDelta.overMap f.2.unop) ≫
      (SSet.yonedaEquiv.symm a.1.2 ⊗ₘ NDelta.overProj a.2.unop) ≫ F =
        (SSet.yonedaEquiv.symm b.1.2 ⊗ₘ NDelta.overProj b.2.unop) ≫ F) :
    (Functor.uncurry.obj (liftFamilies F π)).map f =
      mapOver.precomp (SSet.stdSimplex.map f.1.1.unop ⊗ₘ NDelta.overMap f.2.unop) h π := by
  have key (G : C.Elements × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
      (Functor.uncurry.obj (Functor.curry.obj G)).map f = G.map f :=
    (G.map_comp (X := a) (Y := (b.1, a.2)) (Z := b) (f.1, 𝟙 _) (𝟙 _, f.2)).symm.trans
      (congrArg G.map (Prod.ext (Category.comp_id _) (Category.id_comp _)))
  exact key _

variable {E D : NUpleSimplicialSpace.{u} 3} (q : E ⟶ D) (π : X ⟶ B) (e : E ⟶ (shapeMaps 3).obj X)
  (d : D ⟶ (shapeMaps 3).obj B) (w : e ≫ (shapeMaps 3).map π = q ≫ d)

/-- Restriction of cells over constant cells, evaluated. -/
theorem whiskerLeft_strictFibres_map_ev {a b : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ}
    (f : a ⟶ b) : _ ◁ (strictFibres q).map f ≫ mapOver.ev (constantCells q b) (q.app b.2) =
      SSet.stdSimplex.map f.1.1.unop ▷ _ ≫
        mapOver.ev (constantCells q a) (q.app a.2) ≫ E.map f.2 := by
  dsimp only [strictFibres]
  exact mapOver.whiskerLeft_curry_ev _ _ _ _

/-- The diagrams of constant cells are those of their objects. -/
theorem constantCells_comp (a : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ) :
    constantCells q a ≫ d.app a.2 = SSet.yonedaEquiv.symm a.1.2 ≫
      (q ≫ d).app (op (zeroIndex 3)) ≫ (pre (NDelta.overMap (toZero a.2.unop))).app B :=
  (Category.assoc _ _ _).trans (congrArg (SSet.yonedaEquiv.symm a.1.2 ≫ ·)
    ((Category.assoc _ _ _).trans ((q ≫ d).naturality (toZero a.2.unop).op)))

variable {F : E.core ⊗ NDelta.{u} 3 ⟶ B} (hF : familyOfMaps ((q ≫ d).app (op (zeroIndex 3))) = F)

/-- Cells over constant cells, as lifts of the diagrams given by the objects. -/
def fibreLifts : strictFibres q ⟶ Functor.uncurry.obj (liftFamilies F π) where
  app a := mapOver.toLifts (T := NDelta.over a.2.unop) (NatTrans.congr_app w a.2)
    ((congrArg (fun c => (β_ _ _).hom ≫ uncurry c) (constantCells_comp q d a)).trans
      ((tensorHom_comp_familyOfMaps _ _ _).symm.trans (congrArg (_ ≫ ·) hF)))
  naturality a b f := by
    have h : (SSet.stdSimplex.map f.1.1.unop ⊗ₘ NDelta.overMap f.2.unop) ≫
        (SSet.yonedaEquiv.symm a.1.2 ⊗ₘ NDelta.overProj a.2.unop) ≫ F =
          (SSet.yonedaEquiv.symm b.1.2 ⊗ₘ NDelta.overProj b.2.unop) ≫ F :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ F) (Over.w ((familyShapes E.core 3).map f).unop))
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (map_liftFamilies π F f h)).symm
    exact mapOver.toLifts_naturality _ _ _ _ _ _ (E.map f.2) (e.naturality f.2)
      ((strictFibres q).map f) (whiskerLeft_strictFibres_map_ev q f) h

/-- Cells over constant cells are all lifts when lifts along `q` are lifts of diagrams. -/
theorem isWeakEquivalence_fibreLifts (a : E.core.Elements × (Fin 3 → SimplexCategory)ᵒᵖ)
    (h : KeepsLifts (e.app a.2) (q.app a.2) ((ihom (NDelta.over a.2.unop)).map π) (d.app a.2)) :
    IsWeakEquivalence ((fibreLifts q π e d w hF).app a) :=
  mapOver.isWeakEquivalence_toLifts _ h

end Supplements

end
