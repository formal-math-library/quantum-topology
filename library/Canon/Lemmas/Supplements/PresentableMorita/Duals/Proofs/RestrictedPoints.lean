import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ChainRows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.LiftDiagram
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointFibres

/-!
# The points of the restrictions of an algebra

The restrictions of a composite algebra to other shapes have points, and these form a diagram of
infinity-categories.  An algebra is also a diagram in the base, and the lifts of its values form a
diagram.  Both are the same: a point of an algebra is given by its value at the identities.

## Main definitions and results

* `Supplements.IsMonoidalFibration.restrictedPoints`: the points of the restrictions.
* `Supplements.algDiagram`: the diagram in the base.
* `Supplements.IsMonoidalFibration.toLiftDiagram`: points as lifts.
* `Supplements.IsMonoidalFibration.isEquivalence_toLiftDiagram`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat InfinityCat.Rectification

noncomputable section

namespace Supplements

section Fibres

variable {J : Type*} [Category* J] {L C : J ⥤ SSet.{u}} (φ : L ⟶ C) (c : ∀ j, (C.obj j) _⦋0⦌)
  (hc : ∀ {j j' : J} (f : j ⟶ j'), (C.map f).app _ (c j) = c j')

include hc in
/-- The maps of a diagram keep the fibres over compatible vertices. -/
theorem range_vertexFibres_le {j j' : J} (f : j ⟶ j') :
    SSet.Subcomplex.range ((fibre (φ.app j) (c j)).ι ≫ L.map f) ≤ fibre (φ.app j') (c j') := by
  refine range_le_fibre _ _ _ ?_
  rw [Category.assoc, φ.naturality, ← Category.assoc, fibre_ι_comp, SSet.const_comp, hc]

/-- The fibres over compatible vertices, as a diagram. -/
def vertexFibres : J ⥤ SSet.{u} where
  obj j := (fibre (φ.app j) (c j) : SSet.{u})
  map f := SSet.Subcomplex.lift _ (range_vertexFibres_le φ c hc f)
  map_id j := (cancel_mono (fibre (φ.app j) (c j)).ι).1 (by
    rw [SSet.Subcomplex.lift_ι, L.map_id, Category.comp_id, Category.id_comp])
  map_comp {i j k} f g := (cancel_mono (fibre (φ.app k) (c k)).ι).1 (by
    rw [SSet.Subcomplex.lift_ι, L.map_comp, Category.assoc, SSet.Subcomplex.lift_ι,
      SSet.Subcomplex.lift_ι_assoc, Category.assoc])

/-- The fibres lie in the diagram. -/
def vertexFibres.incl : vertexFibres φ c hc ⟶ L where
  app j := (fibre (φ.app j) (c j)).ι
  naturality _ _ f := SSet.Subcomplex.lift_ι _ (range_vertexFibres_le φ c hc f)

end Fibres

/-- Two maps of a diagram after each other. -/
theorem map_app_map_app {D : Type*} [Category* D] (F : D ⥤ SSet.{u}) {a b c : D} (f : a ⟶ b)
    (g : b ⟶ c) {m : SimplexCategoryᵒᵖ} (x : (F.obj a).obj m) :
    (F.map g).app m ((F.map f).app m x) = (F.map (f ≫ g)).app m x :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp f g) m) x).symm

/-- The shapes, without the change of universe. -/
def shapeDown (n : ℕ) : DeltaN.{u} n ⥤ (Fin n → SimplexCategory) where
  obj X := X.shape
  map f := f

variable {n : ℕ} {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {I : Fin n → SimplexCategory}

/-- The shapes over a given one. -/
abbrev shapesOver (I : Fin n → SimplexCategory) :
    (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ (Fin n → SimplexCategory)ᵒᵖ :=
  (Over.forget _ ⋙ shapeDown n).op

/-- The map of a shape over a given one to this. -/
abbrev shapeHom (A : (Over (DeltaN.of.{u} I))ᵒᵖ) : (shapeDown n).obj A.unop.left ⟶ I :=
  (shapeDown n).map A.unop.hom

/-- The identity of `⟨1⟩`. -/
def unitVertex : (gammaUnder.{u}.obj (op (1 : ℕ))) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk (𝟙 _))

/-- The diagram in the base that an algebra is. -/
def algDiagram (s : (composite q (1 : ℕ) I) _⦋0⦌) : NDelta.over.{u} I ⟶ V :=
  lift (lift (SSet.const unitVertex) (𝟙 _)) (SSet.const s) ≫
    algFamily (𝟙 (composite q (1 : ℕ) I))

/-- The arrows out of a shape over `I` are the shapes over it. -/
def underShapes (A : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    Under A ⥤ (Over (DeltaN.of.{u} ((shapeDown n).obj A.unop.left)))ᵒᵖ where
  obj X := op (Over.mk (Y := X.right.unop.left) (X.hom.unop.left : _ ⟶ A.unop.left))
  map {X Y} f := Quiver.Hom.op (Over.homMk
    (U := Over.mk (Y := Y.right.unop.left) (Y.hom.unop.left : _ ⟶ A.unop.left))
    (V := Over.mk (Y := X.right.unop.left) (X.hom.unop.left : _ ⟶ A.unop.left))
    f.right.unop.left (congrArg (fun t => t.unop.left) (Under.w f)))

/-- Maps over equal maps. -/
theorem heq_op_homMk {C : Type*} [Category* C] {T X Y : C} {a a' : X ⟶ T} {b b' : Y ⟶ T}
    (ha : a = a') (hb : b = b') (g : X ⟶ Y) (hg : g ≫ b = a) (hg' : g ≫ b' = a') :
    HEq (Over.homMk g hg : Over.mk a ⟶ Over.mk b).op
      (Over.homMk g hg' : Over.mk a' ⟶ Over.mk b').op := by
  subst ha hb
  rfl

/-- The shapes over a shape over `I` are shapes over `I`. -/
theorem underShapes_comp (A : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    underShapes A ⋙ (Over.map A.unop.hom).op = Under.forget A :=
  CategoryTheory.Functor.hext (fun X => congrArg (fun t => op (Over.mk t)) (Over.w X.hom.unop))
    fun X Y f => heq_op_homMk (Over.w Y.hom.unop) (Over.w X.hom.unop) f.right.unop.left
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun t => t.unop.left ≫ A.unop.hom) (Under.w f))) (Over.w f.right.unop)

/-- The same on nerves. -/
theorem nerveMap_underShapes_comp (A : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    nerveMap (underShapes A) ≫ shapeMap (shapeHom A) = nerveMap (Under.forget A) :=
  congrArg nerveMap (underShapes_comp A)

namespace IsMonoidalFibration

variable (h : IsMonoidalFibration q w) (hn : 1 ≤ n) (s : (composite q (1 : ℕ) I) _⦋0⦌)

/-- The restrictions of an algebra. -/
def restrictions (A : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    ((shapesOver I ⋙ h.compositeFamily hn (1 : ℕ)).obj A) _⦋0⦌ :=
  ((h.compositeFamily hn (1 : ℕ)).map (shapeHom A).op).app _ s

/-- Restrictions are compatible. -/
theorem map_restrictions {A B : (Over (DeltaN.of.{u} I))ᵒᵖ} (f : A ⟶ B) :
    ((shapesOver I ⋙ h.compositeFamily hn (1 : ℕ)).map f).app _ (h.restrictions hn s A) =
      h.restrictions hn s B := by
  have e : (shapeHom A).op ≫ (shapesOver I).map f = (shapeHom B).op :=
    congrArg Quiver.Hom.op (((shapeDown n).map_comp f.unop.left A.unop.hom).symm.trans
      (congrArg (shapeDown n).map (Over.w f.unop)))
  exact (map_app_map_app (h.compositeFamily hn (1 : ℕ)) _ _ s).trans
    (congrArg (fun t => ((h.compositeFamily hn (1 : ℕ)).map t).app (op ⦋0⦌) s) e)

/-- The points of the restrictions of an algebra. -/
def restrictedPoints : (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ SSet.{u} :=
  vertexFibres (Functor.whiskerLeft (shapesOver I) (h.forgetFamily hn (1 : ℕ)))
    (h.restrictions hn s) (h.map_restrictions hn s)

/-- The points of the restrictions are algebras with points. -/
def restrictedPointsIncl : h.restrictedPoints hn s ⟶ shapesOver I ⋙ h.liftedFamily hn (1 : ℕ) :=
  vertexFibres.incl _ _ _

/-- The values of a family of algebras with points along a map of shapes. -/
def valuesAlong {I' : Fin n → SimplexCategory} {L O : SSet.{u}} (i : L ⟶ h.lifted (1 : ℕ) I')
    (κ : O ⟶ NDelta.over.{u} I') : L ⊗ O ⟶ W :=
  lift (lift (SSet.const unitVertex) (snd _ _ ≫ κ)) (fst _ _ ≫ i) ≫
    algFamily (𝟙 (h.lifted (1 : ℕ) I'))

/-- The values lie over those of the algebra without points. -/
theorem valuesAlong_comp {I' : Fin n → SimplexCategory} {L O : SSet.{u}}
    (i : L ⟶ h.lifted (1 : ℕ) I') (κ : O ⟶ NDelta.over.{u} I') (g : I' ⟶ I)
    (hi : i ≫ h.forgetAlg (1 : ℕ) I' = SSet.const s ≫
      restrAlg ((exists_predStable_deltaPower h.base hn h.good).1 (1 : ℕ)) g) :
    h.valuesAlong i κ ≫ w = (snd _ _ ≫ κ ≫ shapeMap g) ≫ algDiagram s := by
  have e₂ := h.algFamily_comp_forgetAlg (1 : ℕ) I' (𝟙 _)
  have e₃ := algFamily_comp (h.forgetAlg (1 : ℕ) I') (𝟙 (composite q (1 : ℕ) _))
  have e₄ := algFamily_comp_restrAlg
    ((exists_predStable_deltaPower h.base hn h.good).1 (1 : ℕ)) g (𝟙 _)
  have e₅ := algFamily_comp (restrAlg ((exists_predStable_deltaPower h.base hn h.good).1 (1 : ℕ)) g)
    (𝟙 (composite q (1 : ℕ) _))
  rw [Category.id_comp] at e₂ e₄
  rw [Category.comp_id] at e₃ e₅
  rw [valuesAlong, Category.assoc, ← e₂, e₃, lift_whiskerLeft_assoc, Category.assoc, hi,
    ← Category.assoc (fst _ _), SSet.comp_const, ← lift_whiskerLeft_assoc, ← e₅, e₄,
    lift_whiskerRight_assoc, lift_whiskerLeft, Category.assoc,
    algDiagram, comp_lift_assoc, comp_lift, Category.comp_id, SSet.comp_const, SSet.comp_const]

/-- The values restrict to other shapes. -/
theorem valuesAlong_restrAlg {I' J : Fin n → SimplexCategory} {L O : SSet.{u}}
    (i : L ⟶ h.lifted (1 : ℕ) I') (g : J ⟶ I') (κ : O ⟶ NDelta.over.{u} J) :
    h.valuesAlong (i ≫ restrAlg (h.predStable_isLifted hn (1 : ℕ)) g) κ =
      h.valuesAlong i (κ ≫ shapeMap g) := by
  have e₄ := algFamily_comp_restrAlg (h.predStable_isLifted hn (1 : ℕ)) g (𝟙 _)
  have e₅ := algFamily_comp (restrAlg (h.predStable_isLifted hn (1 : ℕ)) g) (𝟙 _)
  rw [Category.id_comp] at e₄
  rw [Category.comp_id] at e₅
  rw [valuesAlong, valuesAlong, ← Category.assoc (fst _ _), ← lift_whiskerLeft_assoc, ← e₅, e₄,
    lift_whiskerRight_assoc, lift_whiskerLeft, Category.assoc]

/-- The values of a point of a restriction. -/
def pointFamily (A : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    (h.restrictedPoints hn s).obj A ⊗ nerve (Under A) ⟶ W :=
  h.valuesAlong ((h.restrictedPointsIncl hn s).app A) (nerveMap (underShapes A))

/-- The values of a point lie over those of the algebra. -/
theorem pointFamily_comp (A : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    h.pointFamily hn s A ≫ w = (snd _ _ ≫ nerveMap (Under.forget A)) ≫ algDiagram s := by
  rw [← nerveMap_underShapes_comp]
  exact h.valuesAlong_comp hn s _ _ (shapeHom A)
    ((fibre_ι_comp _ _).trans (SSet.const_comp _ _).symm)

end IsMonoidalFibration

end Supplements

end
