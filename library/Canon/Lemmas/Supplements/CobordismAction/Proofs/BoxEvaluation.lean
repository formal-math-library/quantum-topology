import Canon.Lemmas.Supplements.CobordismAction.Proofs.ConstantTransformations
import Canon.Lemmas.Supplements.CobordismAction.InnerPictures
import Canon.Lemmas.Supplements.CobordismAction.TheoryLifts

/-!
# The values of theories on the boxes inside cells

A theory of framed bordisms with pictures to a cell has values on the boxes inside the cell.  They
are cells of the target, and where the picture is empty they are the values of the framed theory
under it.  A box is a thickened point, so these are degenerate cells at the value at the point.
Thus the values on the boxes are a cell of the 2-endomorphisms of the value at the point.

## Main definitions

* `Supplements.boxTheories E`: families of framed theories, on boxes over their parameters.
* `Supplements.evaluation π`: the values of theories with pictures on the boxes inside cells.

## Main results

* `Supplements.areEquivalent_endomorphismCells`: the transformations from the boxes inside cells
  that agree with a framed theory on the empty pictures are the cells of the 2-endomorphisms of its
  value at the point.
* `Supplements.areEquivalent_theoryLifts`: if evaluation is a weak equivalence, then so are the
  theories with pictures.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

variable {E D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The values of families of framed theories on boxes over the parameters. -/
def boxTheories (E : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    BoxCell.toPicture.op ⋙ pictureSimplices (framedTheories E) ⟶
      transformationVertices (pointSlice.obj (Functor.uncurry.obj E)) outerBoxes :=
  Functor.whiskerLeft BoxCell.toPicture.op (familyTheories E) ≫
    transformationVertices.reindex (Functor.uncurry.obj E)
      (BoxCell.toPicture ⋙ baseBord ⋙ Functor.uncurry)
      (CategoryTheory.Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin 3 → SimplexCategory)ᵒᵖ) ≫
      transformationVertices.precomp _ outerBoxes.bord

/-- The values of theories of framed bordisms with pictures on the boxes inside cells. -/
def evaluation (π : E ⟶ D) :
    Functor.Elements.precomp BoxCell.toPicture.op (pictureSimplices (framedTheories E)) ⋙
      theoryLifts π ⟶ CategoryOfElements.map (boxTheories E) ⋙
        lifts (pointSlice.map (Functor.uncurry.map π)) innerBoxes.looped
          (innerBoxes.outer (𝟙 boxShape)) :=
  Functor.whiskerLeft (CategoryOfElements.map
    (Functor.whiskerLeft BoxCell.toPicture.op (familyTheories E)))
      (lifts.reindex (Functor.uncurry.map π)
        (Functor.whiskerLeft BoxCell.toPicture (Functor.whiskerRight emptyPicture Functor.uncurry))
        (Functor.whiskerLeft BoxCell.toPicture (Functor.whiskerRight forgetPicture Functor.uncurry))
        (CategoryTheory.Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin 3 → SimplexCategory)ᵒᵖ) ≫
      Functor.whiskerLeft (CategoryOfElements.map (transformationVertices.reindex
          (Functor.uncurry.obj E) (BoxCell.toPicture ⋙ baseBord ⋙ Functor.uncurry)
          (CategoryTheory.Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin 3 → SimplexCategory)ᵒᵖ)))
        (lifts.restrict (pointSlice.map (Functor.uncurry.map π))
          (innerBoxes.outer loopedShape.ι ≫ outerBoxes.bord) innerBoxes.picture outerBoxes.bord
          innerBoxes.looped_picture innerBoxes.outer_bord))

namespace outerBoxes

/-- The contraction of all boxes to the unit cube. -/
def contract : cylinders outerBoxes ⟶ outerBoxes where
  app J :=
    { app K := lift ((fst ((IntN 3).obj K) _ ▷ Δ[1]) ≫ IntN.contraction 3 K)
        (fst _ Δ[1] ≫ snd ((IntN 3).obj K) ((paramShape.obj J).obj K))
      naturality _ _ _ := by
        ext L q
        rfl }
  naturality _ _ _ := by
    ext K L q
    rfl

/-- The unit cube over the parameters of the cells. -/
def unit : paramShape ⟶ outerBoxes where
  app J :=
    { app K := lift (SSet.const (IntN.unit 3 K)) (𝟙 _)
      naturality _ _ _ := by
        ext L q
        rfl }
  naturality _ _ _ := by
    ext K L q
    rfl

/-- The contraction starts at the identity. -/
theorem endZero_contract : endZero outerBoxes ≫ contract = 𝟙 _ := by
  ext J K L ⟨I, x⟩
  refine Prod.ext ?_ rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (IntN.ι₀_contraction 3 K) L) I

/-- The contraction ends at the unit cube. -/
theorem endOne_contract : endOne outerBoxes ≫ contract = snd _ _ ≫ unit := by
  ext J K L ⟨I, x⟩
  refine Prod.ext ?_ rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (IntN.ι₁_contraction 3 K) L) I

end outerBoxes

section Point

/-- The values of framed theories at the point, for families over the parameters of boxes. -/
def slicedValues (E : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    BoxCell.toPicture.op ⋙ pictureSimplices (framedTheories E) ⟶
      boxParam.op ⋙ (pointSlice.obj (Functor.uncurry.obj E)).core :=
  boxValues (X := framedTheories E) (PBordFrGamma.evalPoint 3 E)

/-- The values of framed theories on the unit cube are those at the point. -/
theorem objectValue_boxTheories (J : BoxCellᵒᵖ)
    (Z : (BoxCell.toPicture.op ⋙ pictureSimplices (framedTheories E)).obj J) :
    objectValue ((boxTheories E ≫ transformationVertices.precomp _ outerBoxes.unit).app J Z).1 =
      SSet.yonedaEquiv.symm ((slicedValues E).app J Z) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (symmMonoidalFun.evalObj_eq E
    (PBordFrGamma.point 3)) (op ⦋J.unop.cell.dim⦌)) Z
  refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv.symm h).trans
    (SSet.yonedaEquiv.symm_apply_apply _)).symm
  ext m s
  have e : framedBox (fun i => IntSimplex.const ((zeroIndex 3 : Fin 3 → SimplexCategory) i).len
      m.unop.len 0 1 zero_lt_one) = StableStrTuple.spatial (fun _ => 0) (PBordFrGamma.point 3) :=
    (framedBox_spatial (k := fun _ => 0) (fun _ => 0) fun _ => IntSimplex.unitFamily 0 0).symm
  exact congrArg (fun v : ((functorSource (PBordFrGamma 3 3)).obj
      ((1 : ℕ), op (zeroIndex 3))).obj m =>
    (Z.1 0 (ComposableArrows.mk₀ (((1 : ℕ), op (zeroIndex 3)) : SegalGamma × _))).app m
      ⟨v, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[J.unop.cell.dim] ⟶ Δ[0]).app m s, s⟩)
    (Prod.ext e rfl)

/-- Equal targets with equal objects have equal cells of 2-endomorphisms. -/
theorem lifts_objectFamilies_congr {T : BoxCellᵒᵖ ⥤ Type}
    {E₁ D₁ E₂ D₂ : NUpleSimplicialSpace.{0} 3} (hE : E₁ = E₂) (hD : D₁ = D₂) {p₁ : E₁ ⟶ D₁}
    {p₂ : E₂ ⟶ D₂} (hp : ∀ k, HEq (p₁.app k) (p₂.app k)) {x₁ : T ⟶ boxParam.op ⋙ E₁.core}
    {x₂ : T ⟶ boxParam.op ⋙ E₂.core} (hx : HEq x₁ x₂) :
    CategoryOfElements.map (x₁ ≫ objectFamilies E₁) ⋙ lifts p₁ loopedShape.ι boxShape.param =
      CategoryOfElements.map (x₂ ≫ objectFamilies E₂) ⋙ lifts p₂ loopedShape.ι boxShape.param := by
  subst hE hD
  obtain rfl := eq_of_heq hx
  obtain rfl : p₁ = p₂ := NatTrans.ext (funext fun k => eq_of_heq (hp k))
  rfl

/-- The value at `⟨1⟩` of a diagram made from a functor is the value of the functor. -/
theorem pointSlice_uncurry (E : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    pointSlice.obj (Functor.uncurry.obj E) = E.obj (1 : ℕ) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ g =>
    heq_of_eq (symmMonoidalFun.uncurry_map_sectR E g)

/-- The cells of the 2-endomorphisms of the values at the point, in the diagrams made from the
targets. -/
theorem endomorphismCells_eq (π : E ⟶ D) :
    CategoryOfElements.map (slicedValues E ≫ objectFamilies _) ⋙
        lifts (pointSlice.map (Functor.uncurry.map π)) loopedShape.ι boxShape.param =
      endomorphismCells π :=
  lifts_objectFamilies_congr (pointSlice_uncurry E) (pointSlice_uncurry D) (fun _ => HEq.rfl)
    (HEq.refl (slicedValues E))

end Point

section Equivalence

variable (hE : ∀ k, SSet.KanComplex ((E.obj (1 : ℕ)).obj k))
  (hD : ∀ k, SSet.KanComplex ((D.obj (1 : ℕ)).obj k)) (π : E ⟶ D)

include hE hD

/-- The boxes inside a cell may be replaced by its shape, with the unit cube for all boxes. -/
theorem areEquivalent_lifts_innerBoxes :
    AreEquivalent (CategoryOfElements.map (boxTheories E) ⋙
        lifts (pointSlice.map (Functor.uncurry.map π)) innerBoxes.looped
          (innerBoxes.outer (𝟙 boxShape)))
      (CategoryOfElements.map (boxTheories E ≫ transformationVertices.precomp _ outerBoxes.unit) ⋙
        lifts (pointSlice.map (Functor.uncurry.map π)) loopedShape.ι boxShape.param) := by
  have hE' (k) : SSet.KanComplex ((pointSlice.obj (Functor.uncurry.obj E)).obj k) := hE k
  have hD' (k) : SSet.KanComplex ((pointSlice.obj (Functor.uncurry.obj D)).obj k) := hD k
  refine (AreEquivalent.lifts_of_homotopy (pointSlice.map (Functor.uncurry.map π)) hE' hD'
    innerBoxes.looped (innerBoxes.outer (𝟙 boxShape))
    (boxTheories E ≫ transformationVertices.precomp _ outerBoxes.contract) (z₀ := boxTheories E)
    (z₁ := boxTheories E ≫ transformationVertices.precomp _ outerBoxes.unit ≫
      transformationVertices.precomp _ (snd _ _)) ?_ ?_).trans ?_
  · rw [Category.assoc, ← transformationVertices.precomp_comp, outerBoxes.endZero_contract,
      transformationVertices.precomp_id, Category.comp_id]
  · rw [Category.assoc, ← transformationVertices.precomp_comp, outerBoxes.endOne_contract]
    exact congrArg (boxTheories E ≫ ·) (transformationVertices.precomp_comp _ _)
  · exact ((AreEquivalent.lifts_restrict (pointSlice.map (Functor.uncurry.map π)) hE' hD'
      (innerBoxes.shape loopedShape.ι) (innerBoxes.shape (𝟙 boxShape)) (snd _ _) rfl rfl
        (isWeakEquivalence_innerBoxes_shape _) (isWeakEquivalence_innerBoxes_shape _)).restrict
          (CategoryOfElements.map (boxTheories E ≫
            transformationVertices.precomp _ outerBoxes.unit))).symm

/-- The transformations from the boxes inside cells that agree with a framed theory on the empty
pictures are the cells of the 2-endomorphisms of its value at the point. -/
theorem areEquivalent_endomorphismCells :
    AreEquivalent (CategoryOfElements.map (boxTheories E) ⋙
        lifts (pointSlice.map (Functor.uncurry.map π)) innerBoxes.looped
          (innerBoxes.outer (𝟙 boxShape))) (endomorphismCells π) :=
  (congrArg (AreEquivalent _) (endomorphismCells_eq π)).mp
    ((areEquivalent_lifts_innerBoxes hE hD π).trans (AreEquivalent.lifts_objectFamilies
      (pointSlice.map (Functor.uncurry.map π)) hE hD _ _ _ (slicedValues E)
        objectValue_boxTheories))

/-- If theories with pictures are determined by their values on the boxes inside cells, then they
are on cells the 2-endomorphisms of the value at the point. -/
theorem areEquivalent_theoryLifts (h : ∀ x, IsWeakEquivalence ((evaluation π).app x)) :
    AreEquivalent (Functor.Elements.precomp BoxCell.toPicture.op _ ⋙ theoryLifts π)
      (endomorphismCells π) := by
  have e := AreEquivalent.of_isWeakEquivalence (fun x => kanComplex_liftSpace
    (pointSlice.map (Functor.uncurry.map π)) hE hD ((boxTheories E).app x.1 x.2)) (evaluation π) h
  exact e.trans (areEquivalent_endomorphismCells hE hD π)

end Equivalence

end Supplements

end
