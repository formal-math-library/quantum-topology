/-
The diagrams of the images of the cells of presentable tensor categories.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Functors.TransformationDiagrams
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.TopMorphisms
import Canon.Lemmas.PrTensor.Proofs.LineCells.MorphismDiagrams
import Canon.Lemmas.PrTensor.Proofs.NormalStrings.StringTrans
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LabelDiagrams

/-!
# The images of the cells of presentable tensor categories

A natural family of maps that takes the normal strings of Morita level diagrams to their points
takes a presentable tensor category to an object whose diagram is that of its level diagram, and a
bimodule category to such a 1-morphism.  The diagrams of the 2- and 3-morphisms of a cocontinuous
bimodule functor and of a transformation are those of their morphism of level diagrams and of their
icon.

## Main results

* `PrTensor.tensorDiagram_image`, `PrTensor.bimoduleDiagram_image`: tensor categories and bimodule
  categories.
* `PrTensor.morphismDiagram_image`, `PrTensor.topDiagram_image`: functors and transformations.
-/

universe v w w'

noncomputable section

open CategoryTheory Simplicial Opposite InfinityCat HigherCat HigherCat.Bridge
open Canon.MultiSimplicialSpace
open Canon (MultiSimplex MultiSimplicialSpace)
open ComparisonTheorems.TCPresentation hiding levelTrans
open CartesianMonoidalCategory (fst snd)
open MonoidalCategoryStruct (tensorHom)
open Published2.DuskinNerve

namespace PrTensor

namespace AlgebraPoints

variable {B : Type v} [Bicategory.{w, w'} B] {X : MultiSimplicialSpace.{max v w w'} 3}
  (j : X ⟶ (rowsAmbient (rows B) 1).obj (1 : ℕ))

/-- The diagram of chains of a point, whose first index is that of the algebras. -/
theorem pointDiagram_firstIndex {K : Fin (1 + 1 + 1) → SimplexCategory} (y : (X.obj (op K)) _⦋0⦌) :
    pointDiagram j (shapeIso (firstIndex K) (Iso.refl (mapLength K))).hom y =
      cellDiagram ((j.app (op K)).app _ y) := by
  have h : (SSet.stdSimplex.{max v w w'}.mapIso (Iso.refl (mapLength K))).hom = 𝟙 _ :=
    SSet.stdSimplex.map_id _
  exact congrArg (fun f => Diagram.homEquiv.symm
    (tensorHom ((NDelta.overFunctor.{max v w w'} 1).map (firstIndex K).hom) f ≫
      pointValue ((j.app (op K)).app _ y))) h

variable {x y : X.Object}

/-- The diagram of an object whose diagram of chains is constant. -/
theorem tensorDiagram_eq_of_const {D : Diagrams (chainShape.{max v w w'} 0) B}
    (h : cellDiagram ((j.app (op (MultiSimplex.zero 3))).app _ x) =
      Chains.constDiagram ⦋0⦌ (D.as.comap (fst _ _))) : tensorDiagram j x = D :=
  congrArg (fun W => Diagrams.mk (Chains.eval 0 (Diagram.comap (inclAt _
    (SSet.stdSimplex.obj₀Equiv.symm 0)) W))) ((pointDiagram_firstIndex j x).trans h)

/-- The diagram of a 1-morphism whose diagram of chains is constant. -/
theorem bimoduleDiagram_eq_of_const {z : (Hom x y).Object}
    {D : Diagrams (chainShape.{max v w w'} 1) B}
    (h : cellDiagram ((j.app (op ((MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2)))).app _
      z.1) = Chains.constDiagram ⦋0⦌ (D.as.comap (fst _ _))) : bimoduleDiagram j z = D :=
  (bimoduleDiagram_eq j z).trans (congrArg (fun W => Diagrams.mk (Chains.eval 0 (Diagram.comap
    (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm 0)) W))) ((pointDiagram_firstIndex j z.1).trans h))

variable {f g : (Hom x y).Object} {F G : (Hom f g).Object}

/-- The diagram of a 2-morphism in terms of its diagram of chains. -/
theorem morphismDiagram_homFrame (z : (Hom f g).Object) :
    morphismDiagram j ((CellSpace.refl X).hom x y) (homFrame.{max v w w'} x y) z =
      Chains.eval 0 (cellDiagram ((j.app _).app _ z.1.1)) :=
  (congrArg (fun γ => mapDiagram j γ _ z.1.1) (homFrame_algebra_app.{max v w w'} x y _)).trans
    (congrArg (Chains.eval 0) (pointDiagram_firstIndex j z.1.1))

/-- The diagram of a 3-morphism is its diagram of chains. -/
theorem topDiagram_homFrame (z : (Hom F G).Object) :
    topDiagram j ((CellSpace.refl X).hom x y) (homFrame.{max v w w'} x y) z =
      cellDiagram ((j.app (op ((MultiSimplex.cons 2).obj (⦋1⦌, topIndex)))).app _ z.1.1.1) := by
  have key {S : SSet.{max v w w'}} (D : Diagram S (Chains B ⦋1⦌)) : Chains.reindex (𝟙 ⦋1⦌) D = D :=
    rfl
  exact (congrArg (fun γ => chainDiagram j γ _ _ z.1.1.1)
    (homFrame_algebra_app.{max v w w'} x y topIndex)).trans ((congrArg (Chains.reindex (𝟙 ⦋1⦌))
      (pointDiagram_firstIndex j z.1.1.1)).trans (key _))

end AlgebraPoints

open BraidedDualizability.TensModel BraidedDualizability.TensModel.TensorCatBimodule
open BraidedDualizability.BrTensModel.Small (UTrans)
open BraidedDualizability.BrTensModel.Universe.GammaSpace (anchored)
open ComparisonTheorems.TCPresentation.Points (chainPlaces)
open Canon.Bridge.PrTensorCells
open AlgebraPoints hiding pointDiagram

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) 1}
  {U : UTrans (anchored (normalStrings k).stringSpace) (toGammaSpace Y)} (hU : WritesStrings ι U)
  {C D : TensCat k} {M N : BimodCatB C D} {F G : M ⟶ N}

variable (ι) in
/-- The points of the algebras in the first level of the diagram of spaces of a functor. -/
abbrev levelPoint : (toGammaSpace Y).level 1 ⟶ (rowsAmbient (rows (PrOp2.{w} k)) 1).obj (1 : ℕ) :=
  (toGammaSpaceLevel Y (1 : ℕ)).hom ≫ ι.app (1 : ℕ)

include hU

/-- The diagram of the image of a tensor category. -/
theorem tensorDiagram_image (C : TensCat k) : tensorDiagram (levelPoint ι)
      (onObject (ComparisonTheorems.TCPresentation.levelTrans U 1)
        ((normalStringCellData k).cells.anchor.obj C)) =
      levelDiagram (chainPlaces 0) (LevelData.ofCollage (TensorCat.collage (tens C))) :=
  tensorDiagram_eq_of_const _ ((congrArg cellDiagram (hU (Canon.SegalGamma.mk 1)
    (MultiSimplex.zero 3) ((normalStringCellData k).cells.anchor.obj C))).trans (cellDiagram_obj C))

/-- The diagram of the image of a bimodule category. -/
theorem bimoduleDiagram_image (M : BimodCatB C D) : bimoduleDiagram (levelPoint ι)
      (onObject (strictHom (ComparisonTheorems.TCPresentation.levelTrans U 1) _ _)
        ((normalStringCellData k).cells.anchor.bimodule M)) =
      levelDiagram (chainPlaces 1) (moritaLevel (bimod M)).1 :=
  bimoduleDiagram_eq_of_const _ ((congrArg cellDiagram (hU (Canon.SegalGamma.mk 1)
    ((MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2))
      ((normalStringCellData k).cells.anchor.bimodule M).1)).trans (cellDiagram_bimodule M))

/-- The diagram of the image of a cocontinuous bimodule functor. -/
theorem morphismDiagram_image (F : M ⟶ N) :
    curry (morphismDiagram (levelPoint ι) ((CellSpace.refl _).hom _ _) (homFrame _ _)
        (onObject (strictHom (strictHom (ComparisonTheorems.TCPresentation.levelTrans U 1) _ _) _ _)
          ((normalStringCellData k).cells.anchor.functor F))) =
      arrowDiagram ((levelTrans (chainPlaces 1) (moritaLevel (bimod M)).1
        (moritaLevel (bimod N)).1).obj ((moritaHom (bimod M) (bimod N)).obj (toBimHom F))) :=
  (congrArg curry ((morphismDiagram_homFrame _ _).trans (congrArg (fun y => Chains.eval 0
    (cellDiagram y)) (hU (Canon.SegalGamma.mk 1) ((MultiSimplex.cons 2).obj
      (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)))
        ((normalStringCellData k).cells.anchor.functor F).1.1)))).trans
          (Supplements.curry_eval_of_curry (curry_cellDiagram_functor F) 0)

/-- The diagram of the image of a bimodule transformation. -/
theorem topDiagram_image (t : F ⟶ G) :
    curry (topDiagram (levelPoint ι) ((CellSpace.refl _).hom _ _) (homFrame _ _)
        (onObject (strictHom (strictHom (strictHom (ComparisonTheorems.TCPresentation.levelTrans U 1)
          _ _) _ _) _ _) ((normalStringCellData k).cells.anchor.transformation t))) =
      arrowDiagram (Chains.ofChain (ComposableArrows.mk₁
        ((levelTrans (chainPlaces 1) (moritaLevel (bimod M)).1 (moritaLevel (bimod N)).1).map
          ((moritaHom (bimod M) (bimod N)).map (toBimHomTransformation t))))) :=
  (congrArg curry ((topDiagram_homFrame _ _).trans (congrArg cellDiagram
    (hU (Canon.SegalGamma.mk 1) ((MultiSimplex.cons 2).obj (⦋1⦌, topIndex))
      ((normalStringCellData k).cells.anchor.transformation t).1.1.1)))).trans
        (curry_cellDiagram_transformation t)

end PrTensor
