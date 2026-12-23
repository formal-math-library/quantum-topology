import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.ValueDiagrams
import Canon.Lemmas.PrTensor.Proofs.GridCells.AllCells
import Canon.Lemmas.PrTensor.Proofs.GridCells.PlaneValueDiagrams
import Canon.Lemmas.PrTensor.Proofs.NormalGrids.GridTrans
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.DataCells

/-!
# The diagrams of the images of the cells of `BrTens`

A natural family of maps that takes the normal strings of Morita grids to their points takes a
braided tensor category, a central algebra and a centered bimodule category to algebras in `Pr`
whose diagrams are those of their planes.  The diagrams of the 3- and 4-morphisms of a functor of
centered bimodule categories and of a transformation are those of their morphism of planes and of
their icon.

## Main results

* `BraidedDualizability.BrTensModel.algebraDiagram_eq_planeValues`: the diagram of an algebra with
  the point of a constant string.
* `BraidedDualizability.BrTensModel.WritesGrids.hasPlaneDiagrams`: the images of all cells have the
  diagrams of their planes.
-/

universe u

noncomputable section

open CategoryTheory Bicategory MonoidalCategory Opposite Simplicial SSet InfinityCat PrTensor
open HigherCat hiding SegalGamma
open CartesianMonoidalCategory (fst snd lift)
open HigherCat.Bridge (gammaIdentity toGammaSpace toGammaSpaceLevel)
open Published2.DuskinNerve
open ComparisonTheorems.TCPresentation hiding KeepsIndices
open PrTensor.AlgebraPoints
open BraidedDualizability.BrTensModel.Small (UTrans)

namespace BraidedDualizability.BrTensModel

variable {k : Type u} [Field k]

/-- An isomorphism from a multi-index to itself is the identity. -/
theorem hom_eq_id {n : ℕ} {I : Fin n → SimplexCategory} (γ : I ≅ I) : γ.hom = 𝟙 I :=
  funext fun i => SimplexCategory.eq_id_of_isIso (γ.hom i)

/-- The places of pairs of chains for a multi-index whose entries have the same names. -/
theorem shapeMap_comp_eq {K : Fin (2 + 1 + 1) → SimplexCategory}
    (γ : algebraIndex K ≅ algebraIndex K) :
    shapeMap.{u + 2} γ.hom ≫ lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ≫
      placesOver (FinPtd.ofGamma.obj (1 : ℕ)) (algebraIndex K) = planePlaces (algebraIndex K) := by
  rw [hom_eq_id γ]
  exact (congrArg (· ≫ _) ((NDelta.overFunctor 2).map_id _)).trans (Category.id_comp _)

section

variable {K : Fin (2 + 1 + 1) → SimplexCategory}
  {I : Fin 2 → SimplexCategory} {A : NUpleSimplicialSpace.{u + 2} (2 + 1 + 1)}
  (j : A ⟶ (rowsAmbient (rows (PrOp2.{u} k)) 2).obj (1 : ℕ)) (γ : I ≅ algebraIndex K)
  {z : ((normalGrids k).stringSpace.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌}
  {y : (A.obj (op K)) _⦋0⦌} (hy : (j.app (op K)).app _ y = vertexPoint z)

include hy

/-- The point of an algebra with the point of a vertex. -/
theorem eq_valuePoint {V : Fin ((K 2).len + 1) → (moritaGridCondition k).Obj 1
      (Fin ((K 0).len + 1)) (Fin ((K 1).len + 1))}
    {X : Fin ((K 3).len + 1) ⥤ (moritaGridCondition k).StringsWith V}
    (h : X ⋙ (moritaGridCondition k).stringIncl V = stringChain z) : (j.app (op K)).app _ y =
      valuePoint (n := 2) (K := K) (gridFamilies k 1 (K 0).len (K 1).len)
        ((GridString.core fun v => (V v).1).simplex X (isNormal_of_comp_eq h))
          (placesOver (FinPtd.ofGamma.obj (1 : ℕ)) (algebraIndex K)) :=
  hy.trans (vertexPoint_eq h (isNormal_of_comp_eq h))

/-- The diagram of an algebra with the point of a constant string at a plane. -/
theorem algebraDiagram_eq_planeValues (δ : ⦋0⦌ ≅ mapLength K) {B : PlaneData k (K 0) (K 1)}
    {hB : B.IsMorita} (h : (Functor.const _).obj (GridCondition.constString
      (moritaGridCondition.ofPlane B hB)) = stringChain z) {B' : PlaneData k (I 0) (I 1)}
    (hB' : B' ≍ B) : algebraDiagram j γ δ y = planeValues (planePlaces I) B' := by
  obtain rfl : I = algebraIndex K := funext fun i => SimplexCategory.skeletal ⟨Pi.isoApp γ i⟩
  obtain rfl := eq_of_heq hB'
  let V (_ : Fin ((K 2).len + 1)) := moritaGridCondition.ofPlane B' hB
  let X : Fin ((K 3).len + 1) ⥤ (moritaGridCondition k).StringsWith V :=
    (Functor.const _).obj (GridString.const (V 0).1)
  exact (algebraDiagram_eq_valuesAt j γ (eq_valuePoint j hy (X := X) h) δ
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ (K 2) 0))).trans
      (congrArg (fun P => familyDiagram P (V 0).1) (shapeMap_comp_eq γ))

end

/-- The multi-index of strings of length one at squares. -/
abbrev stringIndex (J : Fin 1 → SimplexCategory) : Canon.MultiSimplex 4 :=
  (Canon.MultiSimplex.cons 3).obj (⦋1⦌, (Canon.MultiSimplex.cons 2).obj (⦋1⦌,
    (Canon.MultiSimplex.cons 1).obj (⦋1⦌, J)))

/-- The length of the chains of a single icon. -/
abbrev iconLength : Canon.MultiSimplex 1 :=
  (Canon.MultiSimplex.cons 0).obj (⦋1⦌, Canon.MultiSimplex.zero 0)

section Strings

variable {A : NUpleSimplicialSpace.{u + 2} (2 + 1 + 1)}
  (j : A ⟶ (rowsAmbient (rows (PrOp2.{u} k)) 2).obj (1 : ℕ)) {J : Fin 1 → SimplexCategory}
  {I : Fin 2 → SimplexCategory} (γ : I ≅ algebraIndex (stringIndex J))
  {z : ((normalGrids k).stringSpace.obj (Canon.SegalGamma.mk 1, op (stringIndex J))) _⦋0⦌}
  {y : (A.obj (op (stringIndex J))) _⦋0⦌}
  (hy : (j.app (op (stringIndex J))).app _ y = vertexPoint z)
  {V : Fin 2 → (moritaGridCondition k).Obj 1 (Fin (1 + 1)) (Fin (1 + 1))}
  {X : Fin ((J 0).len + 1) ⥤ (moritaGridCondition k).StringsWith V}
  (h : X ⋙ (moritaGridCondition k).stringIncl V = stringChain z)

include hy h

/-- The diagram of a chain of maps of algebras with the point of a vertex. -/
theorem curry_pointDiagram_eq_familyTrans
    {L L' : GridData k 1 (Fin ((I 0).len + 1)) (Fin ((I 1).len + 1))} (hL : L ≍ (V 0).1)
    (hL' : L' ≍ (V 1).1) {F : Fin ((J 0).len + 1) ⥤ GridHom L L'}
    (hF : F ≍ X ⋙ (GridString.core fun v => (V v).1).map (zero_le_one (α := Fin 2))) :
    curry (pointDiagram j (shapeIso γ (b := ⦋1⦌) (Iso.refl _)).hom y) =
      arrowDiagram (Chains.ofChain (l := J 0) (F ⋙ familyTrans (planePlaces I) L L')) := by
  obtain rfl : I = algebraIndex (stringIndex J) :=
    funext fun i => SimplexCategory.skeletal ⟨Pi.isoApp γ i⟩
  obtain rfl := eq_of_heq hL
  obtain rfl := eq_of_heq hL'
  obtain rfl := eq_of_heq hF
  refine (congrArg curry (pointDiagram_eq_valuesOver j γ (b := ⦋1⦌) (Iso.refl _)
    (eq_valuePoint j hy h))).trans ((curry_valuesOver _ _ _).trans ?_)
  exact congrArg (fun P => arrowDiagram (Chains.ofChain (l := J 0)
    ((X ⋙ (GridString.core fun v => (V v).1).map (zero_le_one (α := Fin 2))) ⋙
      familyTrans P (V 0).1 (V 1).1))) (shapeMap_comp_eq γ)

omit hy h in
/-- The diagram of a cell between two maps of algebras with the point of a vertex. -/
theorem curry_pointDiagram_eq_of_icon
    {I : Fin 2 → SimplexCategory} (γ : I ≅ algebraIndex (stringIndex iconLength))
    {z : ((normalGrids k).stringSpace.obj
      (Canon.SegalGamma.mk 1, op (stringIndex iconLength))) _⦋0⦌}
    {y : (A.obj (op (stringIndex iconLength))) _⦋0⦌}
    (hy : (j.app (op (stringIndex iconLength))).app _ y = vertexPoint z)
    {F F' : GridHom (V 0).1 (V 1).1} {η : F ⟶ F'} {hη : GridHom.IsIsoDiag η}
    (h : ComposableArrows.mk₁ (((moritaGridCondition k).stringIncl V).map
      (GridString.ofHomMap (W := fun v => (V v).1) η hη)) = stringChain z)
    {L L' : GridData k 1 (Fin ((I 0).len + 1)) (Fin ((I 1).len + 1))} (hL : L ≍ (V 0).1)
    (hL' : L' ≍ (V 1).1) {G G' : GridHom L L'} {θ : G ⟶ G'}
    (hθ : ComposableArrows.mk₁ θ ≍ ComposableArrows.mk₁ η) :
    curry (pointDiagram j (shapeIso γ (b := ⦋1⦌) (Iso.refl _)).hom y) =
      arrowDiagram (Chains.ofChain (l := ⦋1⦌)
        (ComposableArrows.mk₁ ((familyTrans (planePlaces I) L L').map θ))) := by
  refine (curry_pointDiagram_eq_familyTrans j γ hy
    (X := ComposableArrows.mk₁ (GridString.ofHomMap (W := fun v => (V v).1) η hη))
    ((mk₁_comp_eq _ _).trans h) hL hL' (F := ComposableArrows.mk₁ θ)
      (hθ.trans (heq_of_eq (mk₁_comp_eq (GridString.ofHomMap (W := fun v => (V v).1) η hη)
        ((GridString.core fun v => (V v).1).map (zero_le_one (α := Fin 2)))).symm))).trans ?_
  exact congrArg (fun F => arrowDiagram (Chains.ofChain (l := ⦋1⦌) F)) (mk₁_comp_eq θ _)

end Strings

section Frames

universe v w w'

variable {B : Type v} [Bicategory.{w, w'} B] {X : Canon.MultiSimplicialSpace.{max v w w'} 4}
  (j : X ⟶ (rowsAmbient (rows B) 2).obj (1 : ℕ)) {x y : X.Object}
  {f g : (Canon.MultiSimplicialSpace.Hom x y).Object}
  {M N : (Canon.MultiSimplicialSpace.Hom f g).Object}
  {F G : (Canon.MultiSimplicialSpace.Hom M N).Object}

/-- The diagram of a cell between two maps of algebras is its diagram of chains. -/
theorem topDiagram_homHomFrame (z : (Canon.MultiSimplicialSpace.Hom F G).Object) :
    topDiagram j (((CellSpace.refl X).hom x y).hom f g) (homHomFrame f g) z =
      AlgebraPoints.pointDiagram j (K := stringIndex iconLength)
        (shapeIso ((homHomFrame f g).algebra.app topIndex) (b := ⦋1⦌) (Iso.refl _)).hom
          z.1.1.1.1 := by
  have key {S : SSet.{max v w w'}} (D : Diagram S (Chains B ⦋1⦌)) : Chains.reindex (𝟙 ⦋1⦌) D = D :=
    rfl
  exact key _

end Frames

/-- **The images of the cells of** `BrTens` **have the diagrams of their planes.** -/
theorem WritesGrids.hasPlaneDiagrams
    {Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (2 + 1 + 1)}
    {ι : Y ⟶ rowsAmbient (rows (PrOp2.{u} k)) 2}
    {U : UTrans (normalGrids k).constantPoints (toGammaSpace Y)} (hU : WritesGrids ι U) :
    HasPlaneDiagrams (planeDiagrams k) ((toGammaSpaceLevel Y (1 : ℕ)).hom ≫ ι.app (1 : ℕ))
      ((Labelling.ofStrict (normalGridCellData k).labels.cells).map (levelTrans U 1)) where
  zero A := algebraDiagram_eq_planeValues (K := Canon.MultiSimplex.zero 4) _ _
    (hU _ _ ((normalGridCellData k).labels.objCell A)) (Iso.refl _)
      (hB := isMorita_objPlane A.1 _) rfl HEq.rfl
  one C := algebraDiagram_eq_planeValues (K := edgeIndex) _ _
    (hU _ _ ((normalGridCellData k).labels.oneCell C).1) (Iso.refl _)
      (hB := isMorita_onePlane C.1) rfl HEq.rfl
  two M := algebraDiagram_eq_planeValues (K := squareIndex) _ _
    (hU _ _ ((normalGridCellData k).labels.twoCell M).1.1) (Iso.refl _)
      (hB := isMorita_bimodPlane M.1) rfl HEq.rfl
  three {_ _ _ _ M N} F := by
    let V : Fin 2 → (moritaGridCondition k).Obj 1 (Fin (1 + 1)) (Fin (1 + 1)) :=
      ![moritaGridCondition.ofPlane _ (isMorita_bimodPlane M.1),
        moritaGridCondition.ofPlane _ (isMorita_bimodPlane N.1)]
    let F' := GridHom.ofPlaneHom ((centeredPlaneHomFunctor M.1 N.1).obj F.down.1)
    let X : Fin (0 + 1) ⥤ (moritaGridCondition k).StringsWith V :=
      (Functor.const _).obj (GridString.ofHom (W := fun v => (V v).1) F')
    exact Supplements.curry_eval_of_curry (curry_pointDiagram_eq_familyTrans
      (J := Canon.MultiSimplex.zero 1) (X := X)
      ((toGammaSpaceLevel Y (1 : ℕ)).hom ≫ ι.app (1 : ℕ)) _
      (hU _ _ ((normalGridCellData k).labels.threeCell F.down).1.1.1) rfl (I := squareShape)
      (L := GridData.ofPlane (bimodPlane M.1)) (L' := GridData.ofPlane (bimodPlane N.1)) HEq.rfl
      HEq.rfl (F := (Functor.const _).obj F') (heq_of_eq (ComparisonTheorems.TCPresentation.const_comp_eq
        (GridString.ofHom (W := fun v => (V v).1) F')
          ((GridString.core fun v => (V v).1).map (zero_le_one (α := Fin 2)))).symm)) 0
  four {_ _ _ _ M N F G} t := (congrArg curry (topDiagram_homHomFrame _ _)).trans <|
    curry_pointDiagram_eq_of_icon ((toGammaSpaceLevel Y (1 : ℕ)).hom ≫ ι.app (1 : ℕ)) _
      (V := ![moritaGridCondition.ofPlane _ (isMorita_bimodPlane M.1),
        moritaGridCondition.ofPlane _ (isMorita_bimodPlane N.1)])
      (hU _ _ ((normalGridCellData k).labels.fourCell t.down).1.1.1.1)
      (η := (GridHom.ofPlaneFunctor (bimodPlane M.1) (bimodPlane N.1)).map
        ((centeredPlaneHomFunctor M.1 N.1).map t.down))
      (hη := GridHom.isIsoDiag_of_atPoint (isMorita_bimodPlane M.1) ((GridHom.ofPoint_app
        (F := GridHom.ofPlaneHom ((centeredPlaneHomFunctor M.1 N.1).obj F.down.1))
          (G := GridHom.ofPlaneHom ((centeredPlaneHomFunctor M.1 N.1).obj G.down.1))
            ((centeredPlaneHomFunctor M.1 N.1).map t.down)).symm ▸
              isIsoDiag_centeredPlaneHom t.down))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
      (I := squareShape) (L := GridData.ofPlane (bimodPlane M.1))
      (L' := GridData.ofPlane (bimodPlane N.1)) HEq.rfl HEq.rfl HEq.rfl

end BraidedDualizability.BrTensModel
