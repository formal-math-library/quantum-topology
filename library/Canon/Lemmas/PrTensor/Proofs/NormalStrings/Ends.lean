import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.AlgebraPaths
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.UnitValues
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.ValueDiagrams
import Canon.Lemmas.PrTensor.Proofs.NormalStrings.StringTrans
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Rows
import Canon.PrTensor.Presentation.Proofs.LevelPoints.CellDiagrams
import Canon.PrTensor.Presentation.Proofs.TensPort.DataPoints

/-!
# The ends of strings over a point

A normal string of level diagrams over a point has two ends, joined by a morphism, and every such
morphism has an inverse.  So the algebras in the 2-category of finite families of locally
presentable linear categories that have the diagrams of the two ends are homotopic.

## Main results

* `BraidedDualizability.TensModel.algebraDiagram_eq_levelDiagram`: the diagram of an algebra with
  the point of a vertex.
* `BraidedDualizability.TensModel.WritesStrings.π₀_mk_ends_eq`: the ends of a string over a point go
  to one component.
-/

universe w

open CategoryTheory Simplicial Opposite PrTensor InfinityCat
open CobordismLow.DualLink (IsComponentInclusion)
open HigherCat hiding SegalGamma
open HigherCat.Bridge (toGammaSpace)
open PrTensor.AlgebraPoints
open ComparisonTheorems.TCPresentation (rows rowsProj IsAlgRowsEmbedding onObject firstIndex
  firstIndex_hom valuesAt)
open ComparisonTheorems.TCPresentation.Points (chainPlaces)

namespace BraidedDualizability.TensModel

open BrTensModel.Small (UTrans)
open BrTensModel.Universe (objPoint)
open BrTensModel.Universe.GammaSpace (anchored anchorObj)

variable {k : Type w} [Field k]
  {Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) 1}

/-- The level diagram of a vertex of the space of normal strings over a point. -/
abbrev vertexLevel (z : ((normalStrings k).stringSpace.obj
    (Canon.SegalGamma.mk 1, op (Canon.MultiSimplex.zero 3))) _⦋0⦌) : LevelData k 1 (Fin 1) :=
  (((stringChain z).obj (0 : Fin 1)).1 0).1

section

variable {z z' : ((normalStrings k).stringSpace.obj
    (Canon.SegalGamma.mk 1, op (Canon.MultiSimplex.zero 3))) _⦋0⦌}
  {y y' : ((Y.obj (1 : ℕ)).obj (op (Canon.MultiSimplex.zero 3))) _⦋0⦌}
  (hy : ((ι.app (1 : ℕ)).app (op (Canon.MultiSimplex.zero 3))).app (op ⦋0⦌) y = vertexPoint z)

include hy

/-- The diagram of an algebra with the point of a vertex is the diagram of the level diagram of this
vertex. -/
theorem algebraDiagram_eq_levelDiagram : algebraDiagram (𝟙 (Y.obj (1 : ℕ)) ≫ ι.app (1 : ℕ))
    (firstIndex (Canon.MultiSimplex.zero 3)) (Iso.refl _) y =
      levelDiagram (chainPlaces 0) (vertexLevel z) := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain z)
  have hX := isNormal_of_comp_eq h
  have hV : V 0 = ((stringChain z).obj (0 : Fin 1)).1 0 := by
    rw [← h]
    rfl
  have hI : (fun _ => (Canon.MultiSimplex.zero 3) 0) =
      (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj (Canon.MultiSimplex.zero 3)) :=
    funext fun i => congrArg (Canon.MultiSimplex.zero 3) (by fin_cases i; rfl)
  have e := eq_of_heq (overFunctor_comp_allPlaces.{w + 2} hI)
  rw [← firstIndex_hom (Canon.MultiSimplex.zero 3) hI] at e
  rw [vertexLevel, ← hV]
  exact (algebraDiagram_eq_valuesAt _ _ (hy.trans (vertexPoint_eq h hX)) (Iso.refl _)
    (SSet.stdSimplex.obj₀Equiv.symm 0)).trans
      (congrArg (fun P => valuesAt (levelFamilies k 1 0) P (V 0).1) e)

/-- Two algebras with the points of two vertices are homotopic if there is a morphism between the
level diagrams of these vertices. -/
theorem π₀_mk_eq_of_levelHom (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
    (hy' : ((ι.app (1 : ℕ)).app (op (Canon.MultiSimplex.zero 3))).app (op ⦋0⦌) y' = vertexPoint z')
    (F : LevelHom (vertexLevel z) (vertexLevel z')) : SSet.π₀.mk y = SSet.π₀.mk y' := by
  have := LevelHom.isEquivalence_app F
  exact π₀_mk_eq_of_trans (PrOp2.isSymmetricMonoidal_rowsProj k) hι (j := 𝟙 _)
    (fun K => .of_isIso (𝟙 _)) (isCellInclusion_zero _) _ _ rfl (algebraDiagram_eq_levelDiagram hy)
      (algebraDiagram_eq_levelDiagram hy') (σ := (levelTrans (chainPlaces 0) _ _).obj F)
        (isUnitArrow_valueTrans _ _ ⟨F.inverse, ⟨F.compInverse⟩, ⟨F.inverseComp⟩⟩ fun _ _ => rfl)
          fun _ h => absurd rfl h

end

/-- **The ends of a string over a point** go to one component. -/
theorem WritesStrings.π₀_mk_ends_eq (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
    {U : UTrans (anchored (normalStrings k).stringSpace) (toGammaSpace Y)}
    (hU : WritesStrings ι U) (f : (normalStrings k).cat 1 0 1) :
    SSet.π₀.mk (onObject (ComparisonTheorems.TCPresentation.levelTrans U 1)
        (anchorObj (objPoint (((normalStrings k).restrB 1 0 (SimplexCategory.δ 1)).obj f) :
          ((normalStrings k).stringSpace.level 1).Object))) =
      SSet.π₀.mk (onObject (ComparisonTheorems.TCPresentation.levelTrans U 1)
        (anchorObj (objPoint (((normalStrings k).restrB 1 0 (SimplexCategory.δ 0)).obj f) :
          ((normalStrings k).stringSpace.level 1).Object))) :=
  π₀_mk_eq_of_levelHom (hU _ _ _) hι (hU _ _ _) (f.1.2.map (zero_le_one (α := Fin 2)))

end BraidedDualizability.TensModel
