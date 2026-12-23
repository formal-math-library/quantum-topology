import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.ValueDiagrams
import Canon.Lemmas.PrTensor.Proofs.GridEnds.ObjectPaths
import Canon.Lemmas.PrTensor.Proofs.NormalGrids.GridTrans
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.ObjectPoints

/-!
# The ends of strings of grids over a point

A normal string of Morita grids over a point has two ends, joined by a morphism of grids.  The
algebras in the 2-category of finite families of locally presentable linear categories that have the
diagrams of the two ends are homotopic.

## Main results

* `BraidedDualizability.BrTensModel.algebraDiagram_eq_familyDiagram`: the diagram of an algebra with
  the point of a vertex.
* `BraidedDualizability.BrTensModel.WritesGrids.π₀_mk_ends_eq`: the ends of a string over a point go
  to one component.
-/

universe w

open CategoryTheory Simplicial Opposite PrTensor InfinityCat
open CartesianMonoidalCategory (lift)
open HigherCat hiding SegalGamma
open HigherCat.Bridge (toGammaSpace gammaIdentity)
open PrTensor.AlgebraPoints
open ComparisonTheorems.TCPresentation (rows rowsProj IsAlgRowsEmbedding levelTrans onObject)
open BraidedDualizability.BrTensModel.Small (UTrans)

namespace BraidedDualizability.BrTensModel

variable {k : Type w} [Field k]
  {Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (2 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) 2}

/-- The grid of a vertex of the space of normal strings over a point. -/
abbrev vertexGrid (z : ((normalGrids k).stringSpace.obj (Canon.SegalGamma.mk 1,
    op (Canon.MultiSimplex.zero 4))) _⦋0⦌) : GridData k 1 (Fin (0 + 1)) (Fin (0 + 1)) :=
  (((stringChain z).obj (0 : Fin 1)).1 0).1

section

variable {z z' : ((normalGrids k).stringSpace.obj
    (Canon.SegalGamma.mk 1, op (Canon.MultiSimplex.zero 4))) _⦋0⦌}
  {y y' : ((Y.obj (1 : ℕ)).obj (op (Canon.MultiSimplex.zero 4))) _⦋0⦌}
  (hy : ((ι.app (1 : ℕ)).app (op (Canon.MultiSimplex.zero 4))).app (op ⦋0⦌) y = vertexPoint z)

include hy

/-- The diagram of an algebra with the point of a vertex is that of the grid of this vertex. -/
theorem algebraDiagram_eq_familyDiagram :
    algebraDiagram (K := Canon.MultiSimplex.zero 4) (ι.app (1 : ℕ)) (Iso.refl _) (Iso.refl ⦋0⦌) y =
      familyDiagram (shapeMap (𝟙 _) ≫ lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ≫
        placesOver (FinPtd.ofGamma.obj (1 : ℕ)) _) (vertexGrid z) := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain z)
  have hV : V 0 = ((stringChain z).obj (0 : Fin 1)).1 0 := by
    rw [← h]
    rfl
  rw [vertexGrid, ← hV]
  exact algebraDiagram_eq_valuesAt _ _ (hy.trans (vertexPoint_eq h (isNormal_of_comp_eq h)))
    (Iso.refl _) (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- Two algebras with the points of two vertices are homotopic if there is a morphism between the
grids of these vertices. -/
theorem π₀_mk_eq_of_vertexGrids (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
    (hy' : ((ι.app (1 : ℕ)).app (op (Canon.MultiSimplex.zero 4))).app (op ⦋0⦌) y' = vertexPoint z')
    (F : GridHom (vertexGrid z) (vertexGrid z')) : SSet.π₀.mk y = SSet.π₀.mk y' :=
  π₀_mk_eq_of_gridHom hι F (algebraDiagram_eq_familyDiagram hy)
    (algebraDiagram_eq_familyDiagram hy')

end

/-- **The ends of a string of grids over a point** go to one component. -/
theorem WritesGrids.π₀_mk_ends_eq (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
    {U : UTrans (normalGrids k).constantPoints (toGammaSpace Y)} (hU : WritesGrids ι U)
    (f : (normalGrids k).cat 1 0 0 1) :
    SSet.π₀.mk (onObject (levelTrans U 1) (GridDiagram.objectConstantPoint
        (((normalGrids k).restrS 1 0 0 (SimplexCategory.δ 1)).obj f))) =
      SSet.π₀.mk (onObject (levelTrans U 1) (GridDiagram.objectConstantPoint
        (((normalGrids k).restrS 1 0 0 (SimplexCategory.δ 0)).obj f))) :=
  π₀_mk_eq_of_vertexGrids (hU _ _ _) hι (hU _ _ _) (f.1.2.map (zero_le_one (α := Fin 2)))

end BraidedDualizability.BrTensModel
