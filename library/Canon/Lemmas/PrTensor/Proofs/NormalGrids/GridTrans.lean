import Canon.Lemmas.PrTensor.Proofs.Labelling.PointFamilies
import Canon.Lemmas.PrTensor.Proofs.NormalGrids.GridChains
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Points

/-!
# The map from the strings of Morita grids to the algebras in `Pr`

The constant vertices of the space of normal strings of Morita grids give points of the `Γ`-object
of all maps into the powers of the rows of `Pr`.  A `Γ`-object of algebras that contains these
points receives a natural family of maps from the constant vertices.

## Main definitions and results

* `BraidedDualizability.BrTensModel.WritesGrids`: a family of maps takes the vertices to their
  points.
* `BraidedDualizability.BrTensModel.gridTrans`, `writesGrids_gridTrans`: the family of maps.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite PrTensor
open ComparisonTheorems.TCPresentation (rows rowsProj IsAlgRowsEmbedding)
open HigherCat hiding SegalGamma
open HigherCat.Bridge (toGammaSpace toGammaSpaceMap)
open BraidedDualizability.BrTensModel.Small (UTrans)

namespace BraidedDualizability.BrTensModel

variable {k : Type w} [Field k]

variable (k) in
/-- The constant vertices of the space of normal strings of Morita grids. -/
abbrev gridVertices : Canon.SegalGamma × (Canon.MultiSimplex 4)ᵒᵖ ⥤ Type (w + 1) :=
  Canon.GammaSpace.constantPart (vertexDiagram (normalGrids k).stringSpace) {2}

/-- The point of a constant vertex of the space of normal strings of Morita grids. -/
def gridVertexPoint (p : Canon.SegalGamma × (Canon.MultiSimplex 4)ᵒᵖ)
    (x : (gridVertices k).obj p) :
    ((toGammaSpace (rowsAmbient (rows (PrOp2.{w} k)) 2)).obj p) _⦋0⦌ :=
  vertexPoint (K := p.2.unop) x.1

/-- The points of the constant vertices are natural. -/
theorem gridVertexPoint_map ⦃p q : Canon.SegalGamma × (Canon.MultiSimplex 4)ᵒᵖ⦄ (φ : p ⟶ q)
    (x : (gridVertices k).obj p) : gridVertexPoint q ((gridVertices k).map φ x) =
      ((toGammaSpace (rowsAmbient (rows (PrOp2.{w} k)) 2)).map φ).app (op ⦋0⦌)
        (gridVertexPoint p x) :=
  (map_vertexPoint φ x.1).symm

variable {Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (2 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) 2}

/-- A natural family of maps from the constant vertices of the strings of Morita grids to a
`Γ`-object of algebras *writes the grids* when it takes every vertex to its point. -/
def WritesGrids (ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) 2)
    (U : UTrans (normalGrids k).constantPoints (toGammaSpace Y)) : Prop :=
  ∀ (γ : Canon.SegalGamma) (K : Fin 4 → SimplexCategory)
    (x : ((normalGrids k).constantPoints.obj (γ, op K)) _⦋0⦌),
      ((ι.app γ.card).app (op K)).app (op ⦋0⦌) ((U.app (γ, op K)).app (op ⦋0⦌) x) =
        vertexPoint x.1

variable (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
  (h : ∀ (γ : Canon.SegalGamma) (K : Fin 4 → SimplexCategory)
    (z : ((normalGrids k).stringSpace.obj (γ, op K)) _⦋0⦌),
      vertexPoint z ∈ Set.range (((ι.app γ.card).app (op K)).app (op ⦋0⦌)))

/-- The natural family of maps from the constant vertices to a `Γ`-object of algebras that contains
their points. -/
def gridTrans : UTrans (normalGrids k).constantPoints (toGammaSpace Y) :=
  UTrans.ofPartPoints ι hι.injective_app gridVertexPoint gridVertexPoint_map
    fun p x => h p.1 p.2.unop x.1

/-- The values of the family of maps. -/
theorem app_gridTrans (p : Canon.SegalGamma × (Canon.MultiSimplex 4)ᵒᵖ)
    (x : (gridVertices k).obj p) : ((toGammaSpaceMap ι).app p).app (op ⦋0⦌)
      (((gridTrans hι h).app p).app (op ⦋0⦌) x) = gridVertexPoint p x :=
  UTrans.app_ofPartPoints ι hι.injective_app gridVertexPoint gridVertexPoint_map
    (fun p x => h p.1 p.2.unop x.1) p x

/-- The family of maps writes the grids. -/
theorem writesGrids_gridTrans : WritesGrids ι (gridTrans hι h) :=
  fun γ K x => app_gridTrans hι h (γ, op K) x

end BraidedDualizability.BrTensModel
