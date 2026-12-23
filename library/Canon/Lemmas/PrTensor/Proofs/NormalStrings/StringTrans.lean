import Canon.Lemmas.PrTensor.Proofs.Labelling.PointFamilies
import Canon.PrTensor.Presentation.Proofs.LevelPoints.StringPoints
import Canon.PrTensor.Presentation.Proofs.TensPort.Anchor

/-!
# The map from the strings of Morita level diagrams to the algebras in `Pr`

The anchored vertices of the space of normal strings of Morita level diagrams give points of the
`Γ`-object of all maps into the powers of the rows of `Pr`.  A `Γ`-object of algebras that contains
these points receives a natural family of maps from the anchored vertices.

## Main definitions and results

* `BraidedDualizability.TensModel.WritesStrings`: a family of maps takes the vertices to their
  points.
* `BraidedDualizability.TensModel.stringTrans`, `writesStrings_stringTrans`: the family of maps.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite PrTensor
open ComparisonTheorems.TCPresentation (rows rowsProj IsAlgRowsEmbedding)
open HigherCat hiding SegalGamma
open HigherCat.Bridge (toGammaSpace toGammaSpaceMap)
open BraidedDualizability.BrTensModel.Small (UTrans)
open BraidedDualizability.BrTensModel.Universe.GammaSpace (anchored vertexSets)

namespace BraidedDualizability.TensModel

variable {k : Type w} [Field k]

variable (k) in
/-- The anchored vertices of the space of normal strings of Morita level diagrams. -/
abbrev stringVertices : Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ ⥤ Type (w + 1) :=
  Canon.GammaSpace.constantPart (vertexSets (normalStrings k).stringSpace) {0, 1}

/-- The point of an anchored vertex of the space of normal strings of Morita level diagrams. -/
def stringVertexPoint (p : Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ)
    (x : (stringVertices k).obj p) :
    ((toGammaSpace (rowsAmbient (rows (PrOp2.{w} k)) 1)).obj p) _⦋0⦌ :=
  vertexPoint (K := p.2.unop) x.1

/-- The points of the anchored vertices are natural. -/
theorem stringVertexPoint_map ⦃p q : Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ⦄ (φ : p ⟶ q)
    (x : (stringVertices k).obj p) : stringVertexPoint q ((stringVertices k).map φ x) =
      ((toGammaSpace (rowsAmbient (rows (PrOp2.{w} k)) 1)).map φ).app (op ⦋0⦌)
        (stringVertexPoint p x) :=
  (map_vertexPoint φ x.1).symm

variable {Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) 1}

/-- A natural family of maps from the anchored vertices of the strings of Morita level diagrams to a
`Γ`-object of algebras *writes the strings* when it takes every vertex to its point. -/
def WritesStrings (ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) 1)
    (U : UTrans (anchored (normalStrings k).stringSpace) (toGammaSpace Y)) : Prop :=
  ∀ (γ : Canon.SegalGamma) (K : Fin 3 → SimplexCategory)
    (x : ((anchored (normalStrings k).stringSpace).obj (γ, op K)) _⦋0⦌),
      ((ι.app γ.card).app (op K)).app (op ⦋0⦌) ((U.app (γ, op K)).app (op ⦋0⦌) x) =
        vertexPoint x.1

variable (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
  (h : ∀ (γ : Canon.SegalGamma) (K : Fin 3 → SimplexCategory)
    (z : ((normalStrings k).stringSpace.obj (γ, op K)) _⦋0⦌),
      vertexPoint z ∈ Set.range (((ι.app γ.card).app (op K)).app (op ⦋0⦌)))

/-- The natural family of maps from the anchored vertices to a `Γ`-object of algebras that contains
their points. -/
def stringTrans : UTrans (anchored (normalStrings k).stringSpace) (toGammaSpace Y) :=
  UTrans.ofPartPoints ι hι.injective_app stringVertexPoint stringVertexPoint_map
    fun p x => h p.1 p.2.unop x.1

/-- The values of the family of maps. -/
theorem app_stringTrans (p : Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ)
    (x : (stringVertices k).obj p) : ((toGammaSpaceMap ι).app p).app (op ⦋0⦌)
      (((stringTrans hι h).app p).app (op ⦋0⦌) x) = stringVertexPoint p x :=
  UTrans.app_ofPartPoints ι hι.injective_app stringVertexPoint stringVertexPoint_map
    (fun p x => h p.1 p.2.unop x.1) p x

/-- The family of maps writes the strings. -/
theorem writesStrings_stringTrans : WritesStrings ι (stringTrans hι h) :=
  fun γ K x => app_stringTrans hι h (γ, op K) x

end BraidedDualizability.TensModel
