import Canon.Lemmas.StatementNotions.Supercohomology.ProductNondegenerate
import Canon.Lemmas.StatementNotions.Supercohomology.ProductSemisimple
import Canon.Lemmas.StatementNotions.Supercohomology.ProductSimplex

/-!
# Completed products over super vector spaces

The product over super vector spaces of two simplices of the Morita 4-category, completed by the
summands of 1-morphisms, is a simplex.  It is nondegenerate over super vector spaces if both factors
are.

* `isMoritaSimplex_arrowSummands_over`: the simplex.
* `isNondegenerateOver_arrowSummands_over`: the Müger centre.
-/

universe u

open CategoryTheory HigherFusion TensorCat FurtherNotions.MugerFibre

namespace FurtherProofs.MultifusionClassification

open RelativeProduct

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type}
  {X V : CentralCat.{u, u} k ι (SuperVec k).1} (hX : IsMoritaSimplex X.toGrayCat)
  (hV : IsMoritaSimplex V.toGrayCat)

include hX hV

/-- The completed product of two simplices over super vector spaces is a simplex. -/
theorem isMoritaSimplex_arrowSummands_over :
    IsMoritaSimplex (arrowSummands.obj (over X V)).toGrayCat :=
  isMoritaSimplex_arrowFunctor_relativeProduct (D := restricted (𝟭 _) V) hX hV
    (isFiniteSemisimple_arrowSummands_over hX.isFiniteSemisimple hV.isFiniteSemisimple)

/-- The completed product is nondegenerate over super vector spaces if both factors are. -/
theorem isNondegenerateOver_arrowSummands_over (i : ι)
    (hX' : IsNondegenerateOver k (X.central.fn i)) (hV' : IsNondegenerateOver k (V.central.fn i)) :
    IsNondegenerateOver k ((arrowSummands.obj (over X V)).central.fn i) := by
  have h := isMoritaSimplex_arrowSummands_over hX hV
  exact isNondegenerateOver_of_isDenseEmbedding (isDenseEmbedding_arrowSummandsInclusion _) hX' hV'
    (isMultifusion_end (h.isFiniteSemisimple _ _) fun f => h.hasAdjoints f)

end FurtherProofs.MultifusionClassification
