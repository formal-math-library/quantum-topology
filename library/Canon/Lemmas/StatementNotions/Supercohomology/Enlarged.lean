import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Along
import Canon.Lemmas.StatementNotions.Supercohomology.Summands

/-!
# Completed relative tensor products

## Main definitions

* `enlarged V`: the completed products with `V` over super vector spaces, as a functor.
-/

universe u

open CategoryTheory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open RelativeProduct

variable {k : Type u} [Field k] [IsAlgClosed k] {ι : Type}

/-- The products with `V` over super vector spaces, completed by summands. -/
noncomputable def enlarged (V : CentralCat.{u, u} k ι (SuperVec k).1) :
    CentralCat.{u, u} k ι (SuperVec k).1 ⥤ CentralCat.{u, u} k ι (SuperVec k).1 where
  obj T := summands.obj (over T V)
  map Φ := summands.map (overMap Φ (𝟙 V))
  map_id T := (congrArg summands.map (overMap_id T V)).trans (summands.map_id _)
  map_comp Φ Ψ := by
    rw [← summands.map_comp, ← overMap_comp, Category.comp_id]

end FurtherProofs.MultifusionClassification
