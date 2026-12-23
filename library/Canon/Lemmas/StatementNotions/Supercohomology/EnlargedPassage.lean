import Canon.Lemmas.StatementNotions.Supercohomology.Enlarged
import Canon.Lemmas.StatementNotions.Supercohomology.ProductMaps
import Canon.Lemmas.StatementNotions.Supercohomology.SummandMaps

/-!
# Passages of enlarged contexts

A passage of the second factor of a completed relative tensor product gives one of the product.

## Main definitions

* `StatementNotions.KappaPassage.enlarge`: the passage of the completed product.

## Main results

* `StatementNotions.KappaPassage.isMap_enlarge`: products of morphisms with the second factor keep it.
-/

open CategoryTheory HigherFusion TensorCat

noncomputable section

namespace StatementNotions.KappaPassage

open FurtherProofs.EmergentFermions (FermionLines)
open FurtherProofs.MultifusionClassification (enlarged)

variable {ι : Type} {V : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1} {F : FermionLines (SuperVec ℂ).1}
  {w : ℂ} (P : KappaPassage V F w)

/-- The passage of a completed product. -/
def enlarge (T : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1) : KappaPassage ((enlarged V).obj T) F w :=
  (P.product (X := T) (t := 𝟭 _)).summands

/-- Products of morphisms with the second factor keep the passage. -/
theorem isMap_enlarge {T T' : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1} (Φ : T ⟶ T') :
    (P.enlarge T).IsMap 0 (P.enlarge T') ((enlarged V).map Φ) :=
  isMap_summands_map (IsMap.product (.id P) _ _)

end StatementNotions.KappaPassage
