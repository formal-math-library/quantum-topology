import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage.ProductSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.StepSheet
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The sheets of the recursion

The recursion cuts along good sheets: step sheets that are normal, on pieces with a suture, and
product sheets. A product
sheet is a disc that crosses the sutures twice or an annulus off the sutures from `R₊` to `R₋` with
essential boundary circles, of a class that is not zero. The recursion stops at a filled sphere and
at an annulus both boundary circles of which are parallel to filled sutures.

## Main definitions

* `Canon.Sutured.IsExcepted`
* `Canon.Sutured.IsGoodSheet`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Where the recursion stops: there is no filling with classes outside. -/
def IsExcepted (P : Piece N) : Prop :=
  P.HasFilledSphere ∨ ∃ φ, IsProductAnnulus P φ ∧ ∀ x ∈ P.rim φ, P.IsParallelToFilled φ x

/-- A sheet along which the recursion cuts: it meets the edge with normal rims in bands, and is a
normal step sheet of a piece with a suture, or a product sheet. -/
def IsGoodSheet (P : Piece N) (φ : N → ℂ) : Prop :=
  P.IsSheet φ ∧ P.MeetsEdge φ ∧ P.HasNormalRim φ ∧ P.HasBandRim φ ∧
    ((P.IsStepSheet φ ∧ P.IsNormal φ ∧ P.sutures.Nonempty) ∨ IsProductSheet P φ)

end Canon.Sutured

end
