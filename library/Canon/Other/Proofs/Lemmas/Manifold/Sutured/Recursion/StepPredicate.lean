import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage.ProductSheet
import Canon.Other.Proofs.Manifold.EulerCharacteristic

/-!
# What the recursion asks of its sheets

The recursion along the stages of a piece uses two properties: of pieces, where it stops, and of
sheets, along which it cuts. It asks that sheets exist where there is a class off the filled
sutures, that their children are taut and have sutures, and that product sheets and swaps of
sheets in the interior have the property again.

Original definition: the hypotheses of one induction of a genus bound argument.

## Main definitions

* `Canon.Sutured.IsStepPredicate`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- At the stages of `P₀` a piece off `Sphere` with a class off the filled sutures has a `Good`
sheet of a class that is not zero, and good sheets meet the edge in normal rims in bands, cut into
taut pieces with sutures, include the product sheets with rims in bands and are closed under
swaps in the interior; off `Sphere` no product annulus has both rims parallel to filled sutures. -/
structure IsStepPredicate (Sphere : Piece N → Prop) (Good : Piece N → (N → ℂ) → Prop)
    (P₀ : Piece N) : Prop where
  exists_good : ∀ P, IsStage P₀ P → P.IsTaut → IsConnected P.edge → P.filled.Nonempty →
    HasClassOffFilled P → ¬ Sphere P → ∃ φ, Good P φ ∧ ¬ IsNullSheet P φ
  isSheet : ∀ P φ, IsStage P₀ P → Good P φ →
    P.IsSheet φ ∧ P.MeetsEdge φ ∧ P.HasNormalRim φ ∧ P.HasBandRim φ
  not_parallel : ∀ P φ, IsStage P₀ P → P.IsTaut → ¬ Sphere P → IsProductAnnulus P φ →
    ¬ ∀ x ∈ P.rim φ, P.IsParallelToFilled φ x
  isTaut_child : ∀ P φ, IsStage P₀ P → Good P φ → ∀ P', P.IsChild φ P' → P'.IsTaut
  sutures_child : ∀ P φ, IsStage P₀ P → Good P φ → ∀ P', P.IsChild φ P' → P'.sutures.Nonempty
  product : ∀ P φ, IsStage P₀ P → P.IsTaut → IsConnected P.edge → IsProductSheet P φ →
    P.HasBandRim φ → Good P φ
  swap : ∀ P φ φ', IsStage P₀ P → Good P φ → P.IsSheet φ' → P.MeetsEdge φ' →
    EqOn φ' φ P.edge →
    (∃ θ : N → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) →
    (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
    eulerCharacteristic (P.sheet φ) ≤ eulerCharacteristic (P.sheet φ') → Good P φ'

end Canon.Sutured

end
