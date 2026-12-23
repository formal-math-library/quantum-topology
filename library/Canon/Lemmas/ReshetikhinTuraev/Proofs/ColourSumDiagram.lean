/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ReshetikhinTuraev.Proofs.LinkDiagramValue
import Canon.ReshetikhinTuraev.ColourSum

/-!
# Colour sums of framed links and diagrams

The sum over the colourings of a framed link, weighted by the dimensions of the colours, is defined
through closed braids.  It is the sum of the weighted values of every diagram of the link under the
Reshetikhin–Turaev functor.

## Main results

* `ReshetikhinTuraev.isColourSum_iff_eq_colourEvaluation`: the colour sum read from a diagram.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory CategoryTheory.Limits TensorCat HandleCalculus
open Canon.SlicedTangle (NoCoupon)
open Published3.Links (CouponName slicedTangleEquiv)
open scoped Manifold ContDiff

/-- A link diagram has no coupons. -/
local instance {κ : Type*} : IsEmpty (CouponName (NoCoupon κ)) := ⟨fun k => k.2.2.elim⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- In the colour sum every component has the colour `∑ j, (dim V j) • V j`. -/
theorem isColourSum_iff_isValue {J : Type*} [Fintype J] (V : J → C) [HasBiproduct V] (z : k) :
    IsColourSum k θ V L z ↔
      Published2.LinkCombination.IsValue k θ V L (fun _ j => ribbonScalarDim k θ (V j)) z := by
  refine and_congr_right fun _ => exists_congr fun n => exists_congr fun w => exists_congr fun e =>
    and_congr_right fun h => Eq.congr_right (Finset.sum_congr rfl fun col _ => congrArg (· * _) ?_)
  exact (Fintype.prod_equiv (.ofBijective e h.bijective) _ _ fun _ => rfl).symm

/-- **The colour sum of a framed link** is read from every diagram of the link with all components
reversed: it is the sum, over all maps from the components to the family `V`, of the product of the
dimensions times the value of the diagram so coloured under the Reshetikhin–Turaev functor. -/
theorem isColourSum_iff_eq_colourEvaluation {G : Canon.SpatialFramedLink}
    {a : Fin m ≃ Fin G.numComponents}
    {T : Canon.SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []}
    (hθ : IsRibbon θ) (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hG : SpatialModel L G a)
    (hT : @Canon.SlicedTangle.IsNumberedDiagram (G.reverseComponents fun _ => true) T)
    {J : Type*} [Fintype J] (V : J → C) [HasBiproduct V] (z : k) :
    IsColourSum k θ V L z ↔
      z = endScalar k ((slicedTangleEquiv T).colourEvaluation θ V
        fun _ j => ribbonScalarDim k θ (V j)) :=
  (isColourSum_iff_isValue V z).trans (isValue_iff_eq_colourEvaluation hθ h1 hG hT V _ z)

end ReshetikhinTuraev
