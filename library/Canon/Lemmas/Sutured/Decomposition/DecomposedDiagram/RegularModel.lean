/-
Smoothness and regularity of a cut model.
-/
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.Pieces
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Regular cut models

A cut model is regular when its functions and its profile are smooth, the height has positive
derivative along the field and the function on the pieces has no critical point near the ends;
then the model is bounded by a regular level.

## Main definitions

* `Sutured.BalancedDiagram.IsRegularCutModel`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The data of a cut model are smooth, its height increases along the field with positive
derivative, below at the lower zeros and above at the upper ones, and the function on the pieces
is constant along the field and regular where it is small. -/
structure IsRegularCutModel (S : DecomposingSurface γ) (R H : M → ℝ) (δ : ℝ) (b : ℝ → ℝ) :
    Prop where
  /-- The function on the pieces is smooth. -/
  contMDiffOn_piece : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ R ((𝓡∂ 3).interior M \ S.carrier)
  /-- The height is smooth. -/
  contMDiffOn_height : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H
    {x | x ∈ (𝓡∂ 3).interior M \ S.carrier ∧ δ / 2 < R x}
  /-- The profile is smooth. -/
  contDiff_profile : ContDiff ℝ ∞ b
  /-- It rises above the band with positive derivative. -/
  deriv_profile_pos : ∀ h, 1 / 2 < h → 0 < deriv b h
  /-- It falls below the band with negative derivative. -/
  deriv_profile_neg : ∀ h, h < -(1 / 2) → deriv b h < 0
  /-- The height increases along the field. -/
  mfderiv_height_pos : ∀ x ∈ (𝓡∂ 3).interior M \ S.carrier, δ / 2 < R x → D.field x ≠ 0 →
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x (D.field x))
  /-- The function on the pieces is constant along the field. -/
  mfderiv_piece_field : ∀ x ∈ (𝓡∂ 3).interior M \ S.carrier,
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) R x (D.field x)) = 0
  /-- It is regular near the ends. -/
  mfderiv_piece_ne_zero : ∀ x ∈ (𝓡∂ 3).interior M \ S.carrier, R x ≤ 1 / 2 →
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) R x ≠ 0
  /-- The lower zeros are below the middle. -/
  lowerZero_neg : ∀ i, H (D.lowerZero i) < 0
  /-- The upper zeros are above the middle. -/
  upperZero_pos : ∀ j, 0 < H (D.upperZero j)

end Sutured.BalancedDiagram
