/-
The shear parameters of the developed annulus.
-/
import Canon.Lemmas.Teichmuller.IdealAnnulus
import Canon.Lemmas.Teichmuller.SimplyConnectedExamples
import Canon.Teichmuller.Shear

/-!
# The shear parameters of the developed annulus

The development `Teichmuller.annulusDev ℓ β` of the strip of triangles over the annulus cut into
two ideal triangles, the universal covering space of the annulus, is, for `ℓ > 0`, a hyperbolic
structure with shear parameters
(`Teichmuller.IsShearCoordinates`), and every pair of positive numbers is the pair of the shear
parameters along the two interior edges for one of these structures.

## Main statements

* `Teichmuller.isShearCoordinates_annulusDev`: the shear parameters.
* `Teichmuller.exists_isShearCoordinates_annulusDev`: the structures fill the plane of the shear
  parameters.
-/

namespace Teichmuller

/-- For `ℓ > 0` the hyperbolic structure of the annulus given by the development of the strip
has the shear parameters `L (1 + B) ^ 2 / (B (L - 1) ^ 2)` along the diagonal and
`B (L - 1) ^ 2 / (L + B) ^ 2` along the other interior edge, where `L = exp ℓ` and `B = exp β`,
and `1` along the two boundary edges. -/
theorem isShearCoordinates_annulusDev {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) :
    IsShearCoordinates annulusTriangulation annulusProj (annulusDev ℓ β)
      ![Real.exp ℓ * (1 + Real.exp β) ^ 2 / (Real.exp β * (Real.exp ℓ - 1) ^ 2),
        Real.exp β * (Real.exp ℓ - 1) ^ 2 / (Real.exp ℓ + Real.exp β) ^ 2, 1, 1] :=
  ⟨⟨inferInstance, (isDevelopment_annulusDev hℓ β).1, surjective_annulusProj⟩,
    ⟨(isDevelopment_annulusDev hℓ β).2.1, (isDevelopment_annulusDev hℓ β).2.2.1⟩,
    annulusShear_pos hℓ β, annulusShear_of_isBoundaryEdge ℓ β, developedFaces_annulusDev hℓ β⟩

/-- The structures of the annulus given by the developments of the strip fill the plane of the
shear parameters: for all positive numbers `a` and `b` there are parameters `ℓ > 0` and `β`
such that the shear parameters are `a ^ 2` along the diagonal and `b ^ 2` along the other
interior edge.  The parameter `ℓ` is then given by
`exp (ℓ / 2) + exp (-ℓ / 2) = a b + a⁻¹ b + a⁻¹ b⁻¹`. -/
theorem exists_isShearCoordinates_annulusDev {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ℓ β : ℝ, 0 < ℓ ∧
      Real.exp (ℓ / 2) + Real.exp (-(ℓ / 2)) = a * b + a⁻¹ * b + a⁻¹ * b⁻¹ ∧
      IsShearCoordinates annulusTriangulation annulusProj (annulusDev ℓ β)
        ![a ^ 2, b ^ 2, 1, 1] := by
  obtain ⟨ℓ, β, hℓ, hv, hx⟩ := exists_annulusShear_eq ha hb
  exact ⟨ℓ, β, hℓ, hv, hx ▸ isShearCoordinates_annulusDev hℓ β⟩

end Teichmuller
