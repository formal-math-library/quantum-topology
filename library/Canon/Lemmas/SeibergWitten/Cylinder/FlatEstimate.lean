/-
Flat regions of a framed manifold.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PrincipalEstimate

/-!
# Flat regions of a framed manifold

A flat region of a framed three-manifold is an open set on which the frame has no structure
functions and the direction is that of the first field, as on a cylindrical end `T² × [0, ∞)`.

## Main definitions

* `SeibergWitten.Cylinder.IsFlatRegion`: a flat region.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

/-- An open set on which the frame has no structure functions and the direction of the field `u`
is that of the first field of the frame. -/
structure IsFlatRegion (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (U : Set M) : Prop where
  isOpen : IsOpen U
  structureFunction_eq : ∀ x ∈ U, ∀ i j k, structureFunction he i j k x = 0
  direction_eq : ∀ x ∈ U, direction he u x = Pi.single 0 1

/-- A flat region has no divergence. -/
theorem IsFlatRegion.frameDivergence_eq (hU : IsFlatRegion he u U) {x : M} (hx : x ∈ U)
    (i : Fin 3) : frameDivergence he i x = 0 := by
  simp [frameDivergence, hU.structureFunction_eq x hx]

end SeibergWitten.Cylinder
