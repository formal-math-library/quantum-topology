/-
The directions of fields which correspond under an identification of framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.SeibergWitten.Direction

/-!
# Directions and identifications

An identification of open sets of two framed three-manifolds keeps the directions of corresponding
fields.

## Main result

* `SeibergWitten.Cylinder.direction_eq_of_identification`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I' x}
  {j : OpenPartialHomeomorph N M}

/-- Fields which correspond under the identification have the same direction. -/
theorem direction_eq_of_identification {he : IsLocalFrameOn I E ∞ e univ}
    {he' : IsLocalFrameOn I' E ∞ e' univ} (hj : IsFrameIdentification e' e j)
    {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I' x} {x : N}
    (hx : x ∈ j.source) (hu : mfderiv I' I j x (u' x) = u (j x)) :
    direction he' u' x = direction he u (j x) := by
  have h : ∀ k, he'.coeff k x (u' x) = he.coeff k (j x) (u (j x)) := fun k => by
    rw [← hu, hj.coeff_mfderiv hx]
  simp only [direction, h]

end SeibergWitten.Cylinder
