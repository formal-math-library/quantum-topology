/-
Surgery on a zero framed knot of the sphere.
-/
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Manifold3.SurgeryTubeChange

/-!
# Surgery on a zero framed knot of the sphere
-/

open scoped Manifold ContDiff
open Metric

namespace Manifold3

/-- The zero-framed tubes that preserve orientation give the same oriented surgeries on a link of
the 3-sphere. -/
theorem IsOrientedDehnSurgery.of_isZeroFramed_sphere {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T T' : Knot.Tube L}
    {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM)
    (hT : T.IsZeroFramed) (hT' : T'.IsZeroFramed)
    (hT'o : T'.PreservesOrientation (Manifold.sphereOrientation 3)) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' p q oM := by
  obtain ⟨Ξ, hΞo, hΞ⟩ := T'.exists_diffeomorph_of_sphereLinkingNumber_eq T hT'o h.2.1 fun i => by
    rw [(T.abelianization_parallel_eq_one_iff i (T.parallelLoop i) fun _ => rfl).1 (hT i),
      (T'.abelianization_parallel_eq_one_iff i (T'.parallelLoop i) fun _ => rfl).1 (hT' i)]
  exact h.of_eqOn_closedBall hT'o Ξ hΞo hΞ

end Manifold3
