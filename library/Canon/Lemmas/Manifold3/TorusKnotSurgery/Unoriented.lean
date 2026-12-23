/-
Oriented surgeries on links in the 3-sphere as Dehn surgeries.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery

/-!
# The surgery beneath an oriented surgery

## Main results

* `Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery`: the result of an oriented
  surgery on a link in the 3-sphere is the result of the surgery with the same tubes and slopes
  as a topological space.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Manifold3.TorusKnotSurgery

open Knot

variable {p q : ℤ} {hpq : Int.gcd p q = 1}

/-- An oriented surgery on the 3-sphere is a Dehn surgery of topological spaces. -/
theorem isDehnSurgery_of_isOrientedDehnSurgery {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
    {a b : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T a b oM) :
    IsDehnSurgery T a b M := by
  obtain ⟨hM, -, e, g, r, s, he, -, -, hgs, hgo, hcov, hdet, hglue⟩ := h
  exact SurgeryData.isDehnSurgery he.isEmbedding hgs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)) hcov hdet hglue

end Manifold3.TorusKnotSurgery
