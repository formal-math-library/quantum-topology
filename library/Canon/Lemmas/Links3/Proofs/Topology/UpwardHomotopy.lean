/-
The upward homotopy in a mapping torus is the suspension flow on the fibre.
-/
import Canon.Lemmas.Hyperbolic.FibreMonodromy
import Canon.Published3.Topology.SuspensionFlow

/-!
# The upward homotopy in a mapping torus

The proofs on hyperbolic mapping tori move the fibre once around the circle, by the homotopy
`Hyperbolic.upwardHomotopy`.  It is the official suspension flow, from the time `0` to the time `1`,
on the fibre.

## Main results

* `Published3.Links.UpwardHomotopy.upwardHomotopy_apply`: the homotopy is the flow.
-/

namespace Published3.Links.UpwardHomotopy

universe u

variable {S : Type u} [TopologicalSpace S]

/-- **The upward homotopy is the suspension flow.** It starts at the point `φ x` of the fibre over
the base point of the circle, and at the time `t` it is where the flow carries this point in the
time `t`. -/
theorem upwardHomotopy_apply (φ : S ≃ₜ S) (t : unitInterval) (x : S) :
    Hyperbolic.upwardHomotopy φ (t, x) =
      MappingTorus.suspensionFlow φ t (MappingTorusB.mk φ (φ x, 0)) :=
  congrArg (fun r => MappingTorusB.mk φ (φ x, r)) (zero_add (t : ℝ)).symm

end Published3.Links.UpwardHomotopy
