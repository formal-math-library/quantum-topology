/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.Reduction

/-!
# The restrictions to the circles in the full presentation

In the presentation with a base point inside the surface and one on every boundary circle, a flat
connection is restricted to the circles of one kind by keeping their holonomies and the gauge
transformations at their base points.  The reduction of
`Canon.Lemmas.QuantisationTheory.SurfacePresentation.Reduction` carries these restrictions to
`SurfaceConnection.outMap` and, up to a natural transformation, to `SurfaceConnection.inMap`.

## Main results

* `BasedConnection.outMap_reduce`: the outgoing circles.
* `BasedConnection.exists_inMap_reduce`: the incoming circles.
-/

namespace QuantisationTheory.SurfacePresentation.BasedConnection

open KTheory KTheory.ConjugationTwisting

variable {G : Type*} [Group G] [TopologicalSpace G] {g p m : ℕ}

/-- **The restriction to the outgoing circles.**  After the reduction `SurfaceConnection.outMap`
keeps exactly the holonomies of the outgoing circles at their base points. -/
theorem outMap_reduce [IsTopologicalGroup G] (x : BasedConnection G g p m) :
    (SurfaceConnection.outMap G g p m).1 (reduce x) = fun i => Conjugation.mk (x.outHolonomy i) :=
  funext fun i => by
    rw [← outHolonomy_reduce]
    induction i using Fin.cases with
    | zero => rfl
    | succ k => rfl

/-- **The restriction to the incoming circles.**  A flat connection with a base point inside the
surface and one on every circle restricts to the incoming circles by keeping their holonomies and
the gauge transformations `u.2.1` at their base points.  The reduction followed by
`SurfaceConnection.inMap` is isomorphic to this restriction: the parallel transports `z x` from the
base point of the reduced connection to the incoming circles carry the one to the other, naturally
in the gauge transformations. -/
theorem exists_inMap_reduce :
    ∃ z : BasedConnection G g p m → Fin p → G,
      (∀ (u : G × (Fin p → G) × (Fin (m + 1) → G)) (x : BasedConnection G g p m),
        z (u • x) = SurfaceConnection.inHom G p m u.2.2 * z x * u.2.1⁻¹) ∧
      ∀ x : BasedConnection G g p m, ((SurfaceConnection.inMap G g p m).1 (reduce x)).out =
        z x • fun j => Conjugation.mk (x.inHolonomy j) := by
  refine ⟨fun x j => (x.outPath 0)⁻¹ * x.inPath j, fun u x => funext fun j => ?_,
    fun x => funext fun j => ?_⟩
  · change (u.1 * x.outPath 0 * (u.2.2 0)⁻¹)⁻¹ * (u.1 * x.inPath j * (u.2.1 j)⁻¹) =
      u.2.2 0 * ((x.outPath 0)⁻¹ * x.inPath j) * (u.2.1 j)⁻¹
    group
  · exact congrArg Conjugation.mk (transport_in_reduce x j)

end QuantisationTheory.SurfacePresentation.BasedConnection
