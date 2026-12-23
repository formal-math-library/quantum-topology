/-
The loop condition of the proofs is incompressibility up to homotopy.
-/
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Topology.DiscCone
import Canon.Published3.Topology.HomotopyIncompressible

/-!
# The homotopy form of incompressibility, in the proofs and officially

The proofs ask that the boundary loop of every compressing disc extends to a continuous map of
the disc into the surface; the official notion asks that the boundary curve, a subset of the
surface, is a contractible curve there.

## Main result

* `Published3.Links.isLoopContractible_iff`: the two conditions agree, for every subset of every
  topological space.
-/

namespace Published3.Links

open Metric Topology

/-- **The loop condition of the proofs is incompressibility up to homotopy.** -/
theorem isLoopContractible_iff {M : Type*} [TopologicalSpace M] (S : Set M) :
    Manifold3.IsLoopContractible S ↔ IsHomotopyIncompressible S := by
  refine forall₃_congr fun d hd hS => ?_
  have hm (u : Circle) : d (Circle.toClosedBall u) ∈ S := by
    rw [← Set.mem_preimage, hS]
    exact u.norm_coe
  let δ : C(Circle, S) := ⟨fun u => ⟨_, hm u⟩,
    (hd.continuous.comp Circle.toClosedBall.continuous).subtype_mk _⟩
  have hδ : IsEmbedding δ := (hd.comp Circle.isEmbedding_toClosedBall).codRestrict _ _
  have hr : Set.range δ =
      Subtype.val ⁻¹' (d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) := by
    rw [← Circle.range_toClosedBall]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, hx⟩
      exact ⟨u, Subtype.ext hx⟩
  rw [← hr]
  have h1 : Surface.IsContractibleCurve (Set.range δ) ↔ δ.Nullhomotopic :=
    ⟨fun h => ((Surface.isContractibleCurve_iff_forall_parametrisation _).1 h).2 δ hδ rfl,
      fun h => ⟨δ, hδ, rfl, h⟩⟩
  rw [h1, Circle.nullhomotopic_iff_exists_extension_closedBall]
  constructor
  · rintro ⟨g, hg, hgS, hgd⟩
    exact ⟨⟨fun z => ⟨g z, hgS ⟨z, rfl⟩⟩, hg.subtype_mk _⟩,
      fun u => Subtype.ext (hgd _ u.norm_coe)⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun z => g z, continuous_subtype_val.comp g.continuous, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact (g z).2
    · obtain ⟨u, rfl⟩ : z ∈ Set.range Circle.toClosedBall := by
        rw [Circle.range_toClosedBall]
        exact hz
      exact congrArg Subtype.val (hg u)

end Published3.Links
