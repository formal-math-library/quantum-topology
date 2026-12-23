/-
The glued space of a zero surgery is the Dehn surgery along the parallel.
-/
import Canon.Lemmas.Knot.Solvable.CapSurgery

/-!
# The glued space of a zero surgery

## Main results

* `FarTopology.CG.isDehnSurgeryVia_zeroSurgerySpace`
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace FarTopology.CG

open Knot Manifold3
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L}

/-- The glued space is the surgery along the parallel. -/
theorem isDehnSurgeryVia_zeroSurgerySpace :
    IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) T.toSurgery (fun _ => T.newTorus) := by
  refine ⟨fun _ u => T.framingTorus (u, 1), fun i u => ?_, ?_⟩
  · rw [Subsingleton.elim i 0]
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
    rw [T.framingTorus_exp, tubeCurve_exp]
    simp
  · have h := isDehnFillingGluing_gluedSpace_of_unique (ι := Fin 1) T.isClosedEmbedding_framingTorus
    rwa [show (fun _ : Fin 1 => range T.framingTorus) =
      fun i => Subtype.val ⁻¹' T.boundaryTorus i from funext fun i => by
        rw [Subsingleton.elim i 0, T.range_framingTorus]] at h

end FarTopology.CG
