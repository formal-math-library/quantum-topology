import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage
import Canon.Other.Proofs.Lemmas.Topology.CircleLift
import Mathlib.Topology.TietzeExtension

/-!
# Classes with a lift on the edge of a side

In a simply connected space a class of a side that vanishes on its edge is zero: a lift on the edge
extends it to a map of the whole space to the circle, which has a lift.

## Main results

* `Canon.Sutured.HasLiftOn.side_of_edge`
-/

noncomputable section

open Set

namespace Canon.Sutured

/-- In a simply connected space a map to the circle on the side `0 ≤ h` with a lift on `h = 0` has
a lift on the side. -/
theorem HasLiftOn.side_of_edge {N : Type*} [TopologicalSpace N] [NormalSpace N]
    [SimplyConnectedSpace N] [LocallyPathConnectedSpace N] {h : N → ℝ} (hh : Continuous h)
    {g : N → Circle} (hg : ContinuousOn g {x | 0 ≤ h x}) (hl : HasLiftOn g {x | h x = 0}) :
    HasLiftOn g {x | 0 ≤ h x} := by
  classical
  obtain ⟨θ, hθ, hθg⟩ := hl
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (isClosed_eq hh continuous_const)
    ⟨fun x : {x | h x = 0} => θ x, continuousOn_iff_continuous_domRestrict.1 hθ⟩
  have hFθ : ∀ x, h x = 0 → F x = θ x := fun x hx =>
    congrArg (fun f : C({x | h x = 0}, ℝ) => f ⟨x, hx⟩) hF
  let G : N → Circle := fun x => if 0 ≤ h x then g x else Circle.exp (F x)
  have hG : Continuous G := by
    refine continuous_if (fun x hx => ?_)
      ?_ ((Circle.exp.continuous.comp F.continuous).continuousOn)
    · have hx0 : h x = 0 := (frontier_le_subset_eq continuous_const hh hx).symm
      rw [← hθg x hx0, hFθ x hx0]
    · rwa [(isClosed_le continuous_const hh).closure_eq]
  have : Nonempty N := inferInstance
  obtain ⟨L, hL, hLG⟩ := exists_circleExp_lift hG this.some
  exact ⟨fun x => 2 * Real.pi * L x, (continuous_const.mul hL).continuousOn,
    fun x hx => (hLG x).trans (if_pos hx)⟩

end Canon.Sutured

end
