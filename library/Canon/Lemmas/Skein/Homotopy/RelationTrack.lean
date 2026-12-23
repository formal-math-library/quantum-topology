/-
Nearby closed curves through the same point have the same track.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FundamentalGroup.FreeLoopLocal
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Skein.Homotopy.TraceTrack

/-!
# Nearby closed curves through the same point have the same track

For a closed curve `d` of a space `X`, written as a curve `k : ℝ → X` of period one, the track of
`k` from a parameter `t` to `t + 1` is the class of the loop of `d` run once from the parameter
`t` (`Path.Homotopic.Quotient.track`).  This class is locally constant among the closed curves
through a fixed point: in a locally path-connected, semilocally simply connected space, every
closed curve `d` has an open neighbourhood in `C(Circle, X)` all of whose members which pass
through the same point as `d` at the parameter `t` have the same track from `t` to `t + 1` as
`d`.  Manifolds with corners are such spaces.

## Main results

* `FundamentalGroup.exists_isOpen_forall_track_eq`: the general statement.
* `Skein.Homotopy.exists_isOpen_forall_track_eq`: the statement for manifolds with corners.
-/

open Topology Set Path.Homotopic.Quotient

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- **Nearby closed curves through the same point have the same track.**  Let `d` be a closed
curve of a locally path-connected, semilocally simply connected space and `t` a parameter.  Then
`d` has an open neighbourhood in `C(Circle, X)` such that every member `κ` which passes through
the same point as `d` at the parameter `t` has the same track from `t` to `t + 1` as `d`, the
closed curves being written as curves `k` and `k'` of period one. -/
theorem exists_isOpen_forall_track_eq [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (d : C(Circle, X)) (t : ℝ) :
    ∃ N : Set C(Circle, X), IsOpen N ∧ d ∈ N ∧ ∀ κ ∈ N, ∀ k k' : C(ℝ, X),
      (∀ s, k s = κ (Circle.exp (2 * Real.pi * s))) →
      (∀ s, k' s = d (Circle.exp (2 * Real.pi * s))) →
      ∀ {x : X} (h₁ : k t = x) (h₂ : k (t + 1) = x) (h₃ : k' t = x) (h₄ : k' (t + 1) = x),
        track k t (t + 1) h₁ h₂ = track k' t (t + 1) h₃ h₄ := by
  obtain ⟨N, hN, hdN, hNh⟩ := exists_isOpen_forall_homotopic_of_eq hX d t
  refine ⟨N, hN, hdN, fun κ hκ k k' hk hk' x h₁ h₂ h₃ h₄ => ?_⟩
  -- the path of the line from `t` to `t + 1`
  let γ₀ : Path t (t + 1) :=
    ⟨⟨fun s : unitInterval => t + (s : ℝ), by fun_prop⟩, by simp, by simp⟩
  rw [← mk_push k h₁ h₂ γ₀, ← mk_push k' h₃ h₄ γ₀]
  exact Path.Homotopic.Quotient.eq.2 (hNh κ hκ _ _ (fun s => hk _) fun s => hk' _)

end FundamentalGroup

namespace Skein.Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Nearby closed curves of a manifold with corners through the same point have the same
track.**  Every closed curve `d` has an open neighbourhood in `C(Circle, M)` such that every
member `κ` which passes through the same point as `d` at the parameter `t` has the same track
from `t` to `t + 1` as `d`, the closed curves being written as curves `k` and `k'` of period
one. -/
theorem exists_isOpen_forall_track_eq (I : ModelWithCorners ℝ E H) (d : C(Circle, M)) (t : ℝ) :
    ∃ N : Set C(Circle, M), IsOpen N ∧ d ∈ N ∧ ∀ κ ∈ N, ∀ k k' : C(ℝ, M),
      (∀ s, k s = κ (Circle.exp (2 * Real.pi * s))) →
      (∀ s, k' s = d (Circle.exp (2 * Real.pi * s))) →
      ∀ {x : M} (h₁ : k t = x) (h₂ : k (t + 1) = x) (h₃ : k' t = x) (h₄ : k' (t + 1) = x),
        track k t (t + 1) h₁ h₂ = track k' t (t + 1) h₃ h₄ :=
  haveI := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  FundamentalGroup.exists_isOpen_forall_track_eq
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I M) d t

end Skein.Homotopy
