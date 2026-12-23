/-
Paths which follow the gradients of monopole Floer theory while the metric moves.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineSlope
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Slab

/-!
# Flows on moving cylinders

A monopole on a moving cylinder in temporal gauge is a path of pairs on the slices.  It moves
against the gradients, up to a term which comes from the motion of the frames.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.IsLineFlow`: such paths.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsLineFlow.isFlowOn`: while the frames rest they are
  trajectories.
-/

open scoped ContDiff Manifold Topology
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- At the times in `I` the path `z` of pairs on the slices of the moving cylinder moves against the
gradients, perturbed by `p`, up to the term which comes from the motion. -/
def IsLineFlow (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (I : Set ℝ)
    (z : ℝ → MonopoleFloer.Field Y) : Prop :=
  IsSmoothFamily z ∧ ∀ t ∈ I, timeDeriv 1 (fun r => P.transfer r t (z r)) t =
    (0, fun y => rateTerm (P.rate t y) * (z t).2 y) - P.slope t (z t) (p t (z t))

omit [ConnectedSpace Y] in
/-- While the frames rest, they have no rate. -/
theorem rate_comp_eq_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : DataPath Y V} {σ : ℝ → V} {hσ : ContDiff ℝ ∞ σ} {t : ℝ} {s : V}
    (h : σ =ᶠ[𝓝 t] fun _ => s) : (P.comp hσ).rate t = 0 := by
  ext y i j
  exact (h.fun_comp fun s => frameMatrix ((P.comp hσ).isLocalFrameOn t) (P.frame s) y i
    j).deriv_eq.trans (deriv_const ..)

namespace IsLineFlow

variable {P} {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {I J : Set ℝ}
  {z : ℝ → MonopoleFloer.Field Y}

theorem mono (h : P.IsLineFlow p I z) (hJ : J ⊆ I) : P.IsLineFlow p J z :=
  ⟨h.1, fun t ht => h.2 t (hJ ht)⟩

/-- **While the frames rest** the path is a trajectory. -/
theorem isFlowOn {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V}
    {σ : ℝ → V} {hσ : ContDiff ℝ ∞ σ} (h : (P.comp hσ).IsLineFlow p I z) {s : V}
    (hs : ∀ t ∈ I, σ =ᶠ[𝓝 t] fun _ => s) :
    IsFlowOn (P.isLocalFrameOn s) (P.datum s).field p I z := by
  refine ⟨h.1, fun t ht => ?_⟩
  have h1 := h.2 t ht
  have h2 : (P.comp hσ).rate t = 0 := rate_comp_eq_zero (hs t ht)
  have h3 : timeDeriv 1 (fun r => (P.comp hσ).transfer r t (z r)) t = timeDeriv 1 z t := by
    have h3 : (fun r => (P.comp hσ).transfer r t (z r)) =ᶠ[𝓝 t] z := by
      filter_upwards [hs t ht] with r hr
      show P.transfer (σ r) (σ t) (z r) = z r
      rw [hr, (hs t ht).eq_of_nhds, transfer_self]
    rw [timeDeriv_one, timeDeriv_one]
    exact Prod.ext (funext fun y => (h3.fun_comp fun x => x.1 y).deriv_eq)
      (funext fun y => (h3.fun_comp fun x => x.2 y).deriv_eq)
  have h4 : σ t = s := (hs t ht).eq_of_nhds
  subst h4
  simp only [h2, Pi.zero_apply, map_zero, zero_mul] at h1
  exact h3.symm.trans (h1.trans (zero_sub _))

end IsLineFlow

end FurtherProofs.MonopoleKnot.DataPath
