/-
Trajectories out of boundary stable and into boundary unstable classes are reducible.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Dimension
import Canon.MonopoleFloer.Count

/-!
# Trajectories with an end on the boundary

The normal to the boundary of the blow-up is a stable direction at a boundary stable class and an
unstable one at a boundary unstable class.  So no irreducible trajectory leads out of a boundary
stable class, and none into a boundary unstable one.

## Main results

* `MonopoleFloer.radius_eq_zero_of_isTrajectory`: such trajectories are reducible.
* `MonopoleFloer.rigidTrajectories_eq_rigidReducibleTrajectories`,
  `MonopoleFloer.cutTrajectories_eq_cutReducibleTrajectories`: the sets of trajectories that are
  counted.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q}
  (h : a ∈ stableClasses he u q ∨ b ∈ unstableClasses he u q)

include hu hu0 hq h

/-- **Trajectories out of a boundary stable or into a boundary unstable class are reducible.** -/
theorem radius_eq_zero_of_isTrajectory {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
    (t : ℝ) : (γ t).radius = 0 := by
  have hc := (contDiff_rate_path hu hu0 hq hγ.1).continuous
  have hr (t : ℝ) : HasDerivAt (fun s => (γ s).radius) (-rate he u q (γ t) * (γ t).radius) t := by
    have h1 := congrArg (fun v : Tangent Y => v.2.1) (hγ.2.2.1 t)
    have h2 := (hγ.1.2.differentiable (by simp) t).hasDerivAt
    exact h2.congr_deriv (h1.trans (neg_mul _ _).symm)
  rcases h with ha | hb
  · obtain ⟨L, hL, hl⟩ := (exists_tendsto_rate hu hu0 hq hγ.2.1 hγ.2.2.2.1).1 ha
    obtain ⟨c, hc', hl'⟩ := hγ.2.2.2.1
    exact radial_eq_zero_of_tendsto_atBot hc hl hL hr
      (((mem_stableClasses_iff hu hu0 hq hc').1 ha).1 ▸ hl'.2.1) t
  · obtain ⟨L, hL, hl⟩ := (exists_tendsto_rate hu hu0 hq hγ.2.1 hγ.2.2.2.2).2 hb
    obtain ⟨c, hc', hl'⟩ := hγ.2.2.2.2
    exact radial_eq_zero_of_tendsto_atTop hc hl hL hr
      (((mem_unstableClasses_iff hu hu0 hq hc').1 hb).1 ▸ hl'.2.1) t

/-- **The rigid trajectories** out of a boundary stable or into a boundary unstable class are the
rigid reducible ones. -/
theorem rigidTrajectories_eq_rigidReducibleTrajectories :
    rigidTrajectories he u q a b = rigidReducibleTrajectories he u q a b :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun hγ => and_congr_right fun _ => by
    have h0 := radius_eq_zero_of_isTrajectory hu hu0 hq h hγ
    rw [hasDimension_iff_hasReducibleDimension hu hu0 hq hγ h0 h, and_iff_right h0]

/-- **The trajectories on which a section vanishes** out of a boundary stable or into a boundary
unstable class are the reducible ones. -/
theorem cutTrajectories_eq_cutReducibleTrajectories (σ : BlownUp Y → ℂ) :
    cutTrajectories he u q σ a b = cutReducibleTrajectories he u q σ a b :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun hγ => by
    have h0 := radius_eq_zero_of_isTrajectory hu hu0 hq h hγ
    rw [hasDimension_iff_hasReducibleDimension hu hu0 hq hγ h0 h, and_iff_right h0]

end MonopoleFloer
