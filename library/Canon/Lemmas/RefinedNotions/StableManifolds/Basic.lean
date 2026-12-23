/-
Stable and unstable manifolds of critical points of monopole Floer theory on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Basic

/-!
# Stable and unstable manifolds on the blow-up

The stable manifold of a class of critical points consists of the values at time zero of the
trajectories on `[0, ∞)` that tend to the class, and the unstable manifold of those of the
trajectories on `(-∞, 0]`.  They are immersed through the half-trajectories.  So their tangent
vectors are the velocities of the values at time zero of smooth families of half-trajectories.

## Main definitions

* `RefinedNotions.IsHalfTrajectory he u q I l a γ`: half-trajectories.
* `RefinedNotions.unstableManifold he u q a`, `RefinedNotions.stableManifold he u q a`: their values at
  time zero.
* `RefinedNotions.halfTangentSpace he u q I l a c`: the tangent spaces at `c`.
* `RefinedNotions.IsHalfSolution he u q γ I l v`: the solutions of the linearised equation on a
  half-line that decay modulo gauge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace RefinedNotions

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)

/-- The path `γ` is a trajectory at the times in `I`, and tends along `l` to a representative of the
class `a`. -/
def IsHalfTrajectory (I : Set ℝ) (l : Filter ℝ) (a : CriticalClass he u q) (γ : ℝ → BlownUp Y) :
    Prop :=
  IsTrajectoryOn he u (fun _ => q) I γ ∧ ∃ c, a.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c

/-- The *unstable manifold* of the class `a`: the values at time zero of the trajectories on
`(-∞, 0]` that tend to `a` at `-∞`. -/
def unstableManifold (a : CriticalClass he u q) : Set (BlownUp Y) :=
  {c | ∃ γ, IsHalfTrajectory he u q (Iic 0) atBot a γ ∧ γ 0 = c}

/-- The *stable manifold* of the class `a`: the values at time zero of the trajectories on `[0, ∞)`
that tend to `a` at `+∞`. -/
def stableManifold (a : CriticalClass he u q) : Set (BlownUp Y) :=
  {c | ∃ γ, IsHalfTrajectory he u q (Ici 0) atTop a γ ∧ γ 0 = c}

/-- The tangent space at `c` of the unstable manifold of `a`, for the times `(-∞, 0]` and the end
`-∞`, or of the stable manifold, for `[0, ∞)` and `+∞`.  It is spanned by the velocities of the
values at time zero of smooth families of half-trajectories, which converge together with their
derivatives in the parameter.  The parameter is not negative, as the manifold may have a
boundary. -/
def halfTangentSpace (I : Set ℝ) (l : Filter ℝ) (a : CriticalClass he u q) (c : BlownUp Y) :
    Submodule ℝ (Tangent Y) :=
  .span ℝ {h | ∃ Γ : ℝ → ℝ → BlownUp Y, IsSmoothPointFamily (fun x : Fin 2 → ℝ => Γ (x 0) (x 1)) ∧
    (∀ᶠ s in 𝓝[≥] 0, IsHalfTrajectory he u q I l a (Γ s)) ∧ Γ 0 0 = c ∧
    (∃ c₀ w, TendsToPoint e l (Γ 0) c₀ ∧ IsOrbitTangent he u c₀ w ∧
      TendsToTangent e l (fun t => tangentTimeDeriv (coordinates fun s => Γ s t) 0) w) ∧
    h = tangentTimeDeriv (coordinates fun s => Γ s 0) 0}

/-- The path `v` is tangent to the blow-up along `γ`, solves the linearised equation at the times in
`I`, and tends along `l` to a tangent of the gauge orbit of the limit. -/
structure IsHalfSolution (γ : ℝ → BlownUp Y) (I : Set ℝ) (l : Filter ℝ) (v : ℝ → Tangent Y) :
    Prop where
  isTangentAlong : IsTangentAlong e γ v
  linearisedFlow_eq_zero (t : ℝ) (ht : t ∈ I) : linearisedFlow he u q γ v t = 0
  exists_tendsToTangent :
    ∃ c w, TendsToPoint e l γ c ∧ IsOrbitTangent he u c w ∧ TendsToTangent e l v w

end RefinedNotions
