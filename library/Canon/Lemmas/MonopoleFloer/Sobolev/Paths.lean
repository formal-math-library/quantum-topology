/-
Paths of Sobolev class on the blow-up that move against the gradient.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Basic
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.MonopoleFloer.Signs.GaugeDirectionZero

/-!
# Trajectories of Sobolev class

In the source the configurations are of class `L²_k` and the gauge transformations of class
`L²_{k+1}`.  The trajectories are paths of gauge classes that move against the gradient.  Here the
points of the completions are given by Cauchy sequences of smooth configurations, uniformly on
bounded sets of times.

## Main definitions

* `MonopoleFloer.IsSobolevTrajectory he u q k c ξ`: the paths.
* `MonopoleFloer.IsSobolevEquivalent he u k c γ`: a smooth path in the same gauge classes.
* `MonopoleFloer.IsSobolevAsymptoticTo he u k l c x`: the limits at the ends, modulo gauge.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FarTopology.InstantonClosed (jetNorm)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The velocity of the path `γ`, up to the gauge direction of the functions `ξ t`, minus that of a
trajectory. -/
def velocityDefect (γ : ℝ → BlownUp Y) (ξ : ℝ → Y → ℝ) (t : ℝ) : Tangent Y :=
  tangentTimeDeriv (coordinates γ) t + blownGradient he u q (γ t) - gaugeDirection he u (γ t) (ξ t)

variable {he u q} in
/-- The velocity without a gauge direction. -/
theorem velocityDefect_zero (γ : ℝ → BlownUp Y) (t : ℝ) : velocityDefect he u q γ (fun _ => 0) t =
    tangentTimeDeriv (coordinates γ) t + blownGradient he u q (γ t) := by
  rw [velocityDefect, gaugeDirection_zero, sub_zero]

/-- The smooth paths `c n` converge in `L²_k`, uniformly on bounded sets of times, to a path of
configurations of class `L²_k` whose gauge class moves against the gradient.  The velocity of the
path is minus the gradient up to the gauge direction of a function of class `L²_{k+1}`, to which the
functions `ξ n` converge. -/
structure IsSobolevTrajectory (k : ℕ) (c : ℕ → ℝ → BlownUp Y) (ξ : ℕ → ℝ → Y → ℝ) : Prop where
  isSmoothTangentPath (n : ℕ) : IsSmoothTangentPath (coordinates (c n))
  isConfiguration (n : ℕ) (t : ℝ) : IsConfiguration e (c n t)
  contMDiff (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ξ n p.1 p.2
  isNear (t r : ℝ) : 0 < r → ∀ᶠ p : (ℕ × ℕ) × ℝ in atTop ×ˢ 𝓝 t,
    IsNear e k r (c p.1.1 p.2) (c p.1.2 p.2)
  jetNorm_lt (t r : ℝ) : 0 < r → ∀ᶠ p : (ℕ × ℕ) × ℝ in atTop ×ˢ 𝓝 t,
    jetNorm e (k + 1) (ξ p.1.2 p.2 - ξ p.1.1 p.2) < r
  velocity_lt (t r : ℝ) : 0 < r → ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
    fieldNorm e 0 ((velocityDefect he u q (c p.1) (ξ p.1) p.2).1,
      (velocityDefect he u q (c p.1) (ξ p.1) p.2).2.2) < r ∧
    |(velocityDefect he u q (c p.1) (ξ p.1) p.2).2.1| < r

/-- Gauge transformations `exp (i θ t)` of class `L²_{k+1}` carry the limits of the points `c n t`
to the points `γ t`.  The functions `θ n` converge to `θ`. -/
def IsSobolevEquivalent (k : ℕ) (c : ℕ → ℝ → BlownUp Y) (γ : ℝ → BlownUp Y) : Prop :=
  ∃ θ : ℕ → ℝ → Y → ℝ,
    (∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2) ∧
    (∀ t r : ℝ, 0 < r → ∀ᶠ p : (ℕ × ℕ) × ℝ in atTop ×ˢ 𝓝 t,
      jetNorm e (k + 1) (θ p.1.2 p.2 - θ p.1.1 p.2) < r) ∧
    ∀ t r : ℝ, 0 < r → ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t, IsNear e k r (γ p.2)
      ((c p.1 p.2).gauge he u fun y => Complex.exp (θ p.1 p.2 y * Complex.I))

/-- In the quotient by the gauge group, with the norm `L²_k`, the limits of the points `c n t` tend
along `l` to the class of the point `x`.  The gauge transformations of class `L²_{k+1}` are limits
of smooth ones, so the gauge transformations are smooth here. -/
def IsSobolevAsymptoticTo (k : ℕ) (l : Filter ℝ) (c : ℕ → ℝ → BlownUp Y) (x : BlownUp Y) : Prop :=
  ∀ r > 0, ∀ᶠ t in l, ∃ g ∈ gaugeGroup Y, ∀ᶠ n in atTop, IsNear e k r x ((c n t).gauge he u g)

end MonopoleFloer
