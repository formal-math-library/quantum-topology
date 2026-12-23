/-
The counts of monopole Floer theory modulo two: rigid trajectories, and trajectories of a
two-dimensional moduli space at the zeros of a section of the basepoint line bundle.
-/
import Canon.MonopoleFloer.Trajectory
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

/-!
# Counts of trajectories

The differentials count unparametrised trajectories of zero-dimensional moduli spaces.  The map
`U` is the evaluation of two-dimensional moduli spaces on the first Chern class of the line bundle
over the blow-up attached to a basepoint `p` of the manifold: it counts the trajectories at whose
time zero a generic section of that bundle vanishes.  A section is a function `σ` of the points of
the blow-up with `σ (g · c) = g p * σ c`; for instance `⟨φ p, w⟩`.

## Main definitions

* `MonopoleFloer.rigidTrajectories`, `MonopoleFloer.rigidReducibleTrajectories`: the
  zero-dimensional spaces of unparametrised trajectories.
* `MonopoleFloer.IsBasepointSection`, `MonopoleFloer.IsGenericSection`: sections of the basepoint
  bundle and their genericity.
* `MonopoleFloer.cutTrajectories`, `MonopoleFloer.cutReducibleTrajectories`: the trajectories that
  the map `U` counts.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The paths that differ from `γ` by a gauge transformation constant in time: a point of a moduli
space of parametrised trajectories. -/
def gaugeOrbit (γ : ℝ → BlownUp Y) : Set (ℝ → BlownUp Y) :=
  {γ' | ∃ g ∈ gaugeGroup Y, γ' = fun t => (γ t).gauge (e := e) he u g}

/-- The paths that differ from `γ` by gauge and by a translation of time: a point of a moduli
space of unparametrised trajectories. -/
def unparametrisedOrbit (γ : ℝ → BlownUp Y) : Set (ℝ → BlownUp Y) :=
  {γ' | ∃ s : ℝ, γ' ∈ gaugeOrbit (e := e) he u fun t => γ (t + s)}

/-- The family of points of the blow-up is smooth in the parameters and the point together. -/
def IsSmoothPointFamily {k : ℕ} (F : (Fin k → ℝ) → BlownUp Y) : Prop :=
  IsSmoothFamily (fun x => ((F x).form, (F x).spinor)) ∧ ContDiff ℝ ∞ (fun x => (F x).radius)

/-- The path `γ` is constant up to gauge: each of its points differs from the one at time zero
by a gauge transformation. -/
def IsConstantModuloGauge (γ : ℝ → BlownUp Y) : Prop :=
  ∀ t, ∃ g ∈ gaugeGroup Y, γ t = (γ 0).gauge (e := e) he u g

/-- The function `σ` of the triples `(a, r, φ)` over the manifold `X` is a *section of the line
bundle of the basepoint* `p` over the blow-up, the bundle associated to the homomorphism `g ↦ g p`
from the gauge group to the circle: `σ (g · c) = g p * σ c`, and `σ` is smooth along smooth
finite-dimensional families.  A smooth section over the completion of the configurations in `L²_k`
agrees at smooth points with such a function:
`MonopoleFloer.IsSobolevSection.exists_isBasepointSection`.  A section over a ball in the cylinder,
as in the source, and one over the slice at time zero with the same pull-back to the trajectories
are transverse to zero together: `MonopoleFloer.isGenericSection_iff_isGenericOver`.

Convention: any `X` with a frame: the source's ball, or the slice `Y` at time 0, used by `U` instead: pull-backs to trajectories agree; spinors in ℍ, `i` acting by `-n` on the right, `|n| = 1`; smooth fields for Sobolev ones; `σ` smooth along finite-dimensional families, on all triples, as smooth ones extend.

Here `X` is a ball around a point of a four-manifold, or a three-manifold, with a frame `e`.  A
spinor is a function with values in the quaternions, with the complex structure of a field `n` of
unit vectors; for the spin-c structure of a field `u` on a three-manifold this is the direction of
`u`, and `g · c` is `MonopoleFloer.BlownUp.gauge`.  On the Fréchet manifold of smooth
configurations the functions that are smooth along smooth finite-dimensional families are the smooth
ones.  The map `U` uses the slice of the cylinder at time zero, not a ball around `(0, p)`:
evaluation at the centre gives both bundles, so their pull-backs to the trajectories agree.

See more: kmos-monopoles-lens-space-surgeries p.29
See more: standard textbooks -/
def IsBasepointSection {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [Fintype ι] (e : ι → (x : X) → TangentSpace I x) (n : X → Fin 3 → ℝ) (p : X)
    (σ : (X → ι → ℝ) ×' ℝ ×' (X → ℍ[ℝ]) → ℂ) : Prop :=
  (∀ (c : (X → ι → ℝ) ×' ℝ ×' (X → ℍ[ℝ])) (g : X → ℂ),
      (ContMDiff I 𝓘(ℝ, ℂ) ∞ g ∧ ∀ x, ‖g x‖ = 1) →
      (ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ c.1 ∧ ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ c.2.2) →
      σ ⟨fun x i => c.1 x i - 2 * ((g x)⁻¹ * frameDeriv e i g x).im, c.2.1,
        fun x => SeibergWitten.spinorSMul (n x) (g x) (c.2.2 x)⟩ = g p * σ c) ∧
    ∀ (k : ℕ) (F : (Fin k → ℝ) → (X → ι → ℝ) ×' ℝ ×' (X → ℍ[ℝ])),
      ((ContMDiff (𝓘(ℝ, Fin k → ℝ).prod I) 𝓘(ℝ, ι → ℝ) ∞
            fun z : (Fin k → ℝ) × X => (F z.1).1 z.2) ∧
          ContMDiff (𝓘(ℝ, Fin k → ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
            fun z : (Fin k → ℝ) × X => (F z.1).2.2 z.2) ∧
        ContDiff ℝ ∞ (fun x => (F x).2.1) →
      ContDiff ℝ ∞ fun x => σ (F x)

variable [MeasurableSpace Y] [BorelSpace Y] (q : Field Y → Field Y)

/-- The unparametrised trajectories from `a` to `b`, reducible or not, in a moduli space of
dimension one: the points of the zero-dimensional `M̆(a, b)`. For an admissible perturbation their
number modulo two is the sum of the numbers `n_z(a, b)` over the homotopy classes `z` of paths
(`Supplements.Monopole.parity_rigidTrajectories`). For an admissible perturbation orientation data
give each of them exactly one sign, outside the boundary obstructed case
(`MonopoleFloer.existsUnique_isSignOf_of_mem_rigidTrajectories`).

See more: kmos-monopoles-lens-space-surgeries p.22 ; kmos-monopoles-lens-space-surgeries p.21
Convention: all homotopy classes of paths together; non-constant means not constant up to gauge. -/
def rigidTrajectories (a b : CriticalClass he u q) : Set (Set (ℝ → BlownUp Y)) :=
  {P | ∃ γ, IsTrajectory he u q a b γ ∧ ¬ IsConstantModuloGauge (e := e) he u γ ∧
    HasDimension he u q γ 1 ∧
    P = unparametrisedOrbit he u γ}

/-- The unparametrised reducible trajectories from `a` to `b` in a reducible moduli space of
dimension one: the points of the zero-dimensional `M̆^red(a, b)`. For an admissible perturbation
their number modulo two is the sum of the numbers `n̄_z(a, b)` over the homotopy classes `z` of
paths (`Supplements.Monopole.parity_rigidReducibleTrajectories`). For an admissible perturbation
orientation data give each of them exactly one sign
(`MonopoleFloer.existsUnique_isSignOf_of_mem_rigidReducibleTrajectories`).

See more: kmos-monopoles-lens-space-surgeries p.23
Convention: all homotopy classes of paths together; non-constant as for `rigidTrajectories`. -/
def rigidReducibleTrajectories (a b : CriticalClass he u q) : Set (Set (ℝ → BlownUp Y)) :=
  {P | ∃ γ, IsTrajectory he u q a b γ ∧ ¬ IsConstantModuloGauge (e := e) he u γ ∧
    (∀ t, (γ t).radius = 0) ∧ HasReducibleDimension he u q γ 1 ∧
    P = unparametrisedOrbit he u γ}

/-- The derivative at time zero of the section along the variation `v` of the path `γ`. -/
def sectionDeriv (σ : BlownUp Y → ℂ) (γ : ℝ → BlownUp Y) (v : ℝ → Tangent Y) : ℂ :=
  deriv (fun s : ℝ => σ ((γ 0).move s (v 0))) 0

/-- At the path `γ` the section is transverse to zero on the decaying solutions in `T`. -/
def IsTransverseAt (σ : BlownUp Y → ℂ) (T : Set (ℝ → Tangent Y)) (γ : ℝ → BlownUp Y) : Prop :=
  ∀ z : ℂ, ∃ v ∈ T, IsDecaying he u γ v ∧ linearisedFlow he u q γ v = 0 ∧
    sectionDeriv σ γ v = z

/-- The section `σ` is transverse to zero on the moduli spaces through the trajectory `γ`: where it
vanishes at time zero, its derivative is onto on the decaying solutions, and for a reducible
trajectory on those tangent to the boundary too. -/
def IsTransverseAlong (σ : BlownUp Y → ℂ) (γ : ℝ → BlownUp Y) : Prop :=
  σ (γ 0) = 0 →
    IsTransverseAt he u q σ univ γ ∧
      ((∀ t, (γ t).radius = 0) → IsTransverseAt he u q σ boundaryVariations γ)

/-- The section `σ` of the bundle of the basepoint `p` is *generic for the perturbation* `q`: for
all classes `a` and `b` its pull-back to the moduli space `M(a, b)` of parametrised trajectories,
constant ones included, is transverse to zero, and so is its pull-back to the moduli space
`M^red(a, b)` of the reducible ones.  For a regular perturbation all members of `M(a, b)` are
reducible, or the reducible ones form its boundary.  So this is transversality on each moduli space
and on its boundary, and the section has no zero on moduli spaces of dimension zero or one.
Equivalently it is transverse on every moduli space and on its boundary
(`Supplements.Monopole.isGenericSection_iff_boundary`); regular perturbations have such sections
(`MonopoleFloer.exists_isGenericSection`).  A section over a ball in the cylinder, as in the source,
is generic exactly when the section over the slice with the same pull-backs is
(`MonopoleFloer.isGenericSection_iff_isGenericOver`), and each generic one counts the same
trajectories as one over the slice (`MonopoleFloer.IsGenericOver.exists_isGenericSection`). Such
sections exist: `MonopoleFloer.exists_isGenericOver`.

See more: kmos-monopoles-lens-space-surgeries p.29
Convention: the cylinder with one point, as for `U`; pulled back from the slice at time 0, which gives the same bundle on `M(a, b)` as a ball; for a manifold with boundary transverse on the boundary `M^red(a, b)` too; tangent vectors: the decaying solutions of the linearised equation, as for `HasDimension`. -/
def IsGenericSection (p : Y) (σ : BlownUp Y → ℂ) : Prop :=
  IsBasepointSection e (SeibergWitten.direction he u) p σ ∧
    ∀ (a b : CriticalClass he u q) (γ : ℝ → BlownUp Y), IsTrajectory he u q a b γ →
      IsTransverseAlong he u q σ γ

/-- The trajectories from `a` to `b`, reducible or not, in a moduli space of dimension two, at
whose time zero the section vanishes, up to gauge. -/
def cutTrajectories (σ : BlownUp Y → ℂ) (a b : CriticalClass he u q) :
    Set (Set (ℝ → BlownUp Y)) :=
  {P | ∃ γ, IsTrajectory he u q a b γ ∧ HasDimension he u q γ 2 ∧ σ (γ 0) = 0 ∧
    P = gaugeOrbit he u γ}

/-- The reducible trajectories from `a` to `b` in a reducible moduli space of dimension two, at
whose time zero the section vanishes, up to gauge. -/
def cutReducibleTrajectories (σ : BlownUp Y → ℂ) (a b : CriticalClass he u q) :
    Set (Set (ℝ → BlownUp Y)) :=
  {P | ∃ γ, IsTrajectory he u q a b γ ∧ (∀ t, (γ t).radius = 0) ∧
    HasReducibleDimension he u q γ 2 ∧ σ (γ 0) = 0 ∧ P = gaugeOrbit he u γ}

/-- The number modulo two of the elements of a set, zero for an infinite one. -/
def parity {α : Type*} (P : Set α) : ZMod 2 :=
  (P.ncard : ZMod 2)

end MonopoleFloer
