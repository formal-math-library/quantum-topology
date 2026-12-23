/-
Trajectories of monopole Floer theory on the blow-up, their regularity and the dimension of their
moduli spaces.
-/
import Canon.MonopoleFloer.CriticalPoint
import Canon.MonopoleFloer.Perturbation

/-!
# Trajectories on the blow-up

A trajectory is a smooth path `γ` on the blow-up with `dγ/dt = -(V^σ + q^σ)` that converges at
both ends to critical points, with all derivatives along the manifold.  This is temporal gauge,
where only gauge transformations constant in time are left, and by them paths are identified.

The tangent space of the moduli space at `γ` is that of the decaying solutions of the linearised
equation, those that tend at both ends to tangents of gauge orbits, modulo the infinitesimal
gauge transformations constant in time.  The trajectory is regular when the linearised equation
can be solved for every right-hand side with compact support in time.  In the boundary obstructed
case, from a boundary stable to a boundary unstable point, this is asked inside the boundary
only.

## Main definitions

* `MonopoleFloer.IsTrajectory he u q a b γ`: a trajectory between two classes.
* `MonopoleFloer.IsRegular he u q a b`: regularity of a moduli space, which is asked in
  the blow-up or, in the boundary obstructed case, inside its boundary.
* `MonopoleFloer.HasDimension`, `MonopoleFloer.HasReducibleDimension`: the dimension of the
  tangent space of the moduli space, respectively of its reducible part.
* `MonopoleFloer.IsAdmissiblePerturbation he u q`: the regularity asked of a perturbation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

variable (e) in
/-- The iterated derivative of a function along a word of fields of the frame. -/
def iteratedFrameDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (w : List (Fin 3))
    (f : Y → V) : Y → V :=
  w.foldr (fun i h => frameDeriv e i h) f

variable (e) in
/-- The functions `f t` tend to `g` along `l`, uniformly with all derivatives along the frame. -/
def TendsSmoothly {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : Filter ℝ)
    (f : ℝ → Y → V) (g : Y → V) : Prop :=
  ∀ w : List (Fin 3), ∀ ε > 0, ∀ᶠ t in l, ∀ x,
    ‖iteratedFrameDeriv e w (f t) x - iteratedFrameDeriv e w g x‖ < ε

variable (e) in
/-- The points `γ t` tend to `c` along `l`, smoothly along the manifold. -/
def TendsToPoint (l : Filter ℝ) (γ : ℝ → BlownUp Y) (c : BlownUp Y) : Prop :=
  TendsSmoothly e l (fun t => (γ t).form) c.form ∧
    Tendsto (fun t => (γ t).radius) l (𝓝 c.radius) ∧
    TendsSmoothly e l (fun t => (γ t).spinor) c.spinor

variable (e) in
/-- The variations `v t` tend to `v₀` along `l`, smoothly along the manifold. -/
def TendsToTangent (l : Filter ℝ) (v : ℝ → Tangent Y) (v₀ : Tangent Y) : Prop :=
  TendsSmoothly e l (fun t => (v t).1) v₀.1 ∧
    Tendsto (fun t => (v t).2.1) l (𝓝 v₀.2.1) ∧ TendsSmoothly e l (fun t => (v t).2.2) v₀.2.2

/-- A path of variations depends smoothly on time and point together. -/
def IsSmoothTangentPath (v : ℝ → Tangent Y) : Prop :=
  IsSmoothFamily (fun t => ((v t).1, (v t).2.2)) ∧ ContDiff ℝ ∞ (fun t => (v t).2.1)

/-- The derivative in time of a path of variations, taken at each point. -/
def tangentTimeDeriv (v : ℝ → Tangent Y) (t : ℝ) : Tangent Y :=
  (fun y k => deriv (fun s => (v s).1 y k) t, deriv (fun s => (v s).2.1) t,
    fun y => deriv (fun s => (v s).2.2 y) t)

/-- The coordinates of a path in the blow-up, as a path of triples. -/
def coordinates (γ : ℝ → BlownUp Y) (t : ℝ) : Tangent Y :=
  ((γ t).form, (γ t).radius, (γ t).spinor)

variable [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The path `γ` is a *trajectory from the class `a` to the class `b`*: a smooth path of
configurations with `dγ/dt = -(V^σ + q^σ)` that tends at `-∞` to a representative of `a` and at
`+∞` to one of `b`. The orbits of these paths under gauge transformations are the moduli space
`M(a, b)` of Definition 4.2, the solutions on the cylinder modulo gauge whose slices tend to `a` and
to `b` in the quotient (`MonopoleFloer.bijOn_cylinderModuli`,
`MonopoleFloer.isTrajectory_iff_isAsymptoticTo`). Where the critical points are nondegenerate,
trajectories of class `L²_k`, with `k ≥ 5`, are gauge equivalent to smooth ones
(`MonopoleFloer.IsSobolevTrajectory.exists_isTrajectory`), and the space `M(a, b)` formed from
solutions of class `L²_k` on compact sets, with `k ≥ 4`, is the same
(`MonopoleFloer.bijOn_sobolevModuli_gaugeOrbit`). The solutions on the cylinder are those of the
monopole equations for the spin-c structure of the four-manifold `ℝ × Y`
(`MonopoleFloer.isTrajectory_iff_exists_isSpincMonopole`).

See more: kmos-monopoles-lens-space-surgeries p.18 ; kmos-monopoles-lens-space-surgeries p.17
Convention: paths in temporal gauge, so representatives of the points of `M(a, b)` up to gauge transformations constant in time; convergence is smooth along the manifold, which exponential convergence at non-degenerate ends gives. -/
def IsTrajectory (a b : CriticalClass he u q) (γ : ℝ → BlownUp Y) : Prop :=
  IsSmoothTangentPath (coordinates γ) ∧ (∀ t, IsConfiguration e (γ t)) ∧
    (∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t)) ∧
    (∃ c, a.IsRepresentedBy he u q c ∧ TendsToPoint e atBot γ c) ∧
    ∃ c, b.IsRepresentedBy he u q c ∧ TendsToPoint e atTop γ c

/-- The linearised flow equation along `γ`: `v ↦ dv/dt + D(V^σ + q^σ) v`. -/
def linearisedFlow (γ : ℝ → BlownUp Y) (v : ℝ → Tangent Y) (t : ℝ) : Tangent Y :=
  tangentTimeDeriv v t + hessian he u q (γ t) (v t)

variable (e) in
/-- The path `v` is a smooth path of variations tangent to the blow-up along `γ`. -/
def IsTangentAlong (γ : ℝ → BlownUp Y) (v : ℝ → Tangent Y) : Prop :=
  IsSmoothTangentPath v ∧ ∀ t, IsTangent e (γ t) (v t)

/-- The path `v` along `γ` decays modulo gauge: at each end it tends to a tangent to the gauge
orbit of the limit of `γ`. -/
def IsDecaying (γ : ℝ → BlownUp Y) (v : ℝ → Tangent Y) : Prop :=
  IsTangentAlong e γ v ∧
    (∃ c w, TendsToPoint e atBot γ c ∧ IsOrbitTangent he u c w ∧ TendsToTangent e atBot v w) ∧
    ∃ c w, TendsToPoint e atTop γ c ∧ IsOrbitTangent he u c w ∧ TendsToTangent e atTop v w

/-- The variations with no component normal to the boundary. -/
def boundaryVariations : Set (ℝ → Tangent Y) :=
  {v | ∀ t, (v t).2.1 = 0}

/-- The linearised equation along `γ` is solvable within the set `T` of paths of variations: each
tangent path in `T` with compact support in time is the image of a decaying path in `T`. -/
def IsRegularWithin (T : Set (ℝ → Tangent Y)) (γ : ℝ → BlownUp Y) : Prop :=
  ∀ w ∈ T, IsTangentAlong e γ w → (∃ R : ℝ, ∀ t, R ≤ |t| → w t = 0) →
    ∃ v ∈ T, IsDecaying he u γ v ∧ linearisedFlow he u q γ v = w

/-- The trajectory `γ` from the class `a` to the class `b` is a regular point of its moduli space:
in the boundary obstructed case, `a` boundary stable and `b` boundary unstable, the linearised
equation is onto inside the boundary, and in all other cases it is onto in the blow-up. -/
def IsRegularAt (a b : CriticalClass he u q) (γ : ℝ → BlownUp Y) : Prop :=
  (a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q →
      IsRegularWithin he u q boundaryVariations γ) ∧
    (¬ (a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q) → IsRegularWithin he u q univ γ)

/-- The moduli space `M(a, b)` is *regular*: it is transverse at each trajectory from `a` to `b`,
in the boundary obstructed case inside the boundary and otherwise in the blow-up. If `Y` is
connected and all critical points are non-degenerate, it is regular exactly if the unstable manifold
of `a` and the stable manifold of `b` meet transversely, in the blow-up or, in the boundary
obstructed case, in its boundary: `MonopoleFloer.isRegular_iff_sup_tangentSpace`.

See more: kmos-monopoles-lens-space-surgeries p.19
Convention: transversality of the unstable and stable manifolds, in the blow-up or in its boundary, is stated as surjectivity of the linearised flow from decaying paths onto smooth data with compact support in time, the same at non-degenerate ends, where the image is closed and such data are dense. -/
def IsRegular (a b : CriticalClass he u q) : Prop :=
  ∀ γ, IsTrajectory he u q a b γ → IsRegularAt he u q a b γ

/-- The decaying solutions in `T` of the linearised equation along `γ` form, modulo the
infinitesimal gauge transformations constant in time, a space of dimension `n`. -/
def HasDimensionWithin (T : Set (ℝ → Tangent Y)) (γ : ℝ → BlownUp Y) (n : ℕ) : Prop :=
  ∃ v : Fin n → ℝ → Tangent Y,
    (∀ i, v i ∈ T ∧ IsDecaying he u γ (v i) ∧ linearisedFlow he u q γ (v i) = 0) ∧
    ∀ w ∈ T, IsDecaying he u γ w → linearisedFlow he u q γ w = 0 →
      ∃! x : Fin n → ℝ, ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        ∀ t, w t = ∑ i, x i • v i t + gaugeDirection he u (γ t) f

/-- The moduli space has dimension `n` at `γ`: the decaying solutions of the linearised equation
modulo gauge have dimension `n`.  A trajectory in temporal gauge tends to a critical point that is
free to move in its gauge orbit, so a solution decays when it tends at each end to a tangent of the
orbit: on the quotient by gauge it tends to zero.  For admissible data it is the relative index of
the ends, plus one from a boundary stable to a boundary unstable class:
`MonopoleFloer.hasDimension_iff_eq_relativeIndex`.  At a trajectory for an admissible perturbation
it says that the moduli space is there a manifold of dimension `n`, with or without boundary:
`MonopoleFloer.hasDimension_iff_exists_isOpenEmbedding`.

See more: kmos-monopoles-lens-space-surgeries p.20
See more: standard textbooks
Convention: the tangent space of `M(a, b)` at a regular point is the kernel of the linearised flow, in temporal gauge: solutions that at each end decay to zero modulo gauge directions, up to gauge constant in time; so it is the source's `dim M_z(a, b)` there, for the class `z` of `γ`; no index is defined. -/
def HasDimension (γ : ℝ → BlownUp Y) (n : ℕ) : Prop :=
  HasDimensionWithin he u q univ γ n

/-- The reducible part of the moduli space has dimension `n` at the reducible trajectory `γ`. For
admissible data it is the relative index of the ends, up to the directions normal to the boundary:
`MonopoleFloer.HasReducibleDimension.relativeIndex_eq`. For an admissible perturbation it says that
the space of reducible trajectories is there a manifold of dimension `n`:
`MonopoleFloer.hasReducibleDimension_iff_exists_isOpenEmbedding`.

See more: kmos-monopoles-lens-space-surgeries p.20
See more: standard textbooks
Convention: the tangent space of `M^red(a, b)` at a regular point is the kernel of the linearised flow on the variations tangent to the reducible locus, in temporal gauge: solutions that at each end decay to zero modulo gauge directions, up to gauge constant in time; no index is defined. -/
def HasReducibleDimension (γ : ℝ → BlownUp Y) (n : ℕ) : Prop :=
  HasDimensionWithin he u q boundaryVariations γ n

/-- The perturbation `q` is *regular* on the component of the spin-c structure of `u`: every
critical point is non-degenerate; every trajectory is regular, inside the boundary in the boundary
obstructed case; and if the first Chern class is not torsion there is no reducible critical point.
In the definition a flat connection on the determinant line stands for the torsion class, which is
the same: `MonopoleFloer.isAdmissiblePerturbation_iff_isOfFinAddOrder`. A closed connected
three-manifold has such perturbations for every such `u`:
`MonopoleFloer.exists_isAdmissiblePerturbation`.

See more: kmos-monopoles-lens-space-surgeries p.19 ; kmos-monopoles-lens-space-surgeries p.20
Convention: for one spin-c structure; the first Chern class is torsion exactly when the determinant line has a flat connection. -/
def IsAdmissiblePerturbation : Prop :=
  (∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) ∧
    (∀ a b : CriticalClass he u q, IsRegular he u q a b) ∧
    (¬ HasFlatConnection he u → ∀ c, IsCriticalPoint he u q c → c.radius ≠ 0)

end MonopoleFloer
