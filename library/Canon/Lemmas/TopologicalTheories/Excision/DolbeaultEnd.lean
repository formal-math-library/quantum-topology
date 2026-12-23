/-
The operators of the source which orient critical points and trajectories on a bifold.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.InstantonFloer.Webs.CylinderDolbeault

/-!
# Operators with the complex end `∂̄_B + ∂̄_B*`

The operators of `Canon.TopologicalTheories.Excision.TwistedComplex` have as their complex linear end
the complex linear part of the linearised operator.  Here are the operators whose complex linear end
is `∂̄_B + ∂̄_B*`, the operators which join the two ends, and the signs which they give.

## Main definitions

* `FarTopology.Excision.dolbeaultHomotopy`: the operators along a path of connections.
* `FarTopology.Excision.dolbeaultEndOperator`: the operator of a critical connection.
* `FarTopology.Excision.dolbeaultSwitch`: the complex linear operator between the two ends.
* `FarTopology.Excision.TwistedFloerData.Matches`: framings of the two operators of a critical
  connection which stand for the same orientation.
* `FarTopology.Excision.TwistedFloerData.IsDolbeaultSign`: the sign of a trajectory.
-/

open scoped Manifold
open Set InstantonWeb
open InstantonWeb.Dolbeault (cylinderOperator)
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FarTopology.Excision

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K}
  {g : BifoldMetric A} (ξ : OrbifoldField g) (π : Perturbation A univ w) {P : BifoldBundle A}
  (L : SpinLift P (univ \ (K ∪ w)))

/-- The operators `(1 - s) D + s ((1 - χ) C + χ (∂̄_B + ∂̄_B*))` over the cylinder along a path `B`
of connections, for functions `s` and `χ` of the time: `D` is the linearised operator, `C` its
complex linear part, and `∂̄_B + ∂̄_B*` belongs to the almost complex structure of the field. -/
def dolbeaultHomotopy (B : ℝ → FrameOneForm A) (s χ : ℝ → ℝ) (u : PairPaths A) : PairPaths A :=
  fun t => (1 - s t) • pathOperator ξ π L B (fun _ => 0) u t +
    s t • ((1 - χ t) • pathOperator ξ π L B (fun _ => 1) u t +
      χ t • restrictToCharts (cylinderOperator g ξ.toFun B u t))

/-- The operator of a critical connection `α` whose complex linear end is `∂̄_α + ∂̄_α*`: it is this
before the time `-1` and the linearised operator of `α` after the time `0`. -/
def dolbeaultEndOperator (α : FrameOneForm A) : PairPaths A → PairPaths A :=
  dolbeaultHomotopy ξ π L (fun _ => α) (fun t => Real.smoothTransition (-t)) fun _ => 1

/-- The complex linear operator of a connection `α` which is `∂̄_α + ∂̄_α*` before the time `-1` and
the complex linear part of the linearised operator after the time `0`. -/
def dolbeaultSwitch (α : FrameOneForm A) : PairPaths A → PairPaths A :=
  dolbeaultHomotopy ξ π L (fun _ => α) (fun _ => 1) fun t => Real.smoothTransition (-t)

namespace TwistedFloerData

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)} {a : TwistedFloerData X φ}

/-- The framing `f` of the operator with the end `∂̄ + ∂̄*` and the framing of the point `p` stand
for the same orientation: if the place where `∂̄ + ∂̄*` ends moves to early times, then `f` is
carried to a complex framing placed early, followed by the framing of `p`, with the sign `1`. -/
def Matches (f : Border (PairPaths a.atlas) (PairPaths a.atlas)) (p : a.OrientedPoint) : Prop :=
  let S := orientingSections p.connection.bundle
  let Q := pointEvaluations a.atlas
  let α := p.connection.form
  let L := p.connection.spin
  f.IsFraming (dolbeaultEndOperator a.field a.perturbation L α) S S Q ∧
    ∃ c : Border (PairPaths a.atlas) (PairPaths a.atlas),
      c.IsComplexFraming (dolbeaultSwitch a.field a.perturbation L α)
        (fun u t => a.field.pairI (u t)) (fun u t => a.field.pairI (u t)) S S Q ∧
      ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign
        (fun r => dolbeaultHomotopy a.field a.perturbation L (fun _ => α)
          (fun t => Real.smoothTransition (-t)) fun t =>
            Real.smoothTransition (1 - t - r * (T + 1)))
        S S Q f ((c.transport (translate (-T)) (translate T)).append p.framing) 1

/-- The trajectory `B` has the sign `σ` by the operators with the end `∂̄ + ∂̄*`, for the framings
`f` and `f'` of these operators of its limits `p` and `q`; the definition is that of
`FarTopology.Excision.TwistedFloerData.IsTrajectorySign` with `∂̄_B + ∂̄_B*` in the place of the
complex linear part of the linearised operator. -/
def IsDolbeaultSign (p : a.OrientedPoint) (f f' : Border (PairPaths a.atlas) (PairPaths a.atlas))
    (B : ℝ → FrameOneForm a.atlas) (σ : ℤ) : Prop :=
  let S := orientingSections p.connection.bundle
  let Q := pointEvaluations a.atlas
  let op := dolbeaultHomotopy a.field a.perturbation p.connection.spin B
  ∃ b c : Border (PairPaths a.atlas) (PairPaths a.atlas),
    IsPositiveFraming b (op (fun _ => 0) fun _ => 1) S Q (velocity B) ∧
      c.IsComplexFraming (op (fun _ => 1) fun _ => 1) (fun u t => a.field.pairI (u t))
        (fun u t => a.field.pairI (u t)) S S Q ∧
      ∃ T₀ : ℝ, ∀ T ≥ T₀,
        TransportSign
          (fun r => dolbeaultHomotopy a.field a.perturbation p.connection.spin
            (fun t => B (slideTime T r t)) (fun t => Real.smoothTransition (-slideTime (-T) r t))
              fun _ => 1)
          S S Q
          ((b.transport (translate T) (translate (-T))).append
            (f.transport (translate (-T)) (translate T)))
          ((c.transport (translate (-T)) (translate T)).append
            (f'.transport (translate T) (translate (-T))))
          σ

end TwistedFloerData

end FarTopology.Excision
