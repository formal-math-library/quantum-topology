/-
Orientations in monopole Floer theory: the extended operators of critical points and trajectories,
and the sign with which a trajectory compares the orientations of its ends.
-/
import Canon.InstantonFloer.Orientation
import Canon.MonopoleFloer.Count
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Orientations of moduli spaces of monopoles

An extended variation at a point `c = (a, r, φ)` of the blow-up is a triple `(ξ, b, Φ)` of a
function, a one-form and a spinor.  The spinor holds the tangent vector `(t, η)` of the blow-up
as `Φ = η + t φ`, and `ξ` is the time component of a variation of a connection on the cylinder.
The linearised flow equation with gauge fixing is `d/dt + K`, where `K` is made of the derivative
of the gradient, the infinitesimal gauge action and its gauge fixing adjoint.

With `ξ' = -2 ξ` the pair `(ξ', b)` is a quaternion, on which the symbol of `K` is left
multiplication.  So right multiplication by the first imaginary unit, together with the complex
structure of the spinors, is a complex structure `J` that commutes with the symbol.  A critical
point is oriented by a framing of the operator on the cylinder that is the complex linear part of
its `K`, plus `J`, at minus infinity and `K` itself at plus infinity.  A trajectory then compares
the orientations of its two ends, as in instanton Floer theory.

## Main definitions

* `MonopoleFloer.extendedHessian he u q c`: the operator `K`.
* `MonopoleFloer.endOperator he u q c`: the operator that orients a critical point.
* `MonopoleFloer.IsRigidBorder`, `MonopoleFloer.IsPlaneBorder`: framings that orient a rigid
  trajectory by time translation and one cut out by a section by that section.
* `MonopoleFloer.IsObstructingVector`: the vector that completes such a framing in the boundary
  obstructed case.
* `MonopoleFloer.spareSign`: the sign for the order of the framings of a trajectory and its start.
* `MonopoleFloer.IsTrajectorySign`: the sign of a trajectory for oriented ends.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SingularInstanton (Border TransportSign)

noncomputable section

namespace MonopoleFloer

/-- An extended variation: a function, and a pair of a one-form and a spinor. -/
abbrev Extended (Y : Type*) : Type _ := (Y → ℝ) × Field Y

/-- A path of extended variations. -/
abbrev ExtendedPath (Y : Type*) : Type _ := ℝ → Extended Y

/-- A path of extended variations moved by the time `τ`. -/
def shift {Y : Type*} (τ : ℝ) (v : ExtendedPath Y) : ExtendedPath Y := fun t => v (t - τ)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The complex structure `J`: right multiplication by the first imaginary unit on the quaternion
`(-2 ξ, b)` and the complex structure of the direction of `u` on the spinor. -/
def extendedI (x : Extended Y) : Extended Y :=
  (fun y => x.2.1 y 0 / 2, (fun y => ![-2 * x.1 y, x.2.1 y 2, -x.2.1 y 1],
    fun y => SeibergWitten.spinorSMul (SeibergWitten.direction he u y) Complex.I (x.2.2 y)))

/-- The action of a gauge transformation on a path of extended variations: it multiplies the
spinor. -/
def gaugePath (g : Y → ℂ) (v : ExtendedPath Y) : ExtendedPath Y := fun t =>
  ((v t).1, ((v t).2.1, fun y =>
    SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y) ((v t).2.2 y)))

variable (Y) in
/-- The smooth paths of extended variations that decay exponentially as the time tends to plus
infinity and grow less than every exponential as it tends to minus infinity. -/
def weightedPaths : Set (ExtendedPath Y) :=
  {v | ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => (v p.1).1 p.2) ∧
      IsSmoothFamily (fun t => (v t).2) ∧
      (∃ δ > 0, ∃ C : ℝ, ∀ t ≥ 0, ∀ y,
        |(v t).1 y| + ‖(v t).2.1 y‖ + ‖(v t).2.2 y‖ ≤ C * Real.exp (-δ * t)) ∧
      ∀ η > 0, ∃ C : ℝ, ∀ t ≤ 0, ∀ y,
        |(v t).1 y| + ‖(v t).2.1 y‖ + ‖(v t).2.2 y‖ ≤ C * Real.exp (-η * t)}

variable (Y) in
/-- The linear forms that evaluate a path of extended variations at a point of the cylinder. -/
def evalForms : Set (ExtendedPath Y → ℝ) :=
  {l | ∃ (p : ℝ × Y) (a : ℝ) (w : Fin 3 → ℝ) (z : ℍ[ℝ]), l = fun v =>
    a * (v p.1).1 p.2 + ∑ i, w i * (v p.1).2.1 p.2 i + ⟪z, (v p.1).2.2 p.2⟫}

/-- The derivative in time of a path of extended variations, taken at each point. -/
def extendedTimeDeriv (v : ExtendedPath Y) (t : ℝ) : Extended Y :=
  (fun y => deriv (fun s => (v s).1 y) t, (fun y i => deriv (fun s => (v s).2.1 y i) t,
    fun y => deriv (fun s => (v s).2.2 y) t))

variable [MeasurableSpace Y] [BorelSpace Y] (q : Field Y → Field Y)

variable (e) in
/-- The variation `(b, t, η)` of the blow-up at `c` held by the pair `(b, Φ)`:
`t = Re ⟨φ, Φ⟩` and `η = Φ - t φ`. -/
def toTangent (c : BlownUp Y) (x : Field Y) : Tangent Y :=
  let t := ∫ y, ⟪c.spinor y, x.2 y⟫ ∂frameVolume e
  (x.1, t, fun y => x.2 y - t • c.spinor y)

/-- The gauge fixing of the pair `(b, Φ)` at `c = (a, r, φ)`:
`div b / 2 + r² Re ⟨i φ, Φ⟩ + |φ|² ∫ Re ⟨i φ, Φ⟩`.  It vanishes on the velocity of a trajectory,
and composed with the infinitesimal gauge action it is positive. -/
def gaugeFixing (c : BlownUp Y) (x : Field Y) : Y → ℝ :=
  let h := fun y => ⟪SeibergWitten.spinorSMul (SeibergWitten.direction he u y) Complex.I
    (c.spinor y), x.2 y⟫
  fun y => (1 / 2) * (∑ i, (frameDeriv e i (fun z => x.1 z i) y +
      frameDivergence he i y * x.1 y i)) +
    c.radius ^ 2 * h y + ‖c.spinor y‖ ^ 2 * ∫ z, h z ∂frameVolume e

/-- **The extended Hessian** `K` at the point `c = (a, r, φ)` of the blow-up: the derivative of the
gradient together with the infinitesimal gauge action and its gauge fixing adjoint.

It acts on triples `(ξ, b, Φ)` of an infinitesimal gauge transformation `i ξ` and a variation
`(b, t, η)` of the blow-up, held by the pair `(b, Φ)` with `Φ = η + t φ`.  Such a triple goes to the
gauge fixing of `(b, Φ)` and to the derivative of the gradient along `(b, t, η)` plus the gauge action
of `ξ`, held again as a pair.  The term `t X`, with `X` the spinor part of the gradient, vanishes at
critical points.  Elsewhere it accounts for the change of `φ` in time, so that `d/dt + K` is the
linearised flow equation with gauge fixing along every trajectory through `c`
(`MonopoleFloer.extendedTimeDeriv_add_extendedHessian_eq_zero_iff`).

Original citation: Kronheimer, Mrowka, Monopoles and Three-Manifolds.
See more: Lin, A Morse-Bott approach to monopole Floer homology and the Triangulation conjecture,
arXiv:1404.4561, Chapter 2, Section 1, (2.3) and (2.4); Lidman–Manolescu, The equivalence of two
Seiberg-Witten Floer homologies, arXiv:1603.00582 ; standard.
Convention: on the blow-up, for the connection `a` on the determinant line; a variation `(b, t, η)` is held by the pair `(b, η + t φ)`; gauge fixing `div b / 2 + r² Re⟨iφ, Φ⟩ + |φ|² ∫ Re⟨iφ, Φ⟩`; off critical points `t X` is added; meant for tame `q` and `u` without zeros, defaults as in `blownGradient`. -/
def extendedHessian (c : BlownUp Y) (x : Extended Y) : Extended Y :=
  let v := toTangent e c x.2
  let w := hessian he u q c v + gaugeDirection (e := e) he u c x.1
  (gaugeFixing he u c x.2, (w.1, fun y =>
    w.2.2 y + w.2.1 • c.spinor y + v.2.1 • (blownGradient he u q c).2.2 y))

/-- The operator `(1 - s/2) K - (s/2) J K J + s J`: it is `K` for `s = 0` and the complex linear
part of `K` plus `J` for `s = 1`. -/
def deformedHessian (s : ℝ) (c : BlownUp Y) (x : Extended Y) : Extended Y :=
  (1 - s / 2) • extendedHessian he u q c x -
    (s / 2) • extendedI he u (extendedHessian he u q c (extendedI he u x)) +
    s • extendedI he u x

/-- The operator `d/dt + K` deformed by `s`, along the path `γ`. -/
def pathOperator (γ : ℝ → BlownUp Y) (s : ℝ → ℝ) (v : ExtendedPath Y) : ExtendedPath Y :=
  fun t => extendedTimeDeriv v t + deformedHessian he u q (s t) (γ t) (v t)

/-- The operators along `γ` that move the switch to the complex linear operator from before `γ` to
after it: at `r = 0` the path sits at `T` and the switch at `-T`, at `r = 1` the reverse. -/
def switchFamily (γ : ℝ → BlownUp Y) (T r : ℝ) : ExtendedPath Y → ExtendedPath Y :=
  pathOperator he u q (fun t => γ (t - T + 2 * r * T))
    fun t => Real.smoothTransition (-(t + T - 2 * r * T))

/-- The operator that orients the critical point `c`: complex linear before the time `-1` and the
linearised operator of the constant path after the time `0`. By
`FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_equiv_isTrajectorySign_iff` the orientations
of its determinant line are those which the linearised equations over a four-manifold with boundary
`Y` give to an irreducible `c`. -/
def endOperator (c : BlownUp Y) : ExtendedPath Y → ExtendedPath Y :=
  pathOperator he u q (fun _ => c) fun t => Real.smoothTransition (-t)

/-- The velocity of a path in the blow-up, as a path of extended variations. -/
def velocity (γ : ℝ → BlownUp Y) : ExtendedPath Y := fun t =>
  let v := tangentTimeDeriv (coordinates γ) t
  (0, (v.1, fun y => v.2.2 y + v.2.1 • (γ t).spinor y))

/-- The border `b` has one equation, positive on the velocity of `γ`, and frames the linearised
operator: it orients a rigid trajectory by the translations of time. -/
def IsRigidBorder (γ : ℝ → BlownUp Y) (b : Border (ExtendedPath Y) (ExtendedPath Y)) : Prop :=
  b.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y) (evalForms Y) ∧
    b.n = 1 ∧ ∀ i, 0 < b.Q (velocity γ) i

/-- The border `b` has two equations, which orient the solutions of the linearised equation along
`γ` as the derivative of the section `σ` at time zero does, and frames the linearised operator. -/
def IsPlaneBorder (σ : BlownUp Y → ℂ) (γ : ℝ → BlownUp Y)
    (b : Border (ExtendedPath Y) (ExtendedPath Y)) : Prop :=
  b.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y) (evalForms Y) ∧
    ∃ (h : b.n = 2) (w : Fin 2 → ExtendedPath Y),
    (∀ j, w j ∈ weightedPaths Y ∧ pathOperator he u q γ (fun _ => 0) (w j) = 0) ∧
      0 < (Matrix.of fun i j : Fin 2 => b.Q (w j) (Fin.cast h.symm i)).det ∧
      0 < (starRingEnd ℂ (sectionDeriv σ γ fun t => toTangent e (γ t) (w 0 t).2) *
        sectionDeriv σ γ fun t => toTangent e (γ t) (w 1 t).2).im

/-- The vector `ψ` is a *positive obstructing vector* along the reducible path `γ`: a non-zero
multiple, non-negative and of compact support in time, of the normal to the boundary pointing out
of the blow-up. -/
def IsObstructingVector (γ : ℝ → BlownUp Y) (ψ : ExtendedPath Y) : Prop :=
  ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ t, 0 ≤ χ t) ∧ χ ≠ 0 ∧
    ψ = fun t => (0, (0, fun y => -χ t • (γ t).spinor y))

/-- For all large `T` the border `b` late followed by `fα` early is carried to the border `c` early
followed by `fβ` late with the sign `σ`, along the operators that move the switch to the complex
linear operator from before `γ` to after it. -/
def GluesWithSign (γ : ℝ → BlownUp Y) (b c fα fβ : Border (ExtendedPath Y) (ExtendedPath Y))
    (σ : ℤ) : Prop :=
  ∃ T₀ : ℝ, ∀ T ≥ T₀,
    TransportSign (switchFamily he u q γ T)
      (weightedPaths Y) (weightedPaths Y) (evalForms Y)
      ((b.transport (shift T) (shift (-T))).append (fα.transport (shift (-T)) (shift T)))
      ((c.transport (shift (-T)) (shift T)).append (fβ.transport (shift T) (shift (-T))))
      σ

/-- The border `c` is a complex framing of the complex linear operator along `γ`. -/
def IsComplexEndFraming (γ : ℝ → BlownUp Y) (c : Border (ExtendedPath Y) (ExtendedPath Y)) :
    Prop :=
  c.IsComplexFraming (pathOperator he u q γ fun _ => 1) (fun v t => extendedI he u (v t))
    (fun v t => extendedI he u (v t)) (weightedPaths Y) (weightedPaths Y) (evalForms Y)

/-- The borders `b`, `fα` and `fβ` orient the trajectory `γ`, its start and its end: they frame the
linearised operator of `γ` and the operators of the critical points to which `γ` tends.  The field
`u`, smooth and without zeros, gives the spin-c structure. -/
def _root_.Supplements.OrientsTrajectory (γ : ℝ → BlownUp Y)
    (b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y)) : Prop :=
  ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)) ∧
    (∀ y, u y ≠ 0) ∧ (∃ x y : CriticalClass he u q, IsTrajectory he u q x y γ) ∧
    b.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y) ∧
    (∃ c, IsCriticalPoint he u q c ∧ TendsToPoint e Filter.atBot γ c ∧
      fα.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y)) ∧
    ∃ c, IsCriticalPoint he u q c ∧ TendsToPoint e Filter.atTop γ c ∧
      fβ.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y)

/-- The sign that corrects the order of two borders, when the border `b` of the operator `D` is put
before the framing `f` of another operator.  If the index of `f` is odd, then it changes with each
unknown of `b` beyond the fewest that a framing of `D` can have, which are the dimension of the
cokernel of `D`. -/
def spareSign {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    (D : U → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ)) (b f : Border U T) : ℤ :=
  (-1) ^ ((b.m - sInf {m | ∃ b' : Border U T, b'.m = m ∧ b'.IsFraming D U0 T0 Q0}) * (f.m + f.n))

/-- The integer `σ` is the *sign of the trajectory* `γ` for orientations of `γ` and of its two ends.
Between irreducible critical points it is the sign with which `γ` compares the orientations `Λ` of
its ends that a four-manifold with boundary `Y` gives:
`FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_equiv_isTrajectorySign_iff`.

Convention: `b`, put first, is any orientation of `γ`, in differentials that of translations; it joins `fα` as bases of kernel and cokernel do, without the factor `(-1) ^ (dim coker * index of the start)` of continuous families; Λ is from the cylinder, not a cobordism from ∅: complex linear plus `J` at -∞; framings orient; smooth weighted paths; `e` is orthonormal, `u` the spin-c structure, `q` any map; no sign where complex framings differ.

An orientation of `γ` is one of the determinant line of its linearised operator, and an orientation
of a critical point `c` is one of the determinant line of the operator of `c`, which is complex
linear at `-∞` and the linearised operator of `c` at `+∞`.  Framings give these orientations: `b`
that of `γ`, `fα` that of its start and `fβ` that of its end.  An orientation of `γ` amounts to a
bijection from the orientations of its start to those of its end, and this one takes `fα` to `fβ` or
to its opposite, according to the sign `σ`: `existsUnique_isTrajectorySign_iff`.  In the
differential of the Floer complex the translations in time orient a rigid trajectory, as in
`IsRigidBorder`.

For large times the operator of the start, followed by the linearised operator of `γ`, is joined by
a path of operators to a complex linear operator followed by the operator of the end.  Transport
along this path takes `b` and `fα` to a sign `τ` times a complex framing and `fβ`.  If the index of
the start is odd, then each unknown of `b` that the cokernel does not need reverses `τ`.  The sign
`σ` is `τ` without these reversals, so it depends on the three orientations only.

See more: kronheimer-mrowka-knots-sutures-excision p.6 ; kronheimer-mrowka-unknot-detector p.63 ; kronheimer-mrowka-unknot-detector p.35 ; standard -/
def IsTrajectorySign (γ : ℝ → BlownUp Y) (b fα fβ : Border (ExtendedPath Y) (ExtendedPath Y))
    (σ : ℤ) : Prop :=
  Supplements.OrientsTrajectory he u q γ b fα fβ ∧
    ∃ τ : ℤ, σ = spareSign (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
        (evalForms Y) b fα * τ ∧
      IsUnit τ ∧ (∃ c, IsComplexEndFraming he u q γ c ∧ GluesWithSign he u q γ b c fα fβ τ) ∧
        ∀ c τ', IsComplexEndFraming he u q γ c → IsUnit τ' →
          GluesWithSign he u q γ b c fα fβ τ' → τ' = τ

end MonopoleFloer
