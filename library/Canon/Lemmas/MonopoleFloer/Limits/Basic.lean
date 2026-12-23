/-
Smooth lines of triples in Coulomb gauge, and perturbations that tend to a given one.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.OrbitSpace
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombFlow
import Canon.Lemmas.MonopoleFloer.Push.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Slab
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.TameFamily

/-!
# Lines in Coulomb gauge

A trajectory in Coulomb gauge is a line of triples `(ξ, a, Φ)` that moves against a vector field.
The function `ξ` is the time component of the connection.  Its derivative is minus `div a / 2`,
which fixes the gauge up to constants.  On the blow-up the triples are `(ξ, a, (1 + r) φ)`, and
below it they are `(ξ, a, r φ)`.  These are the words for limits of such lines, when the
perturbation tends to a given one.

## Main definitions

* `MonopoleFloer.pairField he u q`: the gradient as a vector field on triples.
* `MonopoleFloer.belowTriple e w`: the triple below a triple of the blow-up.
* `MonopoleFloer.cylinderTriple v`: the triples `v t` as a function on the cylinder.
* `MonopoleFloer.IsLinearlyBounded e B p`: the values of `p` grow at most linearly.
* `MonopoleFloer.IsTrajectoryOn he u q I γ`: paths on the blow-up which are trajectories for the
  perturbations `q t` at the times `t` in `I`.
* `MonopoleFloer.IsSmoothLine F I v`: the triples `v t` move against the vector fields `F t` at the
  times `t` in `I`.
* `MonopoleFloer.IsFiniteLine u q A I v`: lines for the gradient, with bounds `A`.
* `MonopoleFloer.IsLineOver u p I v w`: lines `v` on the blow-up over lines `w`.
* `MonopoleFloer.IsRatedLine u q A L p v w`: those whose rates are at most `L`.
* `MonopoleFloer.IsPairFlow hT q N`: the vector fields of a family of perturbations in all orders.
* `MonopoleFloer.orbitPoint hJ hT v`: the orbit of a triple under constant gauge transformations.
* `MonopoleFloer.TendsToPerturbation Q k q ε δ q'`: perturbations that tend to `q`, with hills whose
  radii tend to zero.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction)
open SemilinearFlow (IsCircleAction OrbitSpace)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The vector field on the triples `(ξ, a, Φ)`: the gradient, with the direction of the gauge orbit
given by `ξ`. -/
def pairField {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (w : Extended Y) : Extended Y :=
  (fun y => orbitAdjoint he u 0 w.2 y + ∫ z, w.1 z ∂frameVolume e,
    gradient he u q w.2 + orbitDirection he u w.2 w.1)

/-- The values of the perturbation `p` grow at most linearly in the spinor, with the factor `B`. -/
def IsLinearlyBounded (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (B : ℝ)
    (p : Field Y → Field Y) : Prop :=
  ∀ x, IsSmoothField x →
    fieldNorm e 0 (p x) ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)

/-- The path `γ` on the blow-up is smooth, and at the times `t` in `I` it moves against the gradient
with the perturbation `q t`. -/
structure IsTrajectoryOn {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : ℝ → Field Y → Field Y) (I : Set ℝ)
    (γ : ℝ → BlownUp Y) : Prop where
  isSmoothTangentPath : IsSmoothTangentPath (coordinates γ)
  isConfiguration (t : ℝ) : IsConfiguration e (γ t)
  tangentTimeDeriv_eq (t : ℝ) : t ∈ I →
    tangentTimeDeriv (coordinates γ) t = -blownGradient he u (q t) (γ t)

/-- The triple `(ξ, a, r φ)` below the triple `(ξ, a, (1 + r) φ)`. -/
def belowTriple (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (w : Extended Y) : Extended Y :=
  (w.1, (pairPoint e w.2).blowDown)

/-- The triples `v t` as a function on the cylinder. The time component of the connection is
`2 ξ`. -/
def cylinderTriple {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (v : ℝ → FrameFields he SpinorPair) : ℝ × Y → PairSpace :=
  slabField (fun t y => 2 * (extendedSection.symm ⇑(v t)).1 y)
    fun t => (extendedSection.symm ⇑(v t)).2

section Line

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

/-- The triples `v t` depend smoothly on the time and the point, and at the times `t` in `I` they
move against the vector field `F t`. -/
structure IsSmoothLine (F : ℝ → Extended Y → Extended Y) (I : Set ℝ)
    (v : ℝ → FrameFields e.isFrame SpinorPair) : Prop where
  isSmoothFamily : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t)
  hasDerivAt (t : ℝ) (y : Y) : t ∈ I → HasDerivAt (fun s => v s y)
    (-extendedSection (F t (extendedSection.symm ⇑(v t))) y) t

variable [CompactSpace Y] (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- At the times `t` in `I` the triples `v t` move against the gradient with the perturbation `q t`,
with energy at most `A` between any two times.  The mean of `ξ` is zero, and the norms grow at most
linearly. -/
structure IsFiniteLine (q : ℝ → Field Y → Field Y) (A : ℝ) (I : Set ℝ)
    (v : ℝ → FrameFields e.isFrame SpinorPair) : Prop extends
    IsSmoothLine (fun t => pairField e.isFrame u (q t)) I v where
  integral_eq_zero (t : ℝ) : t ∈ I →
    ∫ y, (extendedSection.symm ⇑(v t)).1 y ∂frameVolume e.toFun = 0
  integral_le (s t : ℝ) : s ∈ I → t ∈ I → ∫ τ in s..t, fieldNorm e.toFun 0
    (gradient e.isFrame u (q τ) (extendedSection.symm ⇑(v τ)).2) ^ 2 ≤ A
  norm_le_add (s t : ℝ) : s ∈ I → t ∈ I → ‖v t‖ ≤ ‖v s‖ + A * (1 + |t - s|)

/-- The triples `v t` belong to a path on the blow-up, which at the times in `I` is a line for the
perturbations `p t`, and the triples `w t` lie below them. -/
structure IsLineOver (I : Set ℝ) (p : ℝ → Field Y → Field Y)
    (v w : ℝ → FrameFields e.isFrame SpinorPair) : Prop
    extends IsSmoothLine (fun t => coulombField e.isFrame u 1 (p t)) I v where
  radius_nonneg (t : ℝ) : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius
  coe_eq (t : ℝ) : ⇑(w t) = extendedSection (belowTriple e.toFun (extendedSection.symm ⇑(v t)))

/-- The line is defined at all times, the bounds `A` hold for the line below, and the rates for `q`
are at most `L`. -/
structure IsRatedLine (q : Field Y → Field Y) (A L : ℝ) (p : Field Y → Field Y)
    (v w : ℝ → FrameFields e.isFrame SpinorPair) : Prop
    extends IsLineOver u univ (fun _ => p) v w where
  isFiniteLine : IsFiniteLine u (fun _ => p) A univ w
  abs_rate_le (t : ℝ) :
    |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2)| ≤ L

variable {u} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}

/-- The maps `N n ε` are what the gradient, with the perturbation `q ε`, adds to the free operator
in the order `n + 2`. -/
structure IsPairFlow (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (q : P → Field Y → Field Y)
    (N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)) : Prop where
  contDiff (n : ℕ) : ContDiff ℝ ∞ fun p : P × Completion (FrameFields e.isFrame SpinorPair) =>
    N n p.1 p.2
  exists_value (ε : P) (v : FrameFields e.isFrame SpinorPair) :
    ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (pairField e.isFrame u (q ε) (extendedSection.symm ⇑v)) ∧
        ∀ n, N n ε (hT.embed (n + 2) v) = hT.embed (n + 2) (w + freeOperator hn v)

/-- The orbit of the triple `v` under the constant gauge transformations, in the second order. -/
def orbitPoint {ι : Type*} {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
    {lam : ι → ℝ} {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)} (hJ : IsCircleAction b lam J)
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
    (v : FrameFields e.isFrame SpinorPair) : OrbitSpace hJ :=
  ⟨hT.embed 2 v⟩

end Line

variable [T2Space Y] [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The perturbations `q' n` are `q` with members of the tame family `Q` whose parameters tend to
zero, and with hills of the profile `k` whose radii `δ n` tend to zero. -/
structure TendsToPerturbation (Q : TameFamily he u E) (k : ℝ → ℝ) (q : Field Y → Field Y)
    (ε : ℕ → E) (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y) : Prop where
  contDiff : ContDiff ℝ ∞ k
  eq_zero (x : ℝ) : 1 ≤ x → k x = 0
  tendsto_parameter : Tendsto ε atTop (𝓝 0)
  pos (n : ℕ) : 0 < δ n
  tendsto_radius : Tendsto δ atTop (𝓝 0)
  eq_add (n : ℕ) : q' n = q + Q.map (ε n) + radialTerm e fun x => k (x / δ n ^ 2)

end MonopoleFloer
