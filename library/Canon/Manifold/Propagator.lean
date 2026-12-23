/-
Propagators of framed three-manifolds with a point at infinity.
-/
import Canon.Manifold.DiagonalBlowup
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.SolidAngle
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Propagators

Let `M` be an oriented three-manifold with a point `∞`; in the sources it is a closed rational
homology sphere, but neither compactness nor this is asked.  Identify a punctured neighbourhood of
`∞` with the outside of a ball of `ℝ³`: a parametrisation `e` of a neighbourhood with `e 0 = ∞`
does so by `x ↦ e (x / ‖x‖²)`.  A framing of the complement of `∞` is standard at
infinity when it is, near `∞`, the frame of translations of `ℝ³`.

The configuration space `C₂` of the complement is the compactification of the pairs of distinct
points other than `∞` in which the diagonal, the lines `{∞} × M` and `M × {∞}` and their meeting
point are blown up.  On its whole boundary the framing defines the direction from the first point
to the second, a map to the sphere.  A propagator is a closed two-form on `C₂`, changing sign
under the exchange of the points, whose restriction to the boundary is the pull-back of the
invariant two-form of total integral one on the sphere.

A form on `C₂` is read through polar maps, submersions onto neighbourhoods of the faces: near
the diagonal, near a face where one point tends to infinity, and in two regions where both do.

On the closed manifold itself, with a framing of the whole of it, such a form does not exist: by
Stokes its integral over the rays at a point would be zero instead of one.  This is why the point
at infinity is there.

## Main definitions

* `Manifold.IsEndParametrisation o e`: `e` parametrises a neighbourhood of the point at infinity.
* `Manifold.IsStandardAtInfinity o e r τ`: `τ` is a smooth framing of the complement of `e 0`,
  standard within radius `r`.
* `Manifold.HasBoundaryValue`: a form pulled back by a polar map extends smoothly, with the
  solid angle of a given direction as boundary value.
* `Manifold.IsPropagator o e r τ η`: `η` is a propagator for `τ`.
-/

open Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `e` parametrises, on the open unit ball, a neighbourhood of the point `e 0` of the
oriented three-manifold `(M, o)` so that `x ↦ e (x / ‖x‖²)` identifies the outside of the closed
unit ball of `ℝ³` with a punctured neighbourhood of `e 0`, preserving orientation: it is an
injective local diffeomorphism on the ball and reverses orientation there, as the inversion
does. -/
def IsEndParametrisation (o : Orientation (𝓡 3) M) (e : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e (Metric.ball 0 1) ∧ InjOn e (Metric.ball 0 1) ∧
    ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Orientation.euclidean 3).PreservesAt (-o) e w

/-- The family `τ` frames the complement of the point `∞ = e 0` of the oriented three-manifold
`(M, o)` smoothly and positively, and is **standard at infinity** within radius `r`: for
`0 < ‖w‖ < r` it is at `e w` the image of the standard basis of `ℝ³` at `x = w / ‖w‖²` by the
identification `x ↦ e (x / ‖x‖²)`.  Its value at `∞` plays no part.

See more: ohtsuki-problems-invariants p.60
Convention: the point at infinity stays in the manifold, the outside of a ball being identified by the inversion; `M` may be any oriented three-manifold with a point: the sources' case is a closed rational homology sphere, the complement of the point being their asymptotically standard ball. -/
def IsStandardAtInfinity (o : Orientation (𝓡 3) M) (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) : Prop :=
  IsEndParametrisation o e ∧ 0 < r ∧ r ≤ 1 ∧
  IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) {e 0}ᶜ ∧
  (∀ p, p ≠ e 0 → _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
    (τ p) ((Orientation.euclidean 3).toFun 0) = o.toFun p) ∧
  ∀ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 → ‖w‖ < r → ∀ v : EuclideanSpace ℝ (Fin 3),
    τ (e w) v = mfderiv (𝓡 3) (𝓡 3) e w
      (fderiv ℝ (EuclideanGeometry.inversion 0 1) (EuclideanGeometry.inversion 0 1 w) v)

/-- The pull-back of the two-form `η` on pairs of points by `Q`, at the points of `dom` where the
linear forms `depth` are positive, extends smoothly to `dom`, and at the points where one of
them vanishes its restriction to the kernel of that form is the pull-back of the solid angle form
by `G`. -/
def HasBoundaryValue {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (Q : P → M × M) (dom : Set P) (depth : Fin k → P →L[ℝ] ℝ)
    (G : P → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ F : P → P [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F dom ∧
    (∀ q ∈ dom, (∀ i, 0 < depth i q) →
      F q = (η (Q q)).compContinuousLinearMap (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q)) ∧
    ∀ i, ∀ q ∈ dom, depth i q = 0 → ∀ a b : P, depth i a = 0 → depth i b = 0 →
      F q ![a, b] = solidAngleForm (G q) ![fderiv ℝ G q a, fderiv ℝ G q b]

/-- The coordinates in the frame `τ` of the tangent vector with coordinates `w.2`, in the chart at
`x₀`, at the point with coordinates `w.1`. -/
def framedDirection (x₀ : M)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (τ ((extChartAt (𝓡 3) x₀).symm w.1)).symm
    (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm w.1)
      ((extChartAt (𝓡 3) x₀).symm w.1) w.2)

/-- The coordinate `s` of a polar map with one depth. -/
def firstDepth (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] : Fin 1 → ℝ × P →L[ℝ] ℝ :=
  fun _ => ContinuousLinearMap.fst ℝ ℝ P

/-- The coordinates `s` and `t` of a polar map with two depths. -/
def twoDepths (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Fin 2 → ℝ × ℝ × P →L[ℝ] ℝ :=
  ![ContinuousLinearMap.fst ℝ ℝ (ℝ × P),
    (ContinuousLinearMap.fst ℝ ℝ P).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × P))]

/-- The boundary condition on the diagonal, in the chart at `x₀`. -/
def HasDiagonalValue (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (e : EuclideanSpace ℝ (Fin 3) → M)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (x₀ : M) : Prop :=
  HasBoundaryValue η
    (fun q => ((extChartAt (𝓡 3) x₀).symm (polarMap q).1, (extChartAt (𝓡 3) x₀).symm (polarMap q).2))
    (polarDomain x₀ ∩ {q | (extChartAt (𝓡 3) x₀).symm (polarMap q).1 ≠ e 0 ∧
      (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ e 0})
    (fun _ : Fin 1 => (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (ℝ × EuclideanSpace ℝ (Fin 3))))
    fun q => framedDirection x₀ τ (q.1, q.2.2)

/-- The boundary condition where the first point tends to infinity and the second, read in the
chart at `x₀`, does not: the parameters are `(s, α, z)` and the direction is `-α`. -/
def HasFirstInfinityValue
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ) (x₀ : M) : Prop :=
  HasBoundaryValue η
    (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e (q.1 • q.2.1), (extChartAt (𝓡 3) x₀).symm q.2.2))
    {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
      (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e 0 ∧
      (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e (q.1 • q.2.1)}
    (firstDepth _) fun q => -q.2.1

/-- A positive multiple of the difference of the inversions of `a + t • δ` and `a`, divided by
`t`: the direction from `a` to `a + t • δ` seen from the other side of the unit sphere. -/
def infinityDirection (t : ℝ) (a δ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖a‖ ^ 2 • δ - (2 * ⟪a, δ⟫ + t * ‖δ‖ ^ 2) • a

/-- A positive multiple of the difference of the inversions of `b` and `t • α`. -/
def fasterInfinityDirection (t : ℝ) (α b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (t * ‖α‖ ^ 2) • b - ‖b‖ ^ 2 • α

/-- The boundary condition where both points tend to infinity at comparable rates, or to each
other: the parameters are `(s, t, a, δ)`, the points `e (s a)` and `e (s (a + t δ))`, and the
direction is a positive multiple of the difference of the inversions of `a + t δ` and `a`,
divided by `t`. -/
def HasInfinityValue (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ) : Prop :=
  HasBoundaryValue η
    (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e (q.1 • q.2.2.1), e (q.1 • (q.2.2.1 + q.2.1 • q.2.2.2))))
    {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0 ∧
      ‖q.1 • q.2.2.1‖ < r ∧ ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < r}
    (twoDepths _) fun q => infinityDirection q.2.1 q.2.2.1 q.2.2.2

/-- The boundary condition where both points tend to infinity and the first one faster: the
parameters are `(s, t, α, b)`, the points `e (s t α)` and `e (s b)`, and the direction is a
positive multiple of the difference of the inversions of `b` and `t α`. -/
def HasFasterInfinityValue
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ) : Prop :=
  HasBoundaryValue η
    (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e ((q.1 * q.2.1) • q.2.2.1), e (q.1 • q.2.2.2)))
    {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.1 • q.2.2.1 ≠ q.2.2.2 ∧
      ‖(q.1 * q.2.1) • q.2.2.1‖ < r ∧ ‖q.1 • q.2.2.2‖ < r}
    (twoDepths _) fun q => fasterInfinityDirection q.2.1 q.2.2.1 q.2.2.2

/-- The two-form `η`, given at the pairs of distinct points other than `∞ = e 0` of the
three-manifold `M`, is a **propagator** for the framing `τ`:

* `τ` is a smooth positive framing of the complement of `∞`, standard at infinity within `r`;
* `η` is smooth and closed at these pairs, and `ι*η = -η` for the exchange `ι` of the points;
* `η` extends smoothly to the compactification `C₂` of these pairs, and on all faces of the
  boundary it restricts to the pull-back, by the direction from the first point to the second in
  the framing, of the rotation-invariant two-form of total integral one on the sphere: on the
  diagonal (`HasDiagonalValue`), where the first point tends to infinity
  (`HasFirstInfinityValue`), where both do (`HasInfinityValue`, `HasFasterInfinityValue`), and
  by antisymmetry where the second does.

See more: ohtsuki-problems-invariants p.60
Convention: configurations avoid a point at infinity, as Kuperberg–Thurston's, without which a closed manifold has no such form; antisymmetric, as theirs; `M` may be any oriented three-manifold with a point, the source's case being a closed rational homology sphere, to be assumed by statements that need it. -/
def IsPropagator (o : Orientation (𝓡 3) M) (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  IsStandardAtInfinity o e r τ ∧
  (∀ p₀ : M × M, ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ η)
    ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
      (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹' {p | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0})) ∧
  (∀ p : M × M, p.1 ≠ p.2 → p.1 ≠ e 0 → p.2 ≠ e 0 →
    extDeriv ((𝓡 3).prod (𝓡 3)) η p = 0) ∧
  (∀ x y : M, x ≠ y → x ≠ e 0 → y ≠ e 0 → ∀ a b a' b' : EuclideanSpace ℝ (Fin 3),
    η (y, x) ![(b, a), (b', a')] = -η (x, y) ![(a, b), (a', b')]) ∧
  (∀ x₀ : M, HasDiagonalValue η e τ x₀ ∧ HasFirstInfinityValue η e r x₀) ∧
  HasInfinityValue η e r ∧ HasFasterInfinityValue η e r

end Manifold
