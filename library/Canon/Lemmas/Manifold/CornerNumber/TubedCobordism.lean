/-
Four-manifolds with corners bounded by a framed asymptotically standard ball.
-/
import Canon.Manifold.FramingNumber
import Canon.Manifold.HalfLine

/-!
# The Pontryagin number of a framing, by a four-manifold with corners

Let `M` be a closed three-manifold with a point `∞`, and `B_M` the complement of a ball around it.
A four-manifold `W` with corners, bounded by `B_M`, `-[0, 1] × S²` and `-B³`, is what remains of a
cobordism from the three-sphere to `M` when a tube `[0, 1] × B(a)` is removed, which runs from the
point at infinity of `S³ = ℝ³ ∪ ∞` to that of `M`.

A framing of the complement of `∞`, standard at infinity, trivialises the tangent bundle of `W`
along its boundary: by the direction of the collar and the framing on `B_M`, and by the frame of
translations of `ℝ × ℝ³` on `B³` and along the tube.

## Main definitions

* `Manifold.IsParallelAlong`: a connection that makes fields along a map parallel.
* `Manifold.TubedCobordism o e r`: a cobordism from the three-sphere to `M` with a tube.
* `Manifold.TubedCobordism.region`: the four-manifold `W` with corners, the complement of the tube.
* `Manifold.TubedCobordism.IsParallel`: the trivialisation is parallel near the boundary of `W`.
* `Manifold.IsCornerFramingNumber o e r τ p`: the relative Pontryagin number of some `W`, less
  three times the signature, is `p`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The connection `cov` makes the fields `X v` along the map `g` parallel at the points of `A`:
a vector field that is, near a point of `A`, the image of `X v` by the differential of `g` has
covariant derivative zero there. -/
def IsParallelAlong {E H N V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace V]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) V]
    [IsManifold ((𝓡∂ 1).prod (𝓡 3)) ∞ V]
    (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
      (fun x : V => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x))
    (g : N → V) (A : Set N) (X : F → (q : N) → TangentSpace I q) : Prop :=
  ∀ p ∈ A, ∀ (v : F) (s : (x : V) → TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x),
    (∀ᶠ q in 𝓝 p, s (g q) = mfderiv I ((𝓡∂ 1).prod (𝓡 3)) g q (X v q)) → cov s (g p) = 0

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A cobordism from the three-sphere `ℝ³ ∪ ∞` to the closed three-manifold `(M, o)`, with a tube
`[0, 1] × B(r)` in it from the neighbourhood of `∞` in the sphere to the neighbourhood `e` of `∞`
in `M`.  When a thinner tube is removed, a four-manifold with corners remains. -/
structure TubedCobordism (o : Orientation (𝓡 3) M) (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ) where
  /-- The inclusion of `ℝ³` into the three-sphere. -/
  space : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  /-- The neighbourhood of the point at infinity in the three-sphere. -/
  infinity : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  isEndParametrisation : IsEndParametrisation (sphereOrientation 3) infinity
  isLocalDiffeomorph_space : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ space
  injective_space : Function.Injective space
  range_space : range space = {infinity 0}ᶜ
  space_inversion : ∀ w, w ≠ 0 → ‖w‖ < 1 → space (EuclideanGeometry.inversion 0 1 w) = infinity w
  /-- The cobordism from the three-sphere to `M`. -/
  cobordism : BordismB.Bounding (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ M)
    ((-sphereOrientation 3).sum o)
  /-- The tube from the three-sphere to `M`. -/
  tube : ℝ × EuclideanSpace ℝ (Fin 3) → cobordism.carrier
  isLocalDiffeomorphOn_tube : IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞ tube
    (Ioo 0 1 ×ˢ Metric.ball 0 r)
  injOn_tube : InjOn tube (Icc 0 1 ×ˢ Metric.ball 0 r)
  tube_ends : ∃ δ > 0, ∀ t ∈ Ico 0 δ, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r,
    tube (t, w) = cobordism.collar (halfLineMk t, Sum.inl (infinity w)) ∧
      tube (1 - t, w) = cobordism.collar (halfLineMk t, Sum.inr (e w))

namespace TubedCobordism

variable {o : Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}
  (W : TubedCobordism o e r)

/-- The four-manifold with corners: what remains of the cobordism without the tube of radius `a`.
It is bounded by `B_M`, `[0, 1] × S²` and `B³`. -/
def region (a : ℝ) : Set W.cobordism.carrier :=
  (W.tube '' (Icc 0 1 ×ˢ Metric.closedBall 0 a))ᶜ

/-- The connection makes the trivialisation of the tangent bundle given by the framing `τ` parallel
near the boundary of the region left by the tube of radius `a`, within distance `ε`.  The
trivialisation consists of the direction of the collar and of `τ` on the part `B_M` of the boundary,
and of the translations of `ℝ × ℝ³` on the part `B³`, the ball of radius `1 / a`, and along the
tube. -/
def IsParallelWithin (ε a : ℝ)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
      (fun x : W.cobordism.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x)) : Prop :=
  IsParallelAlong ((𝓡∂ 1).prod (𝓡 3)) cov
    (fun p : EuclideanHalfSpace 1 × M => W.cobordism.collar (p.1, Sum.inr p.2))
    {p | p.1.1 0 < ε ∧ p.2 ∉ e '' Metric.closedBall 0 a}
    (fun (v : ℝ × EuclideanSpace ℝ (Fin 3)) p => (EuclideanSpace.single 0 v.1, τ p.2 v.2)) ∧
  IsParallelAlong ((𝓡∂ 1).prod (𝓡 3)) cov
    (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 3) =>
      W.cobordism.collar (p.1, Sum.inl (W.space p.2)))
    {p | p.1.1 0 < ε ∧ ‖p.2‖ < 1 / a}
    (fun (v : ℝ × EuclideanSpace ℝ (Fin 3)) _ => (EuclideanSpace.single 0 v.1, v.2)) ∧
  IsParallelAlong (𝓘(ℝ, ℝ).prod (𝓡 3)) cov
    (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => W.tube (p.1, EuclideanGeometry.inversion 0 1 p.2))
    {p | p.1 ∈ Ioo 0 1 ∧ 1 / a - ε < ‖p.2‖ ∧ ‖p.2‖ < 1 / a}
    (fun (v : ℝ × EuclideanSpace ℝ (Fin 3)) _ => v)

/-- The trivialisation given by the framing `τ` is parallel near the boundary of the region left by
the tube of radius `a`. -/
def IsParallel (a : ℝ) (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
      (fun x : W.cobordism.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x)) : Prop :=
  ∃ ε > 0, W.IsParallelWithin ε a τ cov

end TubedCobordism

open scoped Classical in
/-- The number `p` is the relative Pontryagin number of the tangent bundle of a four-manifold `W`
with corners, bounded by `B_M`, `-[0, 1] × S²` and `-B³`, with the boundary trivialisation given
by the framing `τ`, less three times the signature.  The radius of the ball removed from `M` is less
than `r`, and the signature is that of the cobordism, which the tube does not change. -/
def IsCornerFramingNumber (o : Orientation (𝓡 3) M) (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (p : ℝ) : Prop :=
  letI : MeasurableSpace BoundingModel := borel BoundingModel
  haveI : BorelSpace BoundingModel := ⟨rfl⟩
  ∃ (a b : ℝ) (W : TubedCobordism o e b) (s : ℤ)
    (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
      (fun x : W.cobordism.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x)),
    0 < a ∧ a < b ∧ b ≤ r ∧ IsSignature 1 W.cobordism.orientation s ∧
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ W.IsParallel a τ cov ∧
    p = integral ((𝓡∂ 1).prod (𝓡 3)) W.cobordism.orientation
      ((W.region a).piecewise (pontryaginForm cov) 0) - 3 * (s : ℝ)

end Manifold

end
