/-
The bundle of nonzero tangent vectors of a manifold and the tangent lift of a regular closed curve.
-/
import Canon.Lemmas.Manifold.ClosedCurveVelocity

/-!
# The bundle of nonzero tangent vectors

The nonzero tangent vectors of a manifold `M` form a subspace of its tangent bundle, the tangent
bundle with the zero section removed.  A regular closed curve on `M` lifts to a closed curve in
this bundle, formed by its velocity vectors.

## Main definitions

* `Manifold.PuncturedTangentBundle I M`: the bundle of nonzero tangent vectors of `M`.
* `Manifold.PuncturedTangentBundle.proj`: its projection to `M`.
* `Manifold.PuncturedTangentBundle.tangentLift γ hγ hreg`: the loop of velocity vectors of a
  regular closed curve `γ : Circle → M`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The bundle of nonzero tangent vectors of the manifold `M`, or punctured tangent bundle: the
tangent bundle with the zero section removed, that is, the subspace of the tangent bundle formed
by the pairs `(x, w)` with `w` a nonzero tangent vector at `x`.  The manifold `M` may have any
dimension.

See more: fock-goncharov-moduli-local-systems p.40 -/
abbrev PuncturedTangentBundle : Type _ := {v : TangentBundle I M // v.2 ≠ 0}

namespace PuncturedTangentBundle

variable {I M}

/-- The projection of the bundle of nonzero tangent vectors to the manifold, sending a tangent
vector to its foot point. -/
def proj : C(PuncturedTangentBundle I M, M) :=
  ⟨fun v => v.1.1,
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp continuous_subtype_val⟩

/-- The velocity vector at the point `z` of the circle of a closed curve `γ : Circle → M`: the
derivative at `t = 0` of `t ↦ γ (z · exp (i t))`, a tangent vector at `γ z`.  The circle is run
through counterclockwise at unit speed. -/
def circleVelocity (γ : Circle → M) (z : Circle) : TangentBundle I M :=
  ⟨γ z, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (z * Circle.exp t)) 0 (1 : ℝ)⟩

/-- The tangent lift of a smooth regular closed curve `γ : Circle → M`: the closed curve
`z ↦ (γ z, γ'(z))` in the bundle of nonzero tangent vectors, where `γ'(z)` is the velocity vector
of `γ` at `z` for the counterclockwise unit speed parametrisation of the circle, that is, the
derivative at `t = 0` of `t ↦ γ (z · exp (i t))`.  The curve is smooth and regular: the periodic
curve `t ↦ γ (exp (i t))` is smooth and its derivative vanishes nowhere.  The lift is a section,
over the curve, of the projection to `M`.

See more: fock-goncharov-moduli-local-systems p.181
Convention: the loop is a smooth regular map from the unit circle, and the section over it is its field of velocity vectors for the counterclockwise unit speed parametrisation of the circle; the lift of the curve run in the other direction is the opposite vector field along it. -/
def tangentLift (γ : Circle → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    C(Circle, PuncturedTangentBundle I M) where
  toFun z := ⟨circleVelocity γ z, circleVelocity_ne_zero γ (hγ.of_le (by simp)) hreg z⟩
  continuous_toFun :=
    (continuous_circleVelocity_of_contMDiff γ (hγ.of_le (by simp))).subtype_mk _

end PuncturedTangentBundle

end Manifold
