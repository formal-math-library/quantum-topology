/-
Self-dual and anti-self-dual two-forms on an oriented Riemannian four-manifold.
-/
import Canon.Manifold.HodgeStar

/-!
# Self-dual two-forms

On an oriented Riemannian manifold of dimension four the Hodge star maps two-forms to two-forms
and squares to the identity, so every two-form is the sum of a self-dual part, fixed by the star,
and an anti-self-dual part, negated by it.

## Main definitions

* `Manifold.IsSelfDual g o β`, `Manifold.IsAntiSelfDual g o β`: `⋆β = β`, `⋆β = -β`.
* `Manifold.selfDualPart g o β`: the self-dual part `(β + ⋆β) / 2` of a two-form.
-/

open scoped Manifold ContDiff Bundle

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two-form `β` with values in `V` on the oriented Riemannian four-manifold `(M, g, o)` is
**self-dual**: its Hodge star is `β` itself.

See more: standard notion (self-dual two-form on an oriented Riemannian four-manifold)
Convention: `⋆` is `Manifold.hodgeStar`, normalised by `α ∧ ⋆β = ⟨α, β⟩ vol`, so on oriented orthonormal coordinates of `ℝ⁴` the form `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` is self-dual; outside dimension four the star from degree two to two is zero, so only `0` is self-dual there. -/
def IsSelfDual (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Orientation I M) (β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) : Prop :=
  hodgeStar g o 2 β = β

/-- The two-form `β` with values in `V` on the oriented Riemannian four-manifold `(M, g, o)` is
**anti-self-dual**: its Hodge star is `-β`.

See more: standard notion (anti-self-dual two-form on an oriented Riemannian four-manifold)
Convention: `⋆` is `Manifold.hodgeStar`, so on oriented orthonormal coordinates of `ℝ⁴` the form `dx₀ ∧ dx₁ - dx₂ ∧ dx₃` is anti-self-dual; outside dimension four only `0` is anti-self-dual. -/
def IsAntiSelfDual (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Orientation I M) (β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) : Prop :=
  hodgeStar g o 2 β = -β

/-- The **self-dual part** `β⁺ = (β + ⋆β) / 2` of a two-form `β` with values in `V` on the
oriented Riemannian four-manifold `(M, g, o)`, as a linear map.  In dimension four it is the
projection onto the self-dual forms along the anti-self-dual ones.

See more: standard notion (self-dual part of a two-form)
Convention: `⋆` is `Manifold.hodgeStar`; the formula is kept in every dimension, and gives `β / 2` outside dimension four, where it means nothing. -/
def selfDualPart (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Orientation I M) :
    ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) →ₗ[ℝ]
      ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) :=
  (2 : ℝ)⁻¹ • (LinearMap.id + hodgeStar g o 2)

end Manifold
