import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Maps that pull one field of bilinear forms back to another

On a real normed space `E` a Riemannian metric in coordinates is a field
`m : E → E →L[ℝ] E →L[ℝ] ℝ` of bilinear forms.  A change of coordinates `τ` is compatible with
two such fields `m` and `m'` near a point `y` when `m z (u, v) = m' (τ z) (dτ_z u, dτ_z v)` for
all `z` near `y` (`Riemannian.PullsBackNear`): this is the condition under which local
parametrisations with metrics fit together to a Riemannian manifold.

This file gives the rules for this condition: the identity, compositions
(`Riemannian.PullsBackNear.comp`), local inverses (`Riemannian.PullsBackNear.of_rightInverse`),
and the replacement of the map or of the two fields by ones that agree with them near the points
concerned.
-/

open scoped Topology

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `τ` pulls the field of bilinear forms `m'` back to the field `m` near the point `y`:
`m z (u, v) = m' (τ z) (dτ_z u, dτ_z v)` for all `z` near `y` and all vectors `u`, `v`. -/
def PullsBackNear (m m' : E → E →L[ℝ] E →L[ℝ] ℝ) (τ : E → E) (y : E) : Prop :=
  ∀ᶠ z in 𝓝 y, ∀ u v, m z u v = m' (τ z) (fderiv ℝ τ z u) (fderiv ℝ τ z v)

/-- A map that pulls `m'` back to `m` at every point does so near every point. -/
theorem PullsBackNear.of_forall {m m' : E → E →L[ℝ] E →L[ℝ] ℝ} {τ : E → E}
    (h : ∀ z u v, m z u v = m' (τ z) (fderiv ℝ τ z u) (fderiv ℝ τ z v)) (y : E) :
    PullsBackNear m m' τ y :=
  Filter.Eventually.of_forall h

/-- The identity pulls every field of bilinear forms back to itself. -/
theorem pullsBackNear_id (m : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) : PullsBackNear m m id y :=
  PullsBackNear.of_forall (fun z u v => by rw [fderiv_id]; rfl) y

/-- A map that agrees near `y` with one that pulls `m'` back to `m` near `y` does so too. -/
theorem PullsBackNear.congr {m m' : E → E →L[ℝ] E →L[ℝ] ℝ} {τ τ' : E → E} {y : E}
    (h : PullsBackNear m m' τ y) (hτ : τ' =ᶠ[𝓝 y] τ) : PullsBackNear m m' τ' y := by
  filter_upwards [h, hτ.eventually_nhds] with z hz hz'
  intro u v
  have he : τ' =ᶠ[𝓝 z] τ := hz'
  rw [he.fderiv_eq, he.eq_of_nhds]
  exact hz u v

/-- The field that is pulled back may be replaced by one that agrees with it near the point. -/
theorem PullsBackNear.congr_left {m m₁ m' : E → E →L[ℝ] E →L[ℝ] ℝ} {τ : E → E} {y : E}
    (h : PullsBackNear m m' τ y) (hm : ∀ᶠ z in 𝓝 y, m₁ z = m z) : PullsBackNear m₁ m' τ y := by
  filter_upwards [h, hm] with z hz hz'
  intro u v
  rw [hz']
  exact hz u v

/-- The field that a continuous map pulls back may be replaced by one that agrees with it near
the image of the point. -/
theorem PullsBackNear.congr_right {m m' m₁' : E → E →L[ℝ] E →L[ℝ] ℝ} {τ : E → E} {y : E}
    (h : PullsBackNear m m' τ y) (hτ : ContinuousAt τ y)
    (hm : ∀ᶠ z in 𝓝 (τ y), m₁' z = m' z) : PullsBackNear m m₁' τ y := by
  filter_upwards [h, hτ.eventually hm] with z hz hz'
  intro u v
  rw [hz']
  exact hz u v

/-- **Composition.**  If `τ₁` pulls `m₂` back to `m₁` near `y` and `τ₂` pulls `m₃` back to `m₂`
near `τ₁ y`, and both maps are continuously differentiable at these points, then `τ₂ ∘ τ₁` pulls
`m₃` back to `m₁` near `y`. -/
theorem PullsBackNear.comp {m₁ m₂ m₃ : E → E →L[ℝ] E →L[ℝ] ℝ} {τ₁ τ₂ : E → E} {y : E}
    (h₁ : PullsBackNear m₁ m₂ τ₁ y) (h₂ : PullsBackNear m₂ m₃ τ₂ (τ₁ y))
    (hτ₁ : ContDiffAt ℝ 1 τ₁ y) (hτ₂ : ContDiffAt ℝ 1 τ₂ (τ₁ y)) :
    PullsBackNear m₁ m₃ (τ₂ ∘ τ₁) y := by
  have hd₁ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ τ₁ z :=
    (hτ₁.eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
  have hd₂ : ∀ᶠ z in 𝓝 (τ₁ y), DifferentiableAt ℝ τ₂ z :=
    (hτ₂.eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
  filter_upwards [h₁, hd₁, hτ₁.continuousAt.eventually h₂, hτ₁.continuousAt.eventually hd₂]
    with z hz hdz hz' hdz'
  intro u v
  rw [fderiv_comp z hdz' hdz, hz u v, hz' _ _]
  rfl

/-- **Local inverses.**  Let `T` be differentiable near `σ z₀` and pull `m'` back to `m` there,
and let `σ` be continuously differentiable at `z₀` with `T (σ z) = z` for all `z` near `z₀`.
Then `σ` pulls `m` back to `m'` near `z₀`. -/
theorem PullsBackNear.of_rightInverse {m m' : E → E →L[ℝ] E →L[ℝ] ℝ} {T σ : E → E} {z₀ : E}
    (h : PullsBackNear m m' T (σ z₀)) (hT : ∀ᶠ y in 𝓝 (σ z₀), DifferentiableAt ℝ T y)
    (hσ : ContDiffAt ℝ 1 σ z₀) (hinv : ∀ᶠ z in 𝓝 z₀, T (σ z) = z) :
    PullsBackNear m' m σ z₀ := by
  have hd : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ σ z :=
    (hσ.eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
  filter_upwards [hd, hσ.continuousAt.eventually h, hσ.continuousAt.eventually hT,
    hinv.eventually_nhds] with z hdz hz hTz hz'
  intro u v
  have hcomp : fderiv ℝ (T ∘ σ) z = ContinuousLinearMap.id ℝ E := by
    have he : (T ∘ σ) =ᶠ[𝓝 z] id := hz'
    rw [he.fderiv_eq, fderiv_id]
  have hchain : ∀ x : E, fderiv ℝ T (σ z) (fderiv ℝ σ z x) = x := fun x => by
    have := congrArg (fun L : E →L[ℝ] E => L x) hcomp
    rw [fderiv_comp z hTz hdz] at this
    exact this
  rw [hz (fderiv ℝ σ z u) (fderiv ℝ σ z v), hchain u, hchain v, hz'.self_of_nhds]

end Riemannian
