import Canon.Lemmas.Riemannian.Warped
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Connections of Euclidean three-space given by Christoffel symbols

A field `Γ` of bilinear maps on Euclidean three-space `ℝ³` gives the connection
`∇_v σ = dσ(v) + Γ(v, σ)` on its tangent bundle, a covariant derivative in the sense of Mathlib.

* `Riemannian.christoffelConn Γ`: this connection; `christoffelConn_apply` is its value.
* `Riemannian.christoffelConn_torsion`, `christoffelConn_torsion_ne_zero`: it has no torsion
  when `Γ` is symmetric, and has torsion when `Γ` is not symmetric at some point.
* `Riemannian.christoffelConn_metric`: it is compatible with a field `G` of bilinear forms
  when `∂_u G(v, w) = G(Γ(u, v), w) + G(v, Γ(u, w))`; `christoffelConn_zero_metric` is the case
  of the flat connection and the flat metric.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Riemannian

/-! ### Vector fields on `ℝ³` as maps -/

/-- A vector field on `ℝ³` is differentiable at a point as a section of the tangent bundle exactly
when it is differentiable there as a map `ℝ³ → ℝ³`. -/
theorem mdifferentiableAt_section_iff
    {σ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x} {x : EuclideanSpace ℝ (Fin 3)} :
    MDiffAt (T% σ) x ↔ DifferentiableAt ℝ (fun y ↦ (σ y : EuclideanSpace ℝ (Fin 3))) x := by
  rw [mdifferentiableAt_section]
  simp only [trivializationAt_model_space_apply]
  exact mdifferentiableAt_iff_differentiableAt

/-- A smooth map `ℝ³ → ℝ³` is a smooth vector field. -/
theorem contMDiff_section_of_contDiff
    {σ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x}
    (h : ContDiff ℝ ∞ (fun y ↦ (σ y : EuclideanSpace ℝ (Fin 3)))) : CMDiff ∞ (T% σ) := by
  intro x
  rw [contMDiffAt_section]
  simp only [trivializationAt_model_space_apply]
  exact h.contMDiff.contMDiffAt

/-- On `ℝ³` the differential of a function is its Fréchet derivative. -/
theorem mvfderiv_eq_fderiv (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace (𝓡 3) x) : mvfderiv (𝓡 3) f x v = fderiv ℝ f x v := by
  rw [mvfderiv, mfderiv_eq_fderiv]
  rfl

/-! ### Connections given by Christoffel symbols -/

/-- The flat connection `∇_v σ = dσ(v)` on the tangent bundle of `ℝ³`. -/
def flatConn : CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3))
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x) where
  toFun σ x := fderiv ℝ (fun y ↦ (σ y : EuclideanSpace ℝ (Fin 3))) x
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ ↦
        fderiv_add (mdifferentiableAt_section_iff.mp hσ) (mdifferentiableAt_section_iff.mp hσ')
      leibniz := fun {σ g x} hσ hg _ ↦ by
        have hσ' := mdifferentiableAt_section_iff.mp hσ
        have hg' : DifferentiableAt ℝ g x := mdifferentiableAt_iff_differentiableAt.mp hg
        refine (fderiv_smul hg' hσ').trans ?_
        congr 2
        ext v
        exact (mvfderiv_eq_fderiv g x v).symm }

/-- The connection `∇_v σ = dσ(v) + Γ(v, σ)` on the tangent bundle of `ℝ³`, for a field `Γ` of
bilinear maps. -/
def christoffelConn
    (Γ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x) :=
  flatConn.addOneForm fun x ↦ (Γ x).flip

/-- The value of the connection with Christoffel symbols `Γ`: `∇_v σ = dσ(v) + Γ(v, σ)`. -/
theorem christoffelConn_apply
    (Γ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (σ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x) (x : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace (𝓡 3) x) :
    christoffelConn Γ σ x v =
      fderiv ℝ (fun y ↦ (σ y : EuclideanSpace ℝ (Fin 3))) x v + Γ x v (σ x) := rfl

/-- On `ℝ³` the Lie bracket of two vector fields is `[X, Y] = dY(X) - dX(Y)`. -/
theorem mlieBracket_eq (X Y : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
    (x : EuclideanSpace ℝ (Fin 3)) :
    VectorField.mlieBracket (𝓡 3) X Y x =
      fderiv ℝ (fun y ↦ (Y y : EuclideanSpace ℝ (Fin 3))) x (X x) -
        fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x (Y x) := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  exact congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ)
    (V := fun y ↦ (X y : EuclideanSpace ℝ (Fin 3)))
    (W := fun y ↦ (Y y : EuclideanSpace ℝ (Fin 3)))) x

/-- Symmetric Christoffel symbols give a torsion-free connection. -/
theorem christoffelConn_torsion
    {Γ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hΓ : ∀ x u v, Γ x u v = Γ x v u) : (christoffelConn Γ).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x _ _
  rw [christoffelConn_apply, christoffelConn_apply, mlieBracket_eq, hΓ x (X x) (Y x)]
  abel

/-- Christoffel symbols that are not symmetric at some point give a connection with torsion. -/
theorem christoffelConn_torsion_ne_zero
    {Γ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {x u v : EuclideanSpace ℝ (Fin 3)}
    (h : Γ x u v ≠ Γ x v u) : (christoffelConn Γ).torsion ≠ 0 := by
  intro h0
  rw [CovariantDerivative.torsion_eq_zero_iff] at h0
  let c : EuclideanSpace ℝ (Fin 3) → Π y : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) y :=
    fun w _ ↦ w
  have hc : ∀ w : EuclideanSpace ℝ (Fin 3), MDiffAt (T% (c w)) x := fun w ↦
    mdifferentiableAt_section_iff.mpr (differentiableAt_const w)
  have h1 := @h0 (c u) (c v) x (hc u) (hc v)
  rw [christoffelConn_apply, christoffelConn_apply, mlieBracket_eq] at h1
  change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ v) x u + Γ x u v -
      (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ u) x v + Γ x v u) =
    fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ v) x u -
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ u) x v at h1
  have e : ∀ w : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ w) x = 0 :=
    fun w ↦ (hasFDerivAt_const w x).fderiv
  rw [e, e, zero_apply, zero_apply, zero_add, zero_add, sub_self] at h1
  exact h (sub_eq_zero.mp h1)

/-- The derivative of `y ↦ G_y(Y y, Z y)` for a field `G` of bilinear forms with
`∂_u G(v, w) = G(Γ(u, v), w) + G(v, Γ(u, w))` and two maps `Y`, `Z : ℝ³ → ℝ³`. -/
theorem fderiv_bilin_apply_of_compatible
    {Γ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hG : Differentiable ℝ G)
    (hΓ : ∀ x u v w, fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (Y Z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x v : EuclideanSpace ℝ (Fin 3))
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    fderiv ℝ (fun y ↦ G y (Y y) (Z y)) x v =
      G x (fderiv ℝ Y x v + Γ x v (Y x)) (Z x) + G x (Y x) (fderiv ℝ Z x v + Γ x v (Z x)) := by
  have h1 := ((hG x).hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt
  rw [h1.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add]
  rw [hΓ x v (Y x) (Z x)]
  abel

/-- The connection with Christoffel symbols `Γ` is compatible with the metric `G` as soon as
`∂_u G(v, w) = G(Γ(u, v), w) + G(v, Γ(u, w))`. -/
theorem christoffelConn_metric
    {Γ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hG : Differentiable ℝ G)
    (hΓ : ∀ x u v w, fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (Y Z : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x) (x : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace (𝓡 3) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    mvfderiv (𝓡 3) (fun y ↦ G y (Y y) (Z y)) x v =
      G x (christoffelConn Γ Y x v) (Z x) + G x (Y x) (christoffelConn Γ Z x v) := by
  rw [mvfderiv_eq_fderiv]
  exact fderiv_bilin_apply_of_compatible hG hΓ (fun y ↦ (Y y : EuclideanSpace ℝ (Fin 3)))
    (fun y ↦ (Z y : EuclideanSpace ℝ (Fin 3))) x v
    (mdifferentiableAt_section_iff.mp hY) (mdifferentiableAt_section_iff.mp hZ)

/-- The flat metric of `ℝ³` is the Euclidean inner product at every point. -/
theorem flatMetric_inner_apply (x : EuclideanSpace ℝ (Fin 3)) (u v : TangentSpace (𝓡 3) x) :
    (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x u v =
      inner ℝ (u : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) := rfl

/-- The flat connection `∇_v σ = dσ(v)` is compatible with the flat metric. -/
theorem christoffelConn_zero_metric
    (Y Z : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x) (x : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace (𝓡 3) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    mvfderiv (𝓡 3) (fun y ↦ (flatMetric (EuclideanSpace ℝ (Fin 3))).inner y (Y y) (Z y)) x v =
      (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x (christoffelConn 0 Y x v) (Z x)
        + (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x (Y x) (christoffelConn 0 Z x v) := by
  exact christoffelConn_metric (Γ := 0) (G := fun _ ↦ innerSL ℝ) (differentiable_const _)
    (fun x u v w ↦ by simp) Y Z x v hY hZ

end Riemannian
