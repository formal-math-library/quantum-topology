/-
Metrics on Euclidean space given by families of bilinear forms.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Lemmas.Riemannian.LocalModels
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Metrics on Euclidean space in the identity chart

* `Manifold.tangentCoordChange_euclidean`: on `ℝⁿ` the chart changes have identity derivative.
* `Manifold.coordinateMetric`: the metric on `ℝⁿ` given by a smooth family of positive forms.
* `Manifold.expLineMetric`: the metric `exp (2 t) dt²` on the line, whose Christoffel symbol on
  the unit vector is the unit vector.
-/

open Bundle Module Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {n : ℕ}
  {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}

/-- On Euclidean space the change between two preferred charts has the identity as derivative at
every point. -/
theorem tangentCoordChange_euclidean (x y z v : EuclideanSpace ℝ (Fin n)) :
    tangentCoordChange (𝓡 n) x y z v = v := by
  simp only [tangentCoordChange_def]
  simp [chartAt_self_eq, fderiv_id]

/-- A constant family of forms has zero Christoffel symbols. -/
theorem christoffel_constForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) : Riemannian.christoffel (fun _ => B) y u v = 0 := by
  simp [Riemannian.christoffel, Riemannian.christoffelLower]

/-- A smooth family of symmetric positive forms is a local metric on the model space. -/
theorem isLocalMetric_coordinate (hc : ContDiff ℝ ∞ G) (hs : ∀ z u v, G z u v = G z v u)
    (hp : ∀ z u, u ≠ 0 → 0 < G z u u) :
    Riemannian.LocalModels.IsLocalMetric (X := EuclideanSpace ℝ (Fin n)) fun _ => G where
  contDiffOn _ _ := hc.contDiffOn
  symm _ _ y _ := hs y
  pos _ _ y _ := hp y
  compat e he e' he' x _ _ u v := by
    rw [chartedSpaceSelf_atlas] at he he'
    subst he he'
    simp

/-- The metric on `ℝⁿ` given by a smooth family of positive symmetric forms. -/
def coordinateMetric (hc : ContDiff ℝ ∞ G) (hs : ∀ z u v, G z u v = G z v u)
    (hp : ∀ z u, u ≠ 0 → 0 < G z u u) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x) :=
  Riemannian.LocalModels.metric (isLocalMetric_coordinate hc hs hp)

/-- At a point the metric given by a family of forms is the form at that point. -/
theorem coordinateMetric_inner (hc : ContDiff ℝ ∞ G) (hs : ∀ z u v, G z u v = G z v u)
    (hp : ∀ z u, u ≠ 0 → 0 < G z u u) (x : EuclideanSpace ℝ (Fin n)) :
    (coordinateMetric hc hs hp).inner x = G x :=
  congrArg G (by simp [chartAt_self_eq])

/-- The family `exp (2 t) dt²` on the line. -/
def expLineForm (z : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  Real.exp (2 * z 0) • innerSL ℝ

/-- The family `exp (2 t) dt²` is smooth. -/
theorem contDiff_expLineForm : ContDiff ℝ ∞ expLineForm :=
  ((contDiff_const.mul
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).exp).smul
      contDiff_const

/-- The metric `exp (2 t) dt²` on the line. -/
def expLineMetric :
    ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : EuclideanSpace ℝ (Fin 1) => TangentSpace (𝓡 1) x) :=
  coordinateMetric contDiff_expLineForm
    (fun z u v => congrArg (Real.exp (2 * z 0) * ·) (real_inner_comm v u))
    (fun _ _ hu => mul_pos (Real.exp_pos _) (real_inner_self_pos.2 hu))

/-- The Christoffel symbol of `exp (2 t) dt²` on the unit vector is the unit vector. -/
theorem christoffel_expLineForm (z : EuclideanSpace ℝ (Fin 1)) :
    Riemannian.christoffel expLineForm z (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 := by
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hl : ∀ u : EuclideanSpace ℝ (Fin 1), (innerSL ℝ) u e = u 0 := fun u => by
    show inner ℝ u e = u 0
    simp [e, EuclideanSpace.inner_single_right]
  have he : e 0 = 1 := by simp [e]
  have hd : fderiv ℝ expLineForm z e e e = 2 * Real.exp (2 * z 0) := by
    have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) => Real.exp (2 * z 0))
        (Real.exp (2 * z 0) •
          ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))) z :=
      (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
        (x := z)).const_mul 2).exp
    have h : fderiv ℝ expLineForm z = (Real.exp (2 * z 0) •
        ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))).smulRight
          (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
      (hp.smul_const _).fderiv
    rw [h]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hl, he,
      PiLp.proj_apply]
    ring
  have hinv : (expLineForm z).IsInvertible :=
    Riemannian.isInvertible_of_pos _
      fun u hu => mul_pos (Real.exp_pos _) (real_inner_self_pos.2 hu)
  have hk : expLineForm z (Riemannian.christoffel expLineForm z e e) e =
      (fderiv ℝ expLineForm z e e e + fderiv ℝ expLineForm z e e e -
        fderiv ℝ expLineForm z e e e) / 2 := by
    rw [Riemannian.christoffel, hinv.self_apply_inverse, Riemannian.christoffelLower_eq]
  rw [hd] at hk
  simp only [expLineForm, smul_apply, smul_eq_mul, hl] at hk
  ext i
  fin_cases i
  simp [he]
  have := Real.exp_pos (2 * z 0)
  nlinarith [hk]

end Manifold
