/-
Riemannian metrics on a vector space.
-/
import Canon.Lemmas.Riemannian.Global.Defs
import Canon.Lemmas.Riemannian.LocalModels

/-!
# Riemannian metrics on a vector space

* `Published5.exists_metric_inner_eq`: a smooth field of inner products is a Riemannian metric.
* `Published5.chartMetric_of_symm_eq_id`: its expression in identity coordinates on an open subset.
* `Published5.scal_eq_coord_scal`: its scalar curvature is that of the metric in coordinates.
-/

open scoped ContDiff Manifold
open Bundle

namespace Published5

open Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth field of inner products on a vector space is a Riemannian metric. -/
theorem exists_metric_inner_eq [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : ∀ y u v, g y u v = g y v u) (hp : ∀ y u, u ≠ 0 → 0 < g y u u) :
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E => TangentSpace 𝓘(ℝ, E) x),
      ∀ y, G.inner y = g y := by
  have h : LocalModels.IsLocalMetric (X := E) fun _ => g :=
    { contDiffOn := fun _ _ => hg.contDiffOn
      symm := fun _ _ y _ => hs y
      pos := fun _ _ y _ => hp y
      compat := fun e he e' he' x _ _ u v => by
        rw [chartedSpaceSelf_atlas] at he he'
        subst he he'
        simp }
  exact ⟨LocalModels.metric h, fun y => rfl⟩

/-- The expression of a metric in identity coordinates on an open subset. -/
theorem chartMetric_of_symm_eq_id (g : E → E →L[ℝ] E →L[ℝ] ℝ) {e : OpenPartialHomeomorph E E}
    (he : ⇑e.symm = id) (y : E) : chartMetric (M := E) g e y = g y := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y = ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_eq_fderiv, he]
    exact fderiv_id
  ext u v
  change g (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v) = _
  rw [h, he]
  rfl

/-- The scalar curvature of a metric on `ℝⁿ`. -/
theorem scal_eq_coord_scal {n : ℕ} (G : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)) (y : EuclideanSpace ℝ (Fin n)) :
    Global.scal G y = Coord.scal (n := n) G.inner y := by
  have h : Global.chartG G y = G.inner := funext fun z => chartMetric_of_symm_eq_id G.inner rfl z
  rw [Global.scal, h]
  rfl

end Published5
