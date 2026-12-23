/-
Gradients, Laplacians and the norm of the Ricci tensor in index notation.
-/
import Canon.Lemmas.Links3.RicciFlow.ScalarCurvature
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature
import Canon.Published3.Riemannian.LaplaceBeltrami
import Canon.Published3.Riemannian.RicciNorm

/-!
# Index notation

The arguments about Ricci flow write the geometry of a metric in index notation. Here are the
comparisons for `|∇f|²`, for `Δf` and for `|Ric|²`, in coordinates and on a manifold.

* `Published3.RicciFlow.gradInner_eq_gradientNormSqAt`, `lap_eq_laplaceBeltrami`,
  `ricNormSq_eq_ricciNormSqAt`.
-/

open scoped Manifold ContDiff
open Bundle Riemannian.Coord

namespace Published3.RicciFlow

section Coordinates

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The norm of the gradient in index notation. -/
theorem gradInner_eq_fderiv_gradient (hg : _root_.Riemannian.IsMetricOn g U) (hy : y ∈ U)
    (f : Space n → ℝ) : gradInner g f f y = fderiv ℝ f y (Riemannian.gradient g f y) := by
  have h (i : Fin n) : Riemannian.gradient g f y i = ∑ l, ginv g i l y * pd l f y := by
    rw [_root_.Riemannian.Surgery.apply_eq_sum_ginv hg hy (Riemannian.gradient g f y) i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Riemannian.gradient_eq_inverse, (hg.isInvertible hy).self_apply_inverse]
    rfl
  rw [fderiv_apply_eq_sum, gradInner]
  simp only [h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The norm of the Ricci tensor in index notation. -/
theorem tensorInner_ric_eq (y : Space n) :
    tensorInner g (ric g) (ric g) y =
      Riemannian.tensorNormSq g (Riemannian.ricciComponents g) y := by
  simp only [Riemannian.tensorNormSq, Riemannian.tensorInner, Fin.prod_univ_two]
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The Laplacian of a smooth function in index notation. -/
theorem lap_eq_laplacian {f : Space n → ℝ} (hf : DifferentiableAt ℝ (fderiv ℝ f) y) :
    lap g f y = Riemannian.laplacian g f y := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (ginv g i j y * ·) ?_
  have h : pd i (pd j f) y = fderiv ℝ (fderiv ℝ f) y (vec i) (vec j) := by
    have := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const (vec j) y)).fderiv
    change fderiv ℝ (fun z => fderiv ℝ f z (vec j)) y (vec i) = _
    rw [this]
    simp
  rw [hess, cov1, h, Riemannian.hessian, fderiv_apply_eq_sum f y]
  rfl

end Coordinates

section Manifold

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Space n) N] [IsManifold (𝓡 n) ∞ N]
  (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : N => TangentSpace (𝓡 n) x))

/-- The norm of the gradient of a function on a manifold in index notation. -/
theorem gradInner_eq_gradientNormSqAt (f : N → ℝ) (x : N) :
    _root_.Riemannian.Global.gradInner h f f x = Riemannian.gradientNormSqAt h f x :=
  gradInner_eq_fderiv_gradient (_root_.Riemannian.isMetricOn_chartMetric h (chart_mem_atlas _ x))
    ((chartAt (Space n) x).map_source (mem_chart_source _ x)) _

/-- The norm of the Ricci tensor of a manifold in index notation. -/
theorem ricNormSq_eq_ricciNormSqAt (x : N) :
    _root_.Riemannian.Global.ricNormSq h x = Riemannian.ricciNormSqAt h x :=
  tensorInner_ric_eq _

/-- The Laplacian of a smooth function on a manifold in index notation. -/
theorem lap_eq_laplaceBeltrami {f : N → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : N) :
    _root_.Riemannian.Global.lap h f x = Riemannian.laplaceBeltrami h f x := by
  have h2 : ContDiffAt ℝ 2 (f ∘ (chartAt (Space n) x).symm) (chartAt (Space n) x x) := by
    simpa [contDiffWithinAt_univ, chartAt_self_eq, Function.comp_def] using
      (contMDiffAt_iff.1 ((hf x).of_le (m := 2) (WithTop.coe_le_coe.2 le_top))).2
  exact lap_eq_laplacian ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))

end Manifold

end Published3.RicciFlow
