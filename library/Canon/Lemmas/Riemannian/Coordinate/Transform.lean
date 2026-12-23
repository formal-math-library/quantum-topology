/-
Scalar curvature, Laplacian and gradient under changes of coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Riemannian.CurvatureNaturality

/-!
# Scalars of a metric under changes of coordinates

Let the map `τ` pull the metric `m'` back to the metric `m` near `y`. Then the scalar curvature,
the inner product of differentials and the Laplacian of `Riemannian.Coord` at `y` for `m` are
those at `τ y` for `m'`.

* `Riemannian.Coord.hess_eq`: the Hessian as a bilinear form.
* `Riemannian.Coord.scal_pullback`, `gradInner_pullback`, `lap_pullback`.
-/

open Filter
open scoped ContDiff Topology

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- The Hessian is `D²f(e_i, e_j) − Df(Γ(e_i, e_j))`. -/
theorem hess_eq {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {f : Space n → ℝ} {y : Space n}
    (hf : ContDiffAt ℝ 2 f y) (i j : Fin n) :
    hess g f i j y = fderiv ℝ (fderiv ℝ f) y (vec i) (vec j) -
      fderiv ℝ f y (christoffel g y (vec i) (vec j)) := by
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  rw [hess, cov1, fderiv_apply_eq_sum f y (christoffel g y (vec i) (vec j))]
  congr 1
  show fderiv ℝ (fun z => fderiv ℝ f z (vec j)) y (vec i) = _
  rw [(hd.clm_apply (hasFDerivAt_const (vec j) y)).fderiv]
  simp

variable {m m' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U U' : Set (Space n)}
  {τ : Space n → Space n} {y : Space n}

/-- The contraction with the inverse metric is natural. -/
theorem sum_ginv_mul_pullback (hm : IsMetricOn m U) (hy : y ∈ U)
    (hp : PullsBackNear m m' τ y) (F : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ) :
    ∑ i, ∑ j, ginv m i j y * F (fderiv ℝ τ y (vec i)) (fderiv ℝ τ y (vec j)) =
      ∑ i, ∑ j, ginv m' i j (τ y) * F (vec i) (vec j) := by
  have h := sum_inv_mul_pullback (bilinLM (m y)) (bilinLM (m' (τ y))) F
    (A := (fderiv ℝ τ y).toLinearMap) (injective_fderiv_of_pullsBack hm hy hp) hp.self_of_nhds
  simpa [ginv, gram, gram_inv_eq, stdBasis_apply] using h

/-- **The scalar curvature does not depend on the coordinates.** -/
theorem scal_pullback (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) :
    scal m y = scal m' (τ y) := by
  have hric : ∀ i j, ric m i j y =
      ricci m' (τ y) (fderiv ℝ τ y (vec i)) (fderiv ℝ τ y (vec j)) := fun i j =>
    (ricci_pullback hm hm' hy hy' hτ hp _ _).symm
  let F : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (ricci m' (τ y))
    (fun a a' b => by simp only [ricci_eq_trace hm' hy', ← map_add]; congr 1; ext; simp)
    (fun s a b => by simp only [ricci_eq_trace hm' hy', ← map_smul]; congr 1; ext; simp)
    (fun a b b' => by simp only [ricci_eq_trace hm' hy', ← map_add])
    (fun s a b => by simp only [ricci_eq_trace hm' hy', ← map_smul])
  simp only [scal, hric]
  exact sum_ginv_mul_pullback hm hy hp F

/-- **The inner product of differentials does not depend on the coordinates.** -/
theorem gradInner_pullback (hm : IsMetricOn m U) (hy : y ∈ U) (hτ : DifferentiableAt ℝ τ y)
    (hp : PullsBackNear m m' τ y) {f h f' h' : Space n → ℝ}
    (hf' : DifferentiableAt ℝ f' (τ y)) (hh' : DifferentiableAt ℝ h' (τ y))
    (hf : f =ᶠ[𝓝 y] f' ∘ τ) (hh : h =ᶠ[𝓝 y] h' ∘ τ) :
    gradInner m f h y = gradInner m' f' h' (τ y) := by
  have e : ∀ (k k' : Space n → ℝ), DifferentiableAt ℝ k' (τ y) → k =ᶠ[𝓝 y] k' ∘ τ → ∀ i,
      pd i k y = fderiv ℝ k' (τ y) (fderiv ℝ τ y (vec i)) := fun k k' hk' hk i => by
    rw [pd, hk.fderiv_eq, fderiv_comp y hk' hτ]
    rfl
  let F : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => fderiv ℝ f' (τ y) a * fderiv ℝ h' (τ y) b)
      (fun a a' b => by simp [add_mul]) (fun s a b => by simp [mul_assoc])
      (fun a b b' => by simp [mul_add]) (fun s a b => by simp [mul_left_comm])
  simp only [gradInner, e f f' hf' hf, e h h' hh' hh]
  exact sum_ginv_mul_pullback hm hy hp F

/-- The Hessian is natural. -/
theorem hess_pullback (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear m m' τ y)
    {f f' : Space n → ℝ} (hf' : ContDiffAt ℝ 2 f' (τ y)) (hf : f =ᶠ[𝓝 y] f' ∘ τ) (i j : Fin n) :
    hess m f i j y = fderiv ℝ (fderiv ℝ f') (τ y) (fderiv ℝ τ y (vec i)) (fderiv ℝ τ y (vec j)) -
      fderiv ℝ f' (τ y)
        (christoffel m' (τ y) (fderiv ℝ τ y (vec i)) (fderiv ℝ τ y (vec j))) := by
  have hfc : ContDiffAt ℝ 2 f y := (hf'.comp y hτ).congr_of_eventuallyEq hf
  have hτd : HasFDerivAt τ (fderiv ℝ τ y) y := (hτ.differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hDd : HasFDerivAt (fderiv ℝ f') (fderiv ℝ (fderiv ℝ f') (τ y)) (τ y) :=
    ((hf'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have ev : fderiv ℝ f =ᶠ[𝓝 y] fun z => (fderiv ℝ f' (τ z)).comp (fderiv ℝ τ z) := by
    filter_upwards [hf.eventually_nhds, hτ.eventually (by simp),
      hτd.continuousAt.eventually (hf'.eventually (by simp))] with z hz hτz hf'z
    rw [EventuallyEq.fderiv_eq hz,
      fderiv_comp z (hf'z.differentiableAt (by simp)) (hτz.differentiableAt (by simp))]
  have hD2 : HasFDerivAt (fun z => (fderiv ℝ f' (τ z)).comp (fderiv ℝ τ z)) _ y :=
    (hDd.comp y hτd).clm_comp hAd
  rw [hess_eq hfc, ev.fderiv_eq, hD2.fderiv,
    hf.fderiv_eq, fderiv_comp y (hf'.differentiableAt (by simp)) (hτ.differentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply,
    fderiv_christoffel hm hm' hy hy' hτ hp, map_add]
  simp

/-- **The Laplacian does not depend on the coordinates.** -/
theorem lap_pullback (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear m m' τ y)
    {f f' : Space n → ℝ} (hf' : ContDiffAt ℝ 2 f' (τ y)) (hf : f =ᶠ[𝓝 y] f' ∘ τ) :
    lap m f y = lap m' f' (τ y) := by
  let H : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun a b => fderiv ℝ (fderiv ℝ f') (τ y) a b -
      fderiv ℝ f' (τ y) (christoffelCLM m' (τ y) a b))
    (fun a a' b => by simp [-christoffelCLM_apply]; ring)
    (fun s a b => by simp [-christoffelCLM_apply]; ring)
    (fun a b b' => by simp [-christoffelCLM_apply]; ring)
    (fun s a b => by simp [-christoffelCLM_apply]; ring)
  simp only [lap, hess_pullback hm hm' hy hy' hτ hp hf' hf, hess_eq hf']
  exact sum_ginv_mul_pullback hm hy hp H

end Coord

end Riemannian
