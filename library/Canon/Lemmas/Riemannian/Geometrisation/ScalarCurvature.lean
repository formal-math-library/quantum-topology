/-
Scalar curvature along a Ricci flow: lower bounds and the rigidity case.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.Riemannian.Geometrisation.LongTime
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Global.Defs
import Canon.Riemannian.ConstantCurvature

/-!
# Scalar curvature along a Ricci flow

* `Riemannian.Global.lap_nonneg_of_isLocalMin`: the Laplacian is nonnegative at a local minimum.
* `Riemannian.Global.le_deriv_scal_of_isMin`: the evolution equation of the scalar curvature gives
  `(2/n) R² ≤ ∂R/∂t` at the spatial minima.
* `Riemannian.hasConstantCurvature_of_scal_sq_eq`: in dimension three a metric with `R = 6 κ` and
  `R² = 3 |Ric|²` has constant curvature `κ`.
* `Riemannian.hasConstantCurvature_of_scal_eq_riccati`: so has each metric of a Ricci flow whose
  scalar curvature is at each time constant and solves `φ' = (2/3) φ²`.
-/

open Bundle Set Function
open scoped Manifold ContDiff Topology

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

namespace Global

/-- The squared norm of the Ricci tensor at a point. -/
noncomputable def ricNormSq (x : M) : ℝ :=
  Coord.tensorInner (chartG g x) (Coord.ric (chartG g x)) (Coord.ric (chartG g x)) (chartPt x)

/-- The coordinate expression in the preferred chart is a metric around the point. -/
theorem isMetricOn_chartG (x : M) :
    IsMetricOn (chartG g x) (chartAt (EuclideanSpace ℝ (Fin n)) x).target :=
  isMetricOn_chartMetric g (chart_mem_atlas _ x)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The point lies in the domain of the coordinate expression. -/
theorem chartPt_mem (x : M) : chartPt x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target :=
  (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)

/-- The Laplacian of a function is nonnegative at a local minimum. -/
theorem lap_nonneg_of_isLocalMin {f : M → ℝ} {x : M} (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 f x)
    (hmin : IsLocalMin f x) : 0 ≤ lap g f x := by
  have hl := (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ x)
  refine Coord.lap_nonneg_of_isLocalMin (isMetricOn_chartG g x) (chartPt_mem x) ?_ ?_
  · refine contMDiffAt_iff_contDiffAt.1 ?_
    have h2 : ContMDiffAt (𝓡 n) (𝓡 n) 2 (chartAt (EuclideanSpace ℝ (Fin n)) x).symm (chartPt x) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (n := ∞) x)).contMDiffAt
        ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds (chartPt_mem x))).of_le
        (WithTop.coe_le_coe.2 le_top)
    exact hf.comp_of_eq h2 hl
  · exact (hl.symm ▸ hmin : IsLocalMin f _).comp_continuous
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).continuousAt_symm (chartPt_mem x))

/-- The Laplacian of a constant function vanishes. -/
theorem lap_const (c : ℝ) (x : M) : lap g (fun _ => c) x = 0 := by
  have e : ∀ i : Fin n, Coord.pd i (fun _ => c) = fun _ => 0 := fun i => by
    funext z
    simp [Coord.pd]
  have e0 : ∀ i : Fin n, Coord.pd i (fun _ => (0 : ℝ)) = fun _ => 0 := fun i => by
    funext z
    simp [Coord.pd]
  simp [lap, Coord.lap, Coord.hess, Coord.cov1, Function.comp_def, e, e0]

/-- The square of the scalar curvature is at most `n` times that of the norm of the Ricci
tensor. -/
theorem sq_scal_le (x : M) : scal g x ^ 2 ≤ n * ricNormSq g x :=
  Coord.sq_trace_le (isMetricOn_chartG g x) (chartPt_mem x) _

/-- The evolution equation `∂R/∂t = ΔR + 2 |Ric|²` gives `(2/n) R² ≤ ∂R/∂t` at a spatial
minimum. -/
theorem le_deriv_scal_of_isMin (hn : 0 < n) {x : M}
    (hsm : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 (scal g) x) (hmin : ∀ y, scal g x ≤ scal g y) :
    2 / n * scal g x ^ 2 ≤ lap g (scal g) x + 2 * ricNormSq g x := by
  have h1 := lap_nonneg_of_isLocalMin g hsm (Filter.Eventually.of_forall hmin)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2 := sq_scal_le g x
  rw [div_mul_eq_mul_div, div_le_iff₀ hn']
  nlinarith

end Global

section Dimension3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))

/-- An Einstein metric with `Ric = 2 κ g` in dimension three has constant curvature `κ`. -/
theorem hasConstantCurvature_of_ricciTensor_eq {κ : ℝ}
    (h : ∀ (x : M) (v : TangentSpace (𝓡 3) x), ricciTensor g x v v = 2 * κ * g.inner x v v) :
    HasConstantCurvature g κ := by
  intro e he y hy u v huv
  have hm := isMetricOn_chartMetric g he
  rw [hm.sectionalCurvature_eq_of_ricci_eq hy (l := 2 * κ) (fun w => ?_) huv]
  · ring
  have hx : e.symm y ∈ e.source := e.map_target hy
  set w' : TangentSpace (𝓡 3) (e.symm y) := mfderiv (𝓡 3) (𝓡 3) e.symm y w with hw'
  have hBA : mfderiv (𝓡 3) (𝓡 3) e (e.symm y) w' = w :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L w)
      ((mdifferentiable_of_mem_atlas (I := 𝓡 3) he).comp_symm_deriv hy)
  have h1 := ricciTensor_eq_ricci g he hx w' w'
  rw [h, hBA, e.right_inv hy] at h1
  exact h1.symm

/-- In dimension three a metric with `R = 6 κ` and `R² = 3 |Ric|²` everywhere has constant
curvature `κ`. -/
theorem hasConstantCurvature_of_scal_sq_eq {κ : ℝ} (hR : ∀ x : M, Global.scal g x = 6 * κ)
    (h : ∀ x : M, Global.scal g x ^ 2 = 3 * Global.ricNormSq g x) : HasConstantCurvature g κ := by
  refine hasConstantCurvature_of_ricciTensor_eq g fun x v => ?_
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hG : chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 3)) x)
      (chartAt (EuclideanSpace ℝ (Fin 3)) x x) v v = g.inner x v v := by
    have e : mfderiv (𝓡 3) (𝓡 3) (chartAt (EuclideanSpace ℝ (Fin 3)) x) x v =
        (v : EuclideanSpace ℝ (Fin 3)) := by
      rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ x)]
      exact tangentCoordChange_self (I := 𝓡 3) (v := v) (mem_extChartAt_source x)
    have := chartMetric_apply_mfderiv g hc (mem_chart_source _ x) v v
    rwa [e] at this
  have h' := Coord.ricci_self_eq_of_sq_scal_eq (Global.isMetricOn_chartG g x) (Global.chartPt_mem x)
    (by exact_mod_cast h x) v
  refine (h'.trans ?_ : ricciTensor g x v v = _)
  rw [show Coord.scal (Global.chartG g x) (Global.chartPt x) = 6 * κ from hR x]
  show 6 * κ / ((3 : ℕ) : ℝ) * chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 3)) x)
      (chartAt (EuclideanSpace ℝ (Fin 3)) x x) v v = _
  rw [hG]
  push_cast
  ring

/-- Rigidity of the lower bound: if along a Ricci flow of dimension three the scalar curvature is
at each time a constant `φ t` with `φ' = (2/3) φ²`, each metric has constant curvature `φ t / 6`. -/
theorem hasConstantCurvature_of_scal_eq_riccati
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {I : Set ℝ} {t : ℝ} (hI : UniqueDiffWithinAt ℝ I t) (ht : t ∈ I) {φ : ℝ → ℝ}
    (hφ : HasDerivWithinAt φ (2 / 3 * φ t ^ 2) I t)
    (hconst : ∀ s ∈ I, ∀ x, Global.scal (g s) x = φ s)
    (hevo : ∀ x, HasDerivWithinAt (fun s => Global.scal (g s) x)
      (Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x) I t) :
    HasConstantCurvature (g t) (φ t / 6) := by
  refine hasConstantCurvature_of_scal_sq_eq (g t) (fun x => by rw [hconst t ht x]; ring) fun x => ?_
  have h1 : HasDerivWithinAt φ
      (Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x) I t :=
    (hevo x).congr_of_mem (fun s hs => (hconst s hs x).symm) ht
  have h2 := hI.eq_deriv I h1 hφ
  rw [funext (hconst t ht), Global.lap_const] at h2
  rw [hconst t ht x]
  linarith

end Dimension3

end Riemannian
