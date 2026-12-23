/-
The setting of Hamilton's argument for three-manifolds of positive Ricci curvature.
-/
import Canon.Lemmas.RicciFlow.Derivative
import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.Riemannian.Global.Defs
import Canon.Riemannian.CurvatureNorm
import Canon.Riemannian.RicciFlow

/-!
# Ricci flows with pinched positive curvature

* `Riemannian.Global.derivSq`, `tfSq`: `|∇^k Rm|²` and the squared norm of the traceless Ricci
  tensor at a point of a manifold.
* `Riemannian.IsRicciFlowOn.isFlowOn_chart`, `isMetricFamilyOn_chart`: in a chart a Ricci flow
  is a flow in coordinates and so a smooth family of metrics.
* `Riemannian.Global.IsPinchedFlow g T ρ d C`: a flow on `[0, T)` with the bounds that pinching
  gives, the only input of the derivative bounds and of the limit.
-/

open scoped Manifold ContDiff
open Bundle Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- In a chart of the atlas a Ricci flow is a Ricci flow in coordinates. -/
theorem IsRicciFlowOn.isFlowOn_chart
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} (h : IsRicciFlowOn g I)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    Coord.IsFlowOn (fun t => chartMetric (g t).inner e) I e.target where
  isMetricOn t := isMetricOn_chartMetric (g t) he
  contDiffOn := h.contDiffOn_chartMetric e he
  hasDerivWithinAt t ht y hy i j := by
    set A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) e.symm y with hA
    have hd := h.hasDerivWithinAt_inner t ht (e.symm y) (A (Coord.vec i)) (A (Coord.vec j))
    have hBA : ∀ v, (mfderiv (𝓡 n) (𝓡 n) e (e.symm y)) (A v) = v := fun v =>
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v)
        ((mdifferentiable_of_mem_atlas (I := 𝓡 n) he).comp_symm_deriv hy)
    have hr : ricciTensor (g t) (e.symm y) (A (Coord.vec i)) (A (Coord.vec j)) =
        Coord.ric (chartMetric (g t).inner e) i j y := by
      refine (ricciTensor_eq_ricci (g t) he (e.map_target hy) _ _).trans ?_
      rw [hBA, hBA, e.right_inv hy]
      rfl
    rw [hr] at hd
    exact hd

/-- In a chart of the atlas a Ricci flow is a smooth family of metrics in coordinates. -/
theorem IsRicciFlowOn.isMetricFamilyOn_chart
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} (h : IsRicciFlowOn g I)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    Coord.IsMetricFamilyOn (fun t => chartMetric (g t).inner e) I e.target :=
  ⟨h.ordConnected, h.nontrivial, fun t _ => isMetricOn_chartMetric (g t) he,
    h.contDiffOn_chartMetric e he⟩

namespace Global

/-- The function `|∇^k Rm|²` of `g` at `x`. -/
noncomputable def derivSq (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (k : ℕ) (x : M) : ℝ :=
  Coord.derivSq (chartG g x) k (chartPt x)

/-- The function `|Ric - (R/n) g|²` of `g` at `x`. -/
noncomputable def tfSq (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (x : M) : ℝ :=
  Coord.tfSq (chartG g x) (chartPt x)

/-- A Ricci flow on `[0, T)` whose curvature is pinched: the scalar curvature `R` is at least
`ρ > 0`, the Ricci tensor is nonnegative, `|Ric - (R/n) g|² ≤ C R^(2-d)` with `0 < d ≤ 1/2`, and
`|Rm| ≤ C R`. -/
structure IsPinchedFlow (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (T ρ d C : ℝ) : Prop where
  /-- It is a Ricci flow. -/
  flow : IsRicciFlowOn g (Ico 0 T)
  /-- The lower bound is positive. -/
  rho_pos : 0 < ρ
  /-- The exponent is positive. -/
  exponent_pos : 0 < d
  /-- The exponent is at most one half. -/
  exponent_le : d ≤ 1 / 2
  /-- The scalar curvature is bounded below. -/
  rho_le_scal : ∀ t ∈ Ico 0 T, ∀ x, ρ ≤ scal (g t) x
  /-- The Ricci tensor is nonnegative. -/
  ricci_nonneg : ∀ t ∈ Ico 0 T, ∀ (x : M) (v : TangentSpace (𝓡 n) x), 0 ≤ ricciTensor (g t) x v v
  /-- The traceless Ricci tensor is small against the scalar curvature. -/
  tfSq_le : ∀ t ∈ Ico 0 T, ∀ x, tfSq (g t) x ≤ C * scal (g t) x ^ (2 - d)
  /-- The scalar curvature controls the curvature tensor. -/
  curvatureNorm_le : ∀ t ∈ Ico 0 T, ∀ x, curvatureNorm (g t) x ≤ C * scal (g t) x

end Global

end Riemannian
