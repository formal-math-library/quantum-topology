/-
The notions of Riemannian geometry in coordinates, in the index notation of the lemmas.
-/
import Canon.Lemmas.Links3.Riemannian.ConnectionDerivative
import Canon.Lemmas.Links3.Riemannian.InverseMetric
import Canon.Lemmas.Riemannian.Coordinate.RicciVariation
import Canon.Published3.Riemannian.Hessian
import Canon.Published3.Riemannian.RoughLaplacian
import Canon.Published3.Riemannian.ScalarCurvature
import Canon.Published3.Riemannian.TwoTensor

/-!
# Index notation

The lemmas on the Ricci flow in coordinates are written in the index notation of `Riemannian.Coord`.
This file says what the official notions are in it, so that tests can use these lemmas.
-/

open scoped ContDiff

namespace Published3.Riemannian.IndexNotation

open _root_.Riemannian _root_.Riemannian.Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The components of the Ricci tensor. -/
theorem ricciComponents_eq : ricciComponents g = fun I => ric g (I 0) (I 1) := rfl

/-- The covariant derivative of a two-tensor. -/
theorem connectionDerivative_eq_cov2 (S : CovariantTensor n 2) (a j k : Fin n) :
    connectionDerivative (christoffel g) S ![a, j, k] =
      cov2 g (fun p q => S ![p, q]) a j k := by
  funext z
  rw [connectionDerivative_two, cov2, sub_sub]
  rfl

/-- The rough Laplacian of a two-tensor. -/
theorem roughLaplacian_eq_lap2 (S : CovariantTensor n 2) (j k : Fin n) :
    roughLaplacian (christoffel g) (inverseMetric g) S ![j, k] =
      lap2 g (fun p q => S ![p, q]) j k := by
  funext z
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hc : (Fin.cons a (Fin.cons b ![j, k]) : Fin 4 → Fin n) = ![a, b, j, k] := rfl
  rw [hc, connectionDerivative_three, cov3]
  simp only [connectionDerivative_eq_cov2]
  rw [sub_sub, sub_sub, ← add_assoc]
  rfl

/-- The scalar curvature of a metric. -/
theorem scalarCurvature_eq_scal (hg : IsMetricOn g U) (hy : y ∈ U) :
    scalarCurvature g y = scal g y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  set φ : Space n →L[ℝ] ℝ := ∑ j, ricci g y (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1) • (EuclideanSpace.proj j : Space n →L[ℝ] ℝ) with hφ
  have h : ∀ w, g y (ricciEndomorphism g y (EuclideanSpace.single i 1)) w = φ w :=
    fun w => congrArg (· w) ((hg.isInvertible hy).self_apply_inverse φ)
  rw [coord_eq_sum_inverseMetric (hg.symm y) (hg.pos y hy) h]
  refine Finset.sum_congr rfl fun j _ => congrArg (inverseMetric g y i j * ·) ?_
  simp [hφ]
  rfl

/-- The Hessian of a function. -/
theorem hessian_eq_hess {f : Space n → ℝ} (hf : ContDiffAt ℝ 2 f y) (i j : Fin n) :
    hessian g f y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = hess g f i j y := by
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h : pd i (pd j f) y = fderiv ℝ (fderiv ℝ f) y (vec i) (vec j) :=
    (congrArg (· (vec i)) (hd.clm_apply (hasFDerivAt_const (vec j) y)).fderiv).trans (by simp)
  rw [hess, cov1, h, hessian, fderiv_apply_eq_sum f y]
  rfl

end Published3.Riemannian.IndexNotation
