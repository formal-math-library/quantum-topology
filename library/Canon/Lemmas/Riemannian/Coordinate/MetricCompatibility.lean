/-
The metric is parallel, in index notation.
-/
import Canon.Lemmas.Riemannian.Coordinate.PartialDeriv

/-!
# The metric and its inverse are parallel

* `Riemannian.Coord.pd_gram`, `Riemannian.Coord.cov2_gram`: `∇g = 0`.
* `Riemannian.Coord.pd_ginv`: the derivative of the inverse metric through the Christoffel symbols.
* `Riemannian.Coord.sum_ginv_cov2`: the derivative of a trace is the trace of `∇`.
* `Riemannian.Coord.sum_ginv_cov2_raise`: raising an index commutes with `∇`.
-/

open scoped ContDiff Topology
open Matrix

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The partial derivatives of the metric in terms of the Christoffel symbols. -/
theorem pd_gram (hg : IsMetricOn g U) (hy : y ∈ U) (i j k : Fin n) :
    pd i (fun z => gram g z j k) y =
      ∑ l, gamma g l i j y * gram g y l k + ∑ l, gamma g l i k y * gram g y j l := by
  have hd := (hg.contDiffAt hy).differentiableAt (by simp)
  have e : ∀ (a : Space n) (b : Fin n), g y a (vec b) = ∑ l, a l * gram g y l b := fun a b =>
    bilin_eq_sum (g y) a (vec b)
  show fderiv ℝ (fun z => g z (vec j) (vec k)) y (vec i) = _
  rw [fderiv_bilin_apply hd, fderiv_eq_christoffel hg.symm
    (hg.isInvertible hy), hg.symm y (vec j), e, e]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [gram_symm hg y j l]; rfl

/-- The covariant derivative of the metric is zero. -/
theorem cov2_gram (hg : IsMetricOn g U) (hy : y ∈ U) (i j k : Fin n) :
    cov2 g (fun a b z => gram g z a b) i j k y = 0 := by
  rw [cov2, pd_gram hg hy]
  ring

/-- The derivative of the inverse metric in terms of the Christoffel symbols. -/
theorem pd_ginv (hg : IsMetricOn g U) (hy : y ∈ U) (i a b : Fin n) :
    pd i (ginv g a b) y =
      -∑ m, gamma g a i m y * ginv g m b y - ∑ m, gamma g b i m y * ginv g a m y := by
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q => ginv g p q y with hA
  set B := gram g y with hB
  set dA : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q => pd i (ginv g p q) y with hdA
  set G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q => gamma g p i q y with hG
  have h0 : dA * B + A * (Gᵀ * B + B * G) = 0 := by
    ext p q
    have hd : ∀ k, DifferentiableAt ℝ (ginv g p k) y ∧
        DifferentiableAt ℝ (fun z => gram g z k q) y := fun k =>
      ⟨differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ginv hg p k) hy,
        differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gram hg k q) hy⟩
    have h := pd_congr (y := y) (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy)
      fun z hz => sum_ginv_mul_gram hg hz p q) i
    rw [pd_const, pd_sum (F := fun k z => ginv g p k z * gram g z k q) _
      fun k _ => (hd k).1.mul (hd k).2] at h
    simp only [fun k => pd_mul (hd k).1 (hd k).2 i, pd_gram hg hy, Finset.sum_add_distrib] at h
    simpa [Matrix.add_apply, Matrix.mul_apply, hA, hB, hdA, hG, Matrix.transpose_apply,
      mul_add, Finset.sum_add_distrib, mul_comm] using h
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 (det_gram_pos hg hy).ne'
  have hAB : A * B = 1 := Matrix.nonsing_inv_mul B hu
  have hBA : B * A = 1 := Matrix.mul_nonsing_inv B hu
  have h1 : dA + (A * Gᵀ + G * A) = 0 := by
    have := congrArg (· * A) h0
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.zero_mul, Matrix.mul_assoc, hBA,
      Matrix.mul_one] at this
    rwa [← Matrix.mul_assoc A B (G * A), hAB, Matrix.one_mul] at this
  have := congrFun (congrFun h1 a) b
  simp [Matrix.add_apply, Matrix.mul_apply, hA, hdA, hG, Matrix.transpose_apply] at this
  rw [show ∑ m, gamma g b i m y * ginv g a m y = ∑ m, ginv g a m y * gamma g b i m y from
    Finset.sum_congr rfl fun m _ => mul_comm _ _]
  linarith

/-- In a triple sum the first and the last variable may be exchanged. -/
theorem sum_comm_first_last (F : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]

/-- The derivative of a full contraction with the inverse metric: the symbols move from the
inverse metric to the two indices that are contracted. -/
theorem pd_sum_ginv_mul (hg : IsMetricOn g U) (hy : y ∈ U) {S : Fin n → Fin n → Space n → ℝ}
    (hS : ∀ j k, DifferentiableAt ℝ (S j k) y) (i : Fin n) :
    pd i (fun z => ∑ j, ∑ k, ginv g j k z * S j k z) y =
      ∑ j, ∑ k, ginv g j k y * cov2 g S i j k y := by
  have hd : ∀ j k, DifferentiableAt ℝ (ginv g j k) y := fun j k =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ginv hg j k) hy
  have e1 : ∑ j, ∑ k, (∑ m, gamma g j i m y * ginv g m k y) * S j k y =
      ∑ j, ∑ k, ginv g j k y * ∑ m, gamma g m i j y * S m k y := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm_first_last]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun m _ => by ring
  have e2 : ∑ j, ∑ k, (∑ m, gamma g k i m y * ginv g j m y) * S j k y =
      ∑ j, ∑ k, ginv g j k y * ∑ m, gamma g m i k y * S j m y := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  rw [pd_sum (F := fun j z => ∑ k, ginv g j k z * S j k z) _
    fun j _ => DifferentiableAt.fun_sum fun k _ => (hd j k).mul (hS j k)]
  simp only [fun j => pd_sum (F := fun k z => ginv g j k z * S j k z) Finset.univ
    (fun k _ => (hd j k).mul (hS j k)) i, fun j k => pd_mul (hd j k) (hS j k) i, pd_ginv hg hy,
    cov2, sub_mul, neg_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, e1, e2]
  ring

/-- The trace of the covariant derivative of a two-tensor is the derivative of its trace. -/
theorem sum_ginv_cov2 (hg : IsMetricOn g U) (hy : y ∈ U) {S : Fin n → Fin n → Space n → ℝ}
    (hS : ∀ j k, DifferentiableAt ℝ (S j k) y) (i : Fin n) :
    ∑ j, ∑ k, ginv g j k y * cov2 g S i j k y =
      pd i (fun z => ∑ j, ∑ k, ginv g j k z * S j k z) y :=
  (pd_sum_ginv_mul hg hy hS i).symm

/-- Raising the first index of a two-tensor commutes with covariant differentiation. -/
theorem sum_ginv_cov2_raise (hg : IsMetricOn g U) (hy : y ∈ U)
    {S : Fin n → Fin n → Space n → ℝ} (hS : ∀ j k, DifferentiableAt ℝ (S j k) y) (i b a : Fin n) :
    ∑ d, ginv g b d y * cov2 g S i d a y =
      pd i (fun z => ∑ d, ginv g b d z * S d a z) y
        - ∑ m, gamma g m i a y * (∑ d, ginv g b d y * S d m y)
        + ∑ m, gamma g b i m y * (∑ d, ginv g m d y * S d a y) := by
  have hd : ∀ d, DifferentiableAt ℝ (ginv g b d) y := fun d =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ginv hg b d) hy
  have e1 : ∑ d, (∑ m, gamma g b i m y * ginv g m d y) * S d a y =
      ∑ m, gamma g b i m y * (∑ d, ginv g m d y * S d a y) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by ring
  have e2 : ∑ d, (∑ m, gamma g d i m y * ginv g b m y) * S d a y =
      ∑ d, ginv g b d y * ∑ m, gamma g m i d y * S m a y := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by ring
  have e3 : ∑ d, ginv g b d y * ∑ m, gamma g m i a y * S d m y =
      ∑ m, gamma g m i a y * (∑ d, ginv g b d y * S d m y) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by ring
  rw [pd_sum (F := fun d z => ginv g b d z * S d a z) _ fun d _ => (hd d).mul (hS d a)]
  simp only [fun d => pd_mul (hd d) (hS d a) i, pd_ginv hg hy, cov2, sub_mul, neg_mul, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, e1, e2, e3]
  ring

/-- The covariant derivative of a two-tensor that is symmetric on `U` is symmetric in the two
indices of the tensor. -/
theorem cov2_symm (hg : IsMetricOn g U) (hy : y ∈ U) {S : Fin n → Fin n → Space n → ℝ}
    (hS : ∀ z ∈ U, ∀ j k, S j k z = S k j z) (i j k : Fin n) :
    cov2 g S i j k y = cov2 g S i k j y := by
  have h1 : pd i (S j k) y = pd i (S k j) y :=
    pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => hS z hz j k) i
  have h2 : ∀ p q : Fin n, ∑ m, gamma g m i p y * S m q y = ∑ m, gamma g m i p y * S q m y :=
    fun p q => Finset.sum_congr rfl fun m _ => by rw [hS y hy m q]
  simp only [cov2, h1, h2]
  ring

end Coord

end Riemannian
