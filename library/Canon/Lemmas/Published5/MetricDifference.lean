/-
The covariant derivatives of a multiple of the metric.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility

/-!
# Multiples of the metric as tensors

* `Published5.compSq_covIter_smul_gram`: the squared norms of the tensor `c g` and of its covariant
  derivatives, for the norm and the covariant derivative of the metric `g`, are `c² n` and `0`.
-/

open scoped ContDiff Topology
open Set Filter

namespace Published5

open Riemannian Riemannian.Coord

variable {n m : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The covariant derivative of a tensor that vanishes on an open set vanishes there. -/
theorem cov_eq_zero (hU : IsOpen U) {S : Comp n m} (hS : ∀ a, ∀ y ∈ U, S a y = 0)
    (a : Fin (m + 1) → Fin n) (hy : y ∈ U) : cov g S a y = 0 := by
  have h0 : S (Fin.tail a) =ᶠ[𝓝 y] fun _ => 0 := eventually_of_mem (hU.mem_nhds hy) (hS _)
  simp [cov, pd, h0.fderiv_eq, hS _ y hy]

/-- The squared norm of the metric is the dimension. -/
theorem tensorInner_gram (hg : IsMetricOn g U) (hy : y ∈ U) :
    tensorInner g (fun i j z => gram g z i j) (fun i j z => gram g z i j) y = n := by
  have h1 (i j l : Fin n) : ∑ k, ginv g i k y * ginv g j l y * (gram g y i j * gram g y k l) =
      if i = l then gram g y i j * ginv g j l y else 0 := by
    rw [← mul_boole, ← sum_ginv_mul_gram hg hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  calc tensorInner g (fun i j z => gram g z i j) (fun i j z => gram g z i j) y
      = ∑ i, ∑ j, ∑ l, ∑ k, ginv g i k y * ginv g j l y * (gram g y i j * gram g y k l) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i : Fin n, 1 := Finset.sum_congr rfl fun i _ => by
        simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, if_true, sum_gram_mul_ginv hg hy]
    _ = n := by simp

/-- Multiples of the metric are parallel. -/
theorem covIter_succ_smul_gram (hg : IsMetricOn g U) (c : ℝ) : ∀ (k : ℕ) a, ∀ y ∈ U,
    covIter g (k + 1) (fun a z => c * gram g z (a 0) (a 1) : Comp n 2) a y = 0
  | 0 => fun (a : Fin 3 → Fin n) y hy => by
    have hd : DifferentiableAt ℝ (fun z => gram g z (a 1) (a 2)) y :=
      differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gram hg _ _) hy
    have h : cov g (fun a z => c * gram g z (a 0) (a 1) : Comp n 2) a y =
        c * cov2 g (fun i j z => gram g z i j) (a 0) (a 1) (a 2) y := by
      simp [cov, cov2, pd_const_mul hd, Fin.tail, Fin.sum_univ_two, mul_sub, mul_add,
        Finset.mul_sum,
        mul_left_comm, sub_sub]
    exact h.trans (by rw [cov2_gram hg hy, mul_zero])
  | k + 1 => fun a _ => cov_eq_zero hg.isOpen (covIter_succ_smul_gram hg c k) a

/-- The squared norms of a multiple `c g` of the metric and of its covariant derivatives. -/
theorem compSq_covIter_smul_gram (hg : IsMetricOn g U) (c : ℝ) (hy : y ∈ U) (k : ℕ) :
    compSq g (covIter g k (fun a z => c * gram g z (a 0) (a 1) : Comp n 2)) y =
      if k = 0 then c ^ 2 * n else 0 := by
  cases k with
  | zero =>
    rw [if_pos rfl, ← tensorInner_gram hg hy, compSq, covIter,
      compInner_two g (fun i j z => c * gram g z i j) (fun i j z => c * gram g z i j)]
    simp only [tensorInner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  | succ k =>
    rw [if_neg k.succ_ne_zero]
    simp [compSq, compInner, covIter_succ_smul_gram hg c k _ y hy]

end Published5
