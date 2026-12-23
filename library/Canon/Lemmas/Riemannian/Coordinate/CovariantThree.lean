/-
Covariant derivatives of three-tensors and the Ricci identity for two-tensors, in index notation.
-/
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility

/-!
# Three-tensors and the Ricci identity for two-tensors

* `Riemannian.Coord.cov3`: the covariant derivative `∇_i F_abc`.
* `Riemannian.Coord.cov3_cov2_sub`: `∇_i ∇_j S_kl - ∇_j ∇_i S_kl` through the curvature.
* `Riemannian.Coord.sum_ginv_cov3`: contraction with the inverse metric commutes with `∇`.
-/

open scoped ContDiff Topology
open Finset

namespace Riemannian

namespace Coord

variable {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The covariant derivative `∇_i F_abc` of a three-tensor. -/
noncomputable def cov3 (F : Fin n → Fin n → Fin n → Space n → ℝ) (i a b c : Fin n)
    (y : Space n) : ℝ :=
  pd i (F a b c) y - ∑ k, gamma g k i a y * F k b c y - ∑ k, gamma g k i b y * F a k c y
    - ∑ k, gamma g k i c y * F a b k y

variable {g} {U : Set (Space n)} {y : Space n}

/-- The covariant derivative of a two-tensor smooth on `U` is smooth there. -/
theorem contDiffOn_cov2 (hg : IsMetricOn g U) {S : Fin n → Fin n → Space n → ℝ}
    (hS : ∀ a b, ContDiffOn ℝ ∞ (S a b) U) (i j l : Fin n) :
    ContDiffOn ℝ ∞ (cov2 g S i j l) U :=
  ((contDiffOn_pd hg.isOpen (hS j l) i).sub
    (ContDiffOn.sum fun k _ => (contDiffOn_gamma hg k i j).mul (hS k l))).sub
    (ContDiffOn.sum fun k _ => (contDiffOn_gamma hg k i l).mul (hS j k))

/-- The derivative of a sum of products with the Christoffel symbols. -/
theorem pd_sum_gamma_mul (hg : IsMetricOn g U) (hy : y ∈ U) {F : Fin n → Space n → ℝ}
    (hF : ∀ m, DifferentiableAt ℝ (F m) y) (i j k : Fin n) :
    pd i (fun z => ∑ m, gamma g m j k z * F m z) y =
      ∑ m, pd i (gamma g m j k) y * F m y + ∑ m, gamma g m j k y * pd i (F m) y := by
  have hd : ∀ m, DifferentiableAt ℝ (gamma g m j k) y := fun m =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gamma hg m j k) hy
  rw [pd_sum (F := fun m z => gamma g m j k z * F m z) _ fun m _ => (hd m).mul (hF m)]
  simp only [fun m => pd_mul (hd m) (hF m) i, sum_add_distrib]

/-- The Ricci identity for two-tensors. -/
theorem cov3_cov2_sub (hg : IsMetricOn g U) (hy : y ∈ U) {S : Fin n → Fin n → Space n → ℝ}
    (hS : ∀ a b, ContDiffOn ℝ ∞ (S a b) U) (i j k l : Fin n) :
    cov3 g (cov2 g S) i j k l y - cov3 g (cov2 g S) j i k l y =
      -∑ m, riem g i j k m y * S m l y - ∑ m, riem g i j l m y * S k m y := by
  have hd : ∀ a b, DifferentiableAt ℝ (S a b) y := fun a b =>
    differentiableAt_of_contDiffOn hg.isOpen (hS a b) hy
  have hg' : ∀ c a b, DifferentiableAt ℝ (gamma g c a b) y := fun c a b =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gamma hg c a b) hy
  have hp : ∀ a b, pd a (cov2 g S b k l) y = pd a (pd b (S k l)) y
      - (∑ m, pd a (gamma g m b k) y * S m l y + ∑ m, gamma g m b k y * pd a (S m l) y)
      - (∑ m, pd a (gamma g m b l) y * S k m y + ∑ m, gamma g m b l y * pd a (S k m) y) := by
    intro a b
    have h0 : DifferentiableAt ℝ (pd b (S k l)) y :=
      differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_pd hg.isOpen (hS k l) b) hy
    have h1 : DifferentiableAt ℝ (fun z => ∑ m, gamma g m b k z * S m l z) y :=
      DifferentiableAt.fun_sum fun m _ => (hg' m b k).mul (hd m l)
    have h2 : DifferentiableAt ℝ (fun z => ∑ m, gamma g m b l z * S k m z) y :=
      DifferentiableAt.fun_sum fun m _ => (hg' m b l).mul (hd k m)
    rw [← pd_sum_gamma_mul hg hy (fun m => hd m l) a b k,
      ← pd_sum_gamma_mul hg hy (fun m => hd k m) a b l]
    show pd a (fun z => pd b (S k l) z - ∑ m, gamma g m b k z * S m l z
      - ∑ m, gamma g m b l z * S k m z) y = _
    rw [pd_sub (h0.fun_sub h1) h2, pd_sub h0 h1]
  have hs : ∑ m, gamma g m i j y * cov2 g S m k l y = ∑ m, gamma g m j i y * cov2 g S m k l y :=
    sum_congr rfl fun m _ => by rw [gamma_symm hg y m i j]
  have hq : ∀ a b c : Fin n, ∑ m, gamma g m a b y * cov2 g S c m l y =
      ∑ m, gamma g m a b y * pd c (S m l) y
        - ∑ m, (∑ p, gamma g m c p y * gamma g p a b y) * S m l y
        - ∑ m, ∑ p, gamma g m a b y * gamma g p c l y * S m p y := by
    intro a b c
    have e : ∑ m, gamma g m a b y * ∑ p, gamma g p c m y * S p l y =
        ∑ m, (∑ p, gamma g m c p y * gamma g p a b y) * S m l y := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
    simp only [cov2, mul_sub, sum_sub_distrib]
    rw [e]
    simp only [mul_sum, mul_assoc]
  have hr : ∀ a b c : Fin n, ∑ m, gamma g m a b y * cov2 g S c k m y =
      ∑ m, gamma g m a b y * pd c (S k m) y
        - ∑ m, ∑ p, gamma g m c k y * gamma g p a b y * S m p y
        - ∑ m, (∑ p, gamma g m c p y * gamma g p a b y) * S k m y := by
    intro a b c
    have e : ∑ m, gamma g m a b y * ∑ p, gamma g p c m y * S k p y =
        ∑ m, (∑ p, gamma g m c p y * gamma g p a b y) * S k m y := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
    have e' : ∑ m, gamma g m a b y * ∑ p, gamma g p c k y * S p m y =
        ∑ m, ∑ p, gamma g m c k y * gamma g p a b y * S m p y := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
    simp only [cov2, mul_sub, sum_sub_distrib]
    rw [e, e']
  simp only [cov3, hp, hs, hq, hr, riem_eq hg hy, add_mul, sub_mul, sum_add_distrib,
    sum_sub_distrib, pd_comm hg.isOpen (hS k l) hy i j]
  ring

/-- Contracting the last two indices of a three-tensor with the inverse metric commutes with
covariant differentiation. -/
theorem sum_ginv_cov3 (hg : IsMetricOn g U) (hy : y ∈ U)
    {F : Fin n → Fin n → Fin n → Space n → ℝ} (hF : ∀ a b c, DifferentiableAt ℝ (F a b c) y)
    (i a : Fin n) :
    ∑ b, ∑ c, ginv g b c y * cov3 g F i a b c y =
      cov1 g (fun a z => ∑ b, ∑ c, ginv g b c z * F a b c z) i a y := by
  have e : ∀ b c, cov3 g F i a b c y =
      cov2 g (fun b c => F a b c) i b c y - ∑ m, gamma g m i a y * F m b c y := fun b c => by
    simp only [cov3, cov2]
    ring
  have e2 : ∑ b, ∑ c, ginv g b c y * ∑ m, gamma g m i a y * F m b c y =
      ∑ m, gamma g m i a y * ∑ b, ∑ c, ginv g b c y * F m b c y := by
    simp only [mul_sum]
    rw [sum_congr rfl fun b _ => sum_comm, sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  simp only [e, mul_sub, sum_sub_distrib, e2, cov1]
  rw [pd_sum_ginv_mul hg hy (S := fun b c => F a b c) (fun b c => hF a b c) i]

end Coord

end Riemannian
