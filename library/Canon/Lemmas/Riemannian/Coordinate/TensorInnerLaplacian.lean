/-
The Laplacian of the squared norm of a two-tensor.
-/
import Canon.Lemmas.Riemannian.Coordinate.CovariantThree
import Canon.Lemmas.Riemannian.Coordinate.RicciVariation
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree

/-!
# The Laplacian of `|S|²` for a two-tensor

* `Riemannian.Coord.pd_tensorInner`: the derivative of an inner product of two-tensors.
* `Riemannian.Coord.lap_tensorInner_self`: `Δ|S|² = 2⟨ΔS, S⟩ + 2|∇S|²`.
* `Riemannian.Coord.sum_ginv_tensorInner_mul_le`: the inequality of Kato,
  `g^ab ⟨D_a, S⟩⟨D_b, S⟩ ≤ |S|² |D|²`.
-/

open scoped ContDiff Topology
open Finset

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {S T : Fin n → Fin n → Space n → ℝ}

/-- The squared norm `g^ab ⟨D_a, D_b⟩` of a family of two-tensors indexed by a covector slot. -/
noncomputable def gradTensorSq (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (D : Fin n → Fin n → Fin n → Space n → ℝ) (y : Space n) : ℝ :=
  ∑ a, ∑ b, ginv g a b y * tensorInner g (D a) (D b) y

/-- The inner product of two-tensors is symmetric. -/
theorem tensorInner_symm (hg : IsMetricOn g U) (S T : Fin n → Fin n → Space n → ℝ) (y : Space n) :
    tensorInner g S T y = tensorInner g T S y := by
  have e : ∀ i j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * (S i j y * T k l y) =
      ∑ k, ∑ l, ginv g k i y * ginv g l j y * (T k l y * S i j y) := fun i j =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
      rw [ginv_symm hg y i k, ginv_symm hg y j l]; ring
  simp only [tensorInner, e]
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]

/-- The inner product of smooth two-tensors is smooth. -/
theorem contDiffOn_tensorInner (hg : IsMetricOn g U) (hS : ∀ a b, ContDiffOn ℝ ∞ (S a b) U)
    (hT : ∀ a b, ContDiffOn ℝ ∞ (T a b) U) : ContDiffOn ℝ ∞ (tensorInner g S T) U :=
  ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
    ContDiffOn.sum fun _ _ =>
      ((contDiffOn_ginv hg _ _).mul (contDiffOn_ginv hg _ _)).mul ((hS _ _).mul (hT _ _))

/-- The covariant derivative of a product of two-tensors, contracted in the middle slots. -/
theorem pd_tensorInner (hg : IsMetricOn g U) (hy : y ∈ U)
    (hS : ∀ a b, DifferentiableAt ℝ (S a b) y) (hT : ∀ a b, DifferentiableAt ℝ (T a b) y)
    (a : Fin n) :
    pd a (tensorInner g S T) y =
      tensorInner g (cov2 g S a) T y + tensorInner g S (cov2 g T a) y := by
  have hd : ∀ p q, DifferentiableAt ℝ (ginv g p q) y := fun p q =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ginv hg p q) hy
  set W : Fin n → Fin n → Space n → ℝ :=
    fun i k z => ∑ j, ∑ l, ginv g j l z * (S i j z * T k l z) with hW
  have hWd : ∀ i k, DifferentiableAt ℝ (W i k) y := fun i k =>
    DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun l _ =>
      (hd j l).mul ((hS i j).mul (hT k l))
  have hrw : ∀ z, tensorInner g S T z = ∑ i, ∑ k, ginv g i k z * W i k z := fun z => by
    simp only [tensorInner, hW, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  have hC : ∀ i k, cov2 g W a i k y = ∑ j, ∑ l, ginv g j l y *
      (cov2 g S a i j y * T k l y + S i j y * cov2 g T a k l y) := by
    intro i k
    have hp : pd a (W i k) y = ∑ j, ∑ l, ginv g j l y *
        cov2 g (fun j l z => S i j z * T k l z) a j l y :=
      pd_sum_ginv_mul hg hy (fun j l => (hS i j).mul (hT k l)) a
    have e1 : ∑ m, gamma g m a i y * W m k y =
        ∑ j, ∑ l, ginv g j l y * ((∑ m, gamma g m a i y * S m j y) * T k l y) := by
      simp only [hW, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring
    have e2 : ∑ m, gamma g m a k y * W i m y =
        ∑ j, ∑ l, ginv g j l y * (S i j y * ∑ m, gamma g m a k y * T m l y) := by
      simp only [hW, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring
    rw [cov2, hp, e1, e2]
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    have f1 : ∑ m, gamma g m a j y * (S i m y * T k l y) =
        (∑ m, gamma g m a j y * S i m y) * T k l y := by
      rw [sum_mul]; exact sum_congr rfl fun m _ => by ring
    have f2 : ∑ m, gamma g m a l y * (S i j y * T k m y) =
        S i j y * ∑ m, gamma g m a l y * T k m y := by
      rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    simp only [cov2, pd_mul (hS i j) (hT k l), f1, f2]
    ring
  rw [pd_congr (Filter.Eventually.of_forall hrw) a, pd_sum_ginv_mul hg hy hWd a]
  simp only [hC, tensorInner, mul_add, mul_sum, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

/-- The derivative of a squared norm. -/
theorem pd_tensorInner_self (hg : IsMetricOn g U) (hy : y ∈ U)
    (hS : ∀ a b, DifferentiableAt ℝ (S a b) y) (a : Fin n) :
    pd a (tensorInner g S S) y = 2 * tensorInner g (cov2 g S a) S y := by
  rw [pd_tensorInner hg hy hS hS, tensorInner_symm hg S]
  ring

/-- The inner product is linear in the first two-tensor. -/
theorem tensorInner_sum_smul_left {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (D : ι → Fin n → Fin n → Space n → ℝ) (T : Fin n → Fin n → Space n → ℝ) (y : Space n) :
    tensorInner g (fun i j z => ∑ m ∈ s, c m * D m i j z) T y =
      ∑ m ∈ s, c m * tensorInner g (D m) T y := by
  simp only [tensorInner, sum_mul, mul_sum]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_comm,
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm,
    sum_congr rfl fun i _ => sum_comm, sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

/-- **The Laplacian of a squared norm.** -/
theorem lap_tensorInner_self (hg : IsMetricOn g U) (hy : y ∈ U)
    (hS : ∀ a b, ContDiffOn ℝ ∞ (S a b) U) :
    lap g (tensorInner g S S) y =
      2 * tensorInner g (lap2 g S) S y + 2 * gradTensorSq g (cov2 g S) y := by
  have hd : ∀ {h : Space n → ℝ}, ContDiffOn ℝ ∞ h U → ∀ z ∈ U, DifferentiableAt ℝ h z :=
    fun hh z hz => differentiableAt_of_contDiffOn hg.isOpen hh hz
  have hC := contDiffOn_cov2 hg hS
  have h1 : ∀ l, ∀ z ∈ U, pd l (tensorInner g S S) z = 2 * tensorInner g (cov2 g S l) S z :=
    fun l z hz => pd_tensorInner_self hg hz (fun a b => hd (hS a b) z hz) l
  have h2 : ∀ i l, pd i (pd l (tensorInner g S S)) y =
      2 * (tensorInner g (cov2 g (cov2 g S l) i) S y
        + tensorInner g (cov2 g S l) (cov2 g S i) y) := fun i l => by
    rw [pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) (h1 l)) i,
      pd_const_mul (hd (contDiffOn_tensorInner hg (hC l) hS) y hy),
      pd_tensorInner hg hy (fun a b => hd (hC l a b) y hy) (fun a b => hd (hS a b) y hy)]
  have h3 : ∀ i l a b, cov3 g (cov2 g S) i l a b y =
      cov2 g (cov2 g S l) i a b y - ∑ m, gamma g m i l y * cov2 g S m a b y := fun i l a b => by
    simp only [cov3, cov2]
    ring
  have key : ∀ i l, hess g (tensorInner g S S) i l y =
      2 * tensorInner g (fun a b z => cov3 g (cov2 g S) i l a b z) S y
        + 2 * tensorInner g (cov2 g S l) (cov2 g S i) y := fun i l => by
    have e1 : ∑ k, gamma g k i l y * pd k (tensorInner g S S) y =
        2 * tensorInner g (fun a b z => ∑ m, gamma g m i l y * cov2 g S m a b z) S y := by
      rw [tensorInner_sum_smul_left univ (fun m => gamma g m i l y) (fun m => cov2 g S m), mul_sum]
      exact sum_congr rfl fun m _ => by rw [h1 m y hy]; ring
    rw [hess, cov1, h2, e1]
    simp only [tensorInner, h3, sub_mul, mul_sub, sum_sub_distrib]
    ring
  have e2 : tensorInner g (lap2 g S) S y =
      ∑ i, ∑ l, ginv g i l y * tensorInner g (fun a b z => cov3 g (cov2 g S) i l a b z) S y := by
    have h := tensorInner_sum_smul_left (g := g) (y := y) (univ : Finset (Fin n × Fin n))
      (fun p => ginv g p.1 p.2 y) (fun p => fun a b z => cov3 g (cov2 g S) p.1 p.2 a b z) S
    simp only [Fintype.sum_prod_type] at h
    rw [← h]
    rfl
  have e3 : gradTensorSq g (cov2 g S) y =
      ∑ i, ∑ l, ginv g i l y * tensorInner g (cov2 g S l) (cov2 g S i) y :=
    sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [tensorInner_symm hg (cov2 g S l)]
  simp only [lap, key, e2, e3, mul_add, mul_sum, sum_add_distrib]
  congr 1 <;> exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

/-- The squared norm of a covariant derivative is nonnegative. -/
theorem gradTensorSq_nonneg (hg : IsMetricOn g U) (hy : y ∈ U)
    (D : Fin n → Fin n → Fin n → Space n → ℝ) : 0 ≤ gradTensorSq g D y := by
  obtain ⟨m, w, hw, hsq⟩ := exists_tensorInner_eq_sum_sq hg hy
  have key : gradTensorSq g D y =
      ∑ p, tensorInner g (fun i j z => ∑ a, w p a * D a i j z)
        (fun i j z => ∑ b, w p b * D b i j z) y := by
    have hl : ∀ (p : Fin m) (T : Fin n → Fin n → Space n → ℝ),
        tensorInner g (fun i j z => ∑ a, w p a * D a i j z) T y =
          ∑ a, w p a * tensorInner g (D a) T y :=
      fun p T => tensorInner_sum_smul_left univ (fun a => w p a) D T y
    simp only [hl, tensorInner_symm hg (D _) fun i j z => ∑ b, w _ b * D b i j z, gradTensorSq,
      hw, sum_mul, mul_sum]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [tensorInner_symm hg (D b)]; ring
  rw [key]
  refine sum_nonneg fun p _ => ?_
  rw [hsq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- **The inequality of Kato** in the form `g^ab ⟨D_a, S⟩⟨D_b, S⟩ ≤ |S|² |D|²`. -/
theorem sum_ginv_tensorInner_mul_le (hg : IsMetricOn g U) (hy : y ∈ U)
    (D : Fin n → Fin n → Fin n → Space n → ℝ) (S : Fin n → Fin n → Space n → ℝ) :
    ∑ a, ∑ b, ginv g a b y * (tensorInner g (D a) S y * tensorInner g (D b) S y) ≤
      tensorInner g S S y * gradTensorSq g D y := by
  have hsq' : ∀ T : Fin n → Fin n → Space n → ℝ, 0 ≤ tensorInner g T T y := fun T => by
    obtain ⟨m, w, -, hsq⟩ := exists_tensorInner_eq_sum_sq hg hy
    rw [hsq]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  set N := tensorInner g S S y with hN
  have hN0 : 0 ≤ N := hsq' S
  rcases eq_or_lt_of_le hN0 with h0 | h0
  · have hz : ∀ T, tensorInner g T S y = 0 := fun T => by
      by_contra hne
      set x := tensorInner g T S y with hx
      set r := (tensorInner g T T y + 1) / (2 * x) with hr
      have h := hsq' (fun i j z => T i j z - r * S i j z)
      have e : tensorInner g (fun i j z => T i j z - r * S i j z)
          (fun i j z => T i j z - r * S i j z) y = tensorInner g T T y - r * x
            - r * tensorInner g S T y + r * r * N := by
        simp only [hx, hN, tensorInner, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
          sum_congr rfl fun l _ => by ring
      rw [e, tensorInner_symm hg S T, ← hx, ← h0,
        show r * x = (tensorInner g T T y + 1) / 2 by rw [hr]; field_simp] at h
      linarith
    simp [hz, ← h0]
  · -- project away the component along `S`
    set c : Fin n → ℝ := fun a => tensorInner g (D a) S y / N with hc
    have h := gradTensorSq_nonneg hg hy (fun a i j z => D a i j z - c a * S i j z)
    have e : ∀ a b, tensorInner g (fun i j z => D a i j z - c a * S i j z)
        (fun i j z => D b i j z - c b * S i j z) y =
        tensorInner g (D a) (D b) y - c b * tensorInner g (D a) S y
          - c a * tensorInner g S (D b) y + c a * c b * N := fun a b => by
      simp only [hN, tensorInner, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
        sum_congr rfl fun l _ => by ring
    have h' : N * ∑ a, ∑ b, ginv g a b y * (tensorInner g (fun i j z => D a i j z - c a * S i j z)
        (fun i j z => D b i j z - c b * S i j z) y) =
        N * gradTensorSq g D y -
          ∑ a, ∑ b, ginv g a b y * (tensorInner g (D a) S y * tensorInner g (D b) S y) := by
      simp only [gradTensorSq, e, tensorInner_symm hg S, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [hc]
      field_simp
      ring
    have h'' : 0 ≤ N * ∑ a, ∑ b, ginv g a b y * (tensorInner g
        (fun i j z => D a i j z - c a * S i j z) (fun i j z => D b i j z - c b * S i j z) y) :=
      mul_nonneg h0.le h
    linarith

end Coord

end Riemannian
