/-
Symmetries of the curvature, Ricci identity and contracted Bianchi identity in index notation.
-/
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility
import Canon.Lemmas.Riemannian.Coordinate.SecondBianchi
import Canon.Lemmas.Riemannian.CurvatureNaturality

/-!
# Curvature identities in index notation

* `Riemannian.Coord.cov2_commute`: the Ricci identity on one-tensors.
* `Riemannian.Coord.sum_riem_gram_swap`, `Riemannian.Coord.sum_riem_gram_pair`,
  `Riemannian.Coord.riem_first_bianchi`, `Riemannian.Coord.ric_symm`: symmetries of the curvature.
* `Riemannian.Coord.covRiem`, `Riemannian.Coord.covRiem_second_bianchi`.
* `Riemannian.Coord.contracted_bianchi`: `∇^i R_ij = ½ ∂_j R`.
-/

open scoped ContDiff Topology

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The Ricci identity: second covariant derivatives of a one-tensor commute up to curvature. -/
theorem cov2_commute (hg : IsMetricOn g U) (hy : y ∈ U) {a : Fin n → Space n → ℝ}
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (i j k : Fin n) :
    cov2 g (cov1 g a) i j k y - cov2 g (cov1 g a) j i k y = -∑ l, riem g i j k l y * a l y := by
  have hd : ∀ p q r : Fin n, DifferentiableAt ℝ (gamma g r p q) y := fun p q r =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gamma hg r p q) hy
  have hda : ∀ p, DifferentiableAt ℝ (a p) y := fun p =>
    differentiableAt_of_contDiffOn hg.isOpen (ha p) hy
  have hdp : ∀ p q, DifferentiableAt ℝ (pd p (a q)) y := fun p q =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_pd hg.isOpen (ha q) p) hy
  have e : ∀ p q r : Fin n, pd p (cov1 g a q r) y = pd p (pd q (a r)) y
      - ∑ l, (pd p (gamma g l q r) y * a l y + gamma g l q r y * pd p (a l) y) := fun p q r => by
    rw [show cov1 g a q r = fun z => pd q (a r) z - ∑ l, gamma g l q r z * a l z from rfl,
      pd_sub (h := fun z => ∑ l, gamma g l q r z * a l z) (hdp q r)
        (DifferentiableAt.fun_sum fun l _ => (hd q r l).mul (hda l)),
      pd_sum (F := fun l z => gamma g l q r z * a l z) _ fun l _ => (hd q r l).mul (hda l)]
    simp only [fun l => pd_mul (hd q r l) (hda l) p]
  have hmix : ∀ p q r : Fin n, ∑ m, gamma g m p r y * cov1 g a q m y =
      ∑ m, gamma g m p r y * pd q (a m) y
        - ∑ l, (∑ m, gamma g l q m y * gamma g m p r y) * a l y := fun p q r => by
    simp only [cov1, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have hs : ∑ m, gamma g m j i y * cov1 g a m k y = ∑ m, gamma g m i j y * cov1 g a m k y :=
    Finset.sum_congr rfl fun m _ => by rw [gamma_symm hg y m j i]
  simp only [cov2, e, hmix, hs, riem_eq hg hy, Finset.sum_add_distrib, add_mul, sub_mul,
    Finset.sum_sub_distrib, pd_comm hg.isOpen (ha k) hy j i]
  ring

/-- The curvature components are antisymmetric in the first two indices. -/
theorem riem_swap (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (i j k l : Fin n) (y : Space n) :
    riem g i j k l y = -riem g j i k l y := by
  rw [riem, riem, curvature_swap g y (vec i) (vec j)]
  rfl

/-- The first Bianchi identity in components. -/
theorem riem_first_bianchi (hg : IsMetricOn g U) (i j k l : Fin n) (y : Space n) :
    riem g i j k l y + riem g j k i l y + riem g k i j l y = 0 := by
  have h := congrArg (fun x : Space n => x l)
    (hg.curvature_first_bianchi y (vec i) (vec j) (vec k))
  simpa [riem] using h

/-- The metric applied to a curvature vector, in components. -/
theorem apply_curvature_vec (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n)
    (i j k l : Fin n) :
    g y (curvature g y (vec i) (vec j) (vec k)) (vec l) =
      ∑ m, riem g i j k m y * gram g y m l :=
  bilin_eq_sum (g y) _ (vec l)

/-- The lowered curvature components are antisymmetric in the last two indices. -/
theorem sum_riem_gram_swap (hg : IsMetricOn g U) (hy : y ∈ U) (i j k l : Fin n) :
    ∑ m, riem g i j k m y * gram g y m l = -∑ m, riem g i j l m y * gram g y m k := by
  rw [← apply_curvature_vec, ← apply_curvature_vec]
  exact hg.apply_curvature_swap hy _ _ _ _

/-- The lowered curvature components are symmetric in the two pairs of indices. -/
theorem sum_riem_gram_pair (hg : IsMetricOn g U) (hy : y ∈ U) (i j k l : Fin n) :
    ∑ m, riem g i j k m y * gram g y m l = ∑ m, riem g k l i m y * gram g y m j := by
  rw [← apply_curvature_vec, ← apply_curvature_vec]
  exact hg.apply_curvature_pair hy _ _ _ _

/-- The curvature components are recovered from the lowered ones. -/
theorem riem_eq_sum_lowered (hg : IsMetricOn g U) (hy : y ∈ U) (i j k l : Fin n) :
    riem g i j k l y = ∑ b, (∑ m, riem g i j k m y * gram g y m b) * ginv g b l y := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_gram_mul_ginv hg hy, sum_delta_mul]

/-- The curvature operators have trace zero. -/
theorem sum_riem_trace (hg : IsMetricOn g U) (hy : y ∈ U) (j k : Fin n) :
    ∑ i, riem g j k i i y = 0 := by
  set F : Fin n → Fin n → ℝ :=
    fun a b => (∑ m, riem g j k a m y * gram g y m b) * ginv g b a y with hF
  have h0 : ∀ a b, F a b = -F b a := fun a b => by
    simp only [hF]
    rw [sum_riem_gram_swap hg hy, ginv_symm hg y b a]
    ring
  have h : ∑ a, ∑ b, F a b = -∑ a, ∑ b, F a b := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h0 a b
  rw [Finset.sum_congr rfl fun i _ => riem_eq_sum_lowered hg hy j k i i]
  show ∑ a, ∑ b, F a b = 0
  linarith

/-- The Ricci tensor is symmetric. -/
theorem ric_symm (hg : IsMetricOn g U) (hy : y ∈ U) (j k : Fin n) :
    ric g j k y = ric g k j y := by
  have h : ∑ i, (riem g i j k i y + riem g j k i i y + riem g k i j i y) = 0 :=
    Finset.sum_eq_zero fun i _ => riem_first_bianchi hg i j k i y
  simp only [Finset.sum_add_distrib, sum_riem_trace hg hy,
    fun i => riem_swap g k i j i y, Finset.sum_neg_distrib] at h
  show ∑ i, riem g i j k i y = ∑ i, riem g i k j i y
  linarith

/-- Contracting the middle pair of the curvature with the inverse metric gives minus the Ricci
tensor with one index raised. -/
theorem sum_ginv_riem (hg : IsMetricOn g U) (hy : y ∈ U) (a b : Fin n) :
    ∑ j, ∑ k, ginv g j k y * riem g j a k b y = -∑ d, ginv g b d y * ric g d a y := by
  set L : Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun p q r s => ∑ m, riem g p q r m y * gram g y m s with hL
  have key : ∀ d, ∑ j, ∑ k, ginv g j k y * L j a k d = -ric g d a y := fun d => by
    have h1 : ∀ j k, L j a k d = L d k a j := fun j k => by
      have p1 : L j a k d = L k d j a := sum_riem_gram_pair hg hy j a k d
      have p2 : L k d j a = -L k d a j := sum_riem_gram_swap hg hy k d j a
      have p3 : L k d a j = -L d k a j := by
        simp only [hL, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ => by rw [riem_swap g k d a m y]; ring
      linarith
    simp only [h1]
    rw [Finset.sum_comm]
    show ∑ k, ∑ j, ginv g j k y * L d k a j = -∑ i, riem g i d a i y
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← riem_swap g d k a k y, riem_eq_sum_lowered hg hy d k a k]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [← Finset.sum_neg_distrib]
  calc ∑ j, ∑ k, ginv g j k y * riem g j a k b y
      = ∑ d, ginv g b d y * ∑ j, ∑ k, ginv g j k y * L j a k d := by
        rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
          rw [riem_eq_sum_lowered hg hy j a k b]]
        simp only [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [ginv_symm hg y d b]
        simp only [hL, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ d, -(ginv g b d y * ric g d a y) := by simp only [key, mul_neg]

/-- The covariant derivative `∇_a R_ijk^l` of the curvature tensor. -/
noncomputable def covRiem (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (a i j k l : Fin n)
    (y : Space n) : ℝ :=
  pd a (riem g i j k l) y - ∑ m, gamma g m a i y * riem g m j k l y
    - ∑ m, gamma g m a j y * riem g i m k l y - ∑ m, gamma g m a k y * riem g i j m l y
    + ∑ m, gamma g l a m y * riem g i j k m y

/-- The components of the covariant derivative of the curvature tensor. -/
theorem covCurvature_vec (hg : IsMetricOn g U) (hy : y ∈ U) (a i j k l : Fin n) :
    covCurvature g y (vec a) (vec i) (vec j) (vec k) l = covRiem g a i j k l y := by
  have hd : DifferentiableAt ℝ (fun z => curvature g z (vec i) (vec j) (vec k)) y := by
    refine differentiableAt_euclidean.2 fun q => ?_
    exact differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_riem hg i j k q) hy
  have hp : fderiv ℝ (fun z => curvature g z (vec i) (vec j) (vec k)) y (vec a) l
      = pd a (riem g i j k l) y :=
    ((congrArg (fun L : Space n →L[ℝ] ℝ => L (vec a))
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) l).hasFDerivAt.comp y
        hd.hasFDerivAt).fderiv)).symm
  have hg1 : christoffel g y (vec a) (curvature g y (vec i) (vec j) (vec k)) l =
      ∑ m, gamma g l a m y * riem g i j k m y := by
    conv_lhs => rw [← christoffelCLM_apply, ← sum_smul_vec (curvature g y (vec i) (vec j) (vec k))]
    simp [gamma, riem, mul_comm]
  have hc : ∀ p : Fin n, christoffel g y (vec a) (vec p) =
      ∑ m, gamma g m a p y • vec m := fun p => (sum_smul_vec _).symm
  have l1 : ∀ x : Space n, curvature g y x (vec j) (vec k) l = ∑ m, x m * riem g m j k l y :=
    fun x => by
    conv_lhs => rw [← sum_smul_vec x, ← curvatureLM_apply hg hy]
    simp [riem]
  have l2 : ∀ x : Space n, curvature g y (vec i) x (vec k) l = ∑ m, x m * riem g i m k l y :=
    fun x => by
    conv_lhs => rw [← sum_smul_vec x, ← curvatureLM_apply hg hy]
    simp [riem]
  have l3 : ∀ x : Space n, curvature g y (vec i) (vec j) x l = ∑ m, x m * riem g i j m l y :=
    fun x => by
    conv_lhs => rw [← sum_smul_vec x, ← curvatureLM_apply hg hy]
    simp [riem]
  simp only [covCurvature, covRiem, PiLp.add_apply, PiLp.sub_apply, hp, hg1, l1, l2, l3]
  simp only [gamma]
  ring

/-- The second Bianchi identity in components. -/
theorem covRiem_second_bianchi (hg : IsMetricOn g U) (hy : y ∈ U) (a i j k l : Fin n) :
    covRiem g a i j k l y + covRiem g i j a k l y + covRiem g j a i k l y = 0 := by
  have h := congrArg (fun x : Space n => x l)
    (hg.second_bianchi hy (vec a) (vec i) (vec j) (vec k))
  simpa [covCurvature_vec hg hy] using h

/-- The trace over the outer pair of `∇R` is the covariant derivative of the Ricci tensor. -/
theorem sum_covRiem (hg : IsMetricOn g U) (hy : y ∈ U) (a j k : Fin n) :
    ∑ i, covRiem g a i j k i y = cov2 g (ric g) a j k y := by
  have hd : ∀ i, DifferentiableAt ℝ (riem g i j k i) y := fun i =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_riem hg i j k i) hy
  have e1 : ∑ i, ∑ m, gamma g i a m y * riem g i j k m y =
      ∑ i, ∑ m, gamma g m a i y * riem g m j k i y := Finset.sum_comm
  have e2 : ∑ i, ∑ m, gamma g m a j y * riem g i m k i y = ∑ m, gamma g m a j y * ric g m k y := by
    simp only [ric, Finset.mul_sum]
    exact Finset.sum_comm
  have e3 : ∑ i, ∑ m, gamma g m a k y * riem g i j m i y = ∑ m, gamma g m a k y * ric g j m y := by
    simp only [ric, Finset.mul_sum]
    exact Finset.sum_comm
  have e0 : pd a (ric g j k) y = ∑ i, pd a (riem g i j k i) y :=
    pd_sum (F := fun i => riem g i j k i) _ (fun i _ => hd i) a
  simp only [covRiem, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, e3, cov2, e0]
  ring

/-- The covariant derivative of the curvature is antisymmetric in the first pair of indices. -/
theorem covRiem_swap (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (a i j k l : Fin n)
    (y : Space n) : covRiem g a i j k l y = -covRiem g a j i k l y := by
  have e : riem g i j k l = fun z => -riem g j i k l z := funext fun z => riem_swap g i j k l z
  have e1 : ∀ p q r : Fin n, riem g p q r l y = -riem g q p r l y := fun p q r =>
    riem_swap g p q r l y
  simp only [covRiem, e, pd_neg, fun m => e1 m j k, fun m => e1 i m k, fun m => e1 i j m,
    fun m => riem_swap g i j k m y, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Contracting `∇R` on the middle pair gives minus the covariant derivative of the raised Ricci
tensor. -/
theorem sum_ginv_covRiem (hg : IsMetricOn g U) (hy : y ∈ U) (i a b : Fin n) :
    ∑ j, ∑ k, ginv g j k y * covRiem g i j a k b y =
      -∑ d, ginv g b d y * cov2 g (ric g) i d a y := by
  have hd : ∀ p q, DifferentiableAt ℝ (riem g p a q b) y := fun p q =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_riem hg p a q b) hy
  have hd' : ∀ d, DifferentiableAt ℝ (fun z => ginv g b d z * ric g d a z) y := fun d =>
    (differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ginv hg b d) hy).mul
      (differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg d a) hy)
  have f1 : ∑ j, ∑ k, ginv g j k y * ∑ m, gamma g m i a y * riem g j m k b y =
      ∑ m, gamma g m i a y * ∑ j, ∑ k, ginv g j k y * riem g j m k b y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have f2 : ∑ j, ∑ k, ginv g j k y * ∑ m, gamma g b i m y * riem g j a k m y =
      ∑ m, gamma g b i m y * ∑ j, ∑ k, ginv g j k y * riem g j a k m y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hpd := pd_congr (y := y) (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy)
    fun z hz => sum_ginv_riem hg hz a b) i
  rw [pd_sum_ginv_mul hg hy hd, pd_neg] at hpd
  rw [sum_ginv_cov2_raise hg hy
    (fun d q => differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg d q) hy) i b a]
  simp only [covRiem, cov2, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, f1,
    f2, sum_ginv_riem hg hy, mul_neg, Finset.sum_neg_distrib] at hpd ⊢
  linarith

/-- **The contracted Bianchi identity** `∇^i R_ij = ½ ∂_j R`. -/
theorem contracted_bianchi (hg : IsMetricOn g U) (hy : y ∈ U) (a : Fin n) :
    ∑ i, ∑ l, ginv g i l y * cov2 g (ric g) i l a y = pd a (scal g) y / 2 := by
  have hr : ∀ p q, DifferentiableAt ℝ (ric g p q) y := fun p q =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg p q) hy
  have h0 : ∑ j, ∑ k, ginv g j k y *
      ∑ i, (covRiem g a i j k i y + covRiem g i j a k i y + covRiem g j a i k i y) = 0 := by
    simp [covRiem_second_bianchi hg hy]
  have t1 : ∑ j, ∑ k, ginv g j k y * ∑ i, covRiem g a i j k i y = pd a (scal g) y := by
    simp only [sum_covRiem hg hy]
    exact sum_ginv_cov2 hg hy hr a
  have t2 : ∑ j, ∑ k, ginv g j k y * ∑ i, covRiem g i j a k i y =
      -∑ i, ∑ l, ginv g i l y * cov2 g (ric g) i l a y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => sum_ginv_covRiem hg hy i a i
  have t3 : ∑ j, ∑ k, ginv g j k y * ∑ i, covRiem g j a i k i y =
      -∑ i, ∑ l, ginv g i l y * cov2 g (ric g) i l a y := by
    simp only [fun j k i => covRiem_swap g j a i k i y, Finset.sum_neg_distrib, sum_covRiem hg hy,
      mul_neg, fun j k => cov2_symm hg hy (fun z hz p q => ric_symm hg hz p q) j a k]
  simp only [Finset.sum_add_distrib, mul_add, t1, t2, t3] at h0
  linarith

end Coord

end Riemannian
