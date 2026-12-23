/-
The volume density and the Laplacian in divergence form.
-/
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility

/-!
# The volume density in index notation

* `Riemannian.Coord.hasFDerivWithinAt_det`: Jacobi's formula for the derivative of a determinant.
* `Riemannian.Coord.pd_volDensity`: the logarithmic derivative of `√(det g)` is the trace of the
  Christoffel symbols.
* `Riemannian.Coord.lap_eq_div`: `√(det g) Δf` is the divergence of `√(det g) g^{ij} ∂_j f`.
-/

open scoped ContDiff Topology
open Matrix

namespace Riemannian.Coord

/-- Jacobi's formula: the derivative of a determinant is the adjugate paired with the derivatives
of the entries. -/
theorem hasFDerivWithinAt_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : Type*} [Fintype m] [DecidableEq m] {A : X → Matrix m m ℝ} {A' : m → m → X →L[ℝ] ℝ}
    {s : Set X} {x : X} (hA : ∀ i j, HasFDerivWithinAt (fun z => A z i j) (A' i j) s x) :
    HasFDerivWithinAt (fun z => (A z).det) (∑ i, ∑ j, (A x).adjugate j i • A' i j) s x := by
  simp only [Matrix.det_apply']
  refine (HasFDerivWithinAt.fun_sum fun σ _ =>
    (HasFDerivWithinAt.finsetProd fun a _ => hA (σ a) a).const_mul _).congr_fderiv ?_
  ext v
  have e : ∀ a : m, ∑ i, (A x).adjugate a i * A' i a v =
      ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ b ∈ Finset.univ.erase a, A x (σ b) b) * A' (σ a) a v) := by
    intro a
    change ((A x).adjugate *ᵥ fun i => A' i a v) a = _
    rw [← cramer_eq_adjugate_mulVec, cramer_apply, det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
    congr 2
    · exact Finset.prod_congr rfl fun b hb => by
        simp [(Finset.mem_erase.1 hb).1]
    · simp
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ => (e a).symm, Finset.sum_comm]

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {f : Space n → ℝ}

/-- Tracing the inverse metric against the derivative of the metric gives twice the trace of the
Christoffel symbols. -/
theorem sum_ginv_pd_gram (hg : IsMetricOn g U) (hy : y ∈ U) (k : Fin n) :
    ∑ i, ∑ j, ginv g j i y * pd k (fun z => gram g z i j) y = 2 * ∑ l, gamma g l k l y := by
  simp only [pd_gram hg hy, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have e1 : ∑ i, ∑ j, ∑ l, ginv g j i y * (gamma g l k i y * gram g y l j) =
      ∑ l, gamma g l k l y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    calc ∑ l, ∑ j, ginv g j i y * (gamma g l k i y * gram g y l j)
        = ∑ l, (∑ j, gram g y l j * ginv g j i y) * gamma g l k i y := by
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      _ = gamma g i k i y := by simp [sum_gram_mul_ginv hg hy]
  have e2 : ∑ i, ∑ j, ∑ l, ginv g j i y * (gamma g l k j y * gram g y i l) =
      ∑ l, gamma g l k l y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    calc ∑ l, ∑ i, ginv g j i y * (gamma g l k j y * gram g y i l)
        = ∑ l, (∑ i, ginv g j i y * gram g y i l) * gamma g l k j y := by
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      _ = gamma g j k j y := by simp [sum_ginv_mul_gram hg hy]
  rw [e1, e2, ← Finset.mul_sum]
  ring

/-- The derivative of the volume density is the density times the trace of the Christoffel
symbols. -/
theorem pd_volDensity (hg : IsMetricOn g U) (hy : y ∈ U) (k : Fin n) :
    pd k (volDensity g) y = volDensity g y * ∑ l, gamma g l k l y := by
  have hpos := det_gram_pos hg hy
  have hd : ∀ i j, HasFDerivWithinAt (fun z => gram g z i j)
      (fderiv ℝ (fun z => gram g z i j) y) Set.univ y := fun i j =>
    (differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gram hg i j) hy).hasFDerivAt
      |>.hasFDerivWithinAt
  have hdet := hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_det (A := gram g) hd)
  show fderiv ℝ (fun z => √(gram g z).det) y (vec k) = _
  rw [(hdet.sqrt hpos.ne').fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have hadj : ∀ i j, (gram g y).adjugate j i = (gram g y).det * ginv g j i y := fun i j => by
    rw [ginv, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul]
  simp only [hadj, mul_assoc, ← Finset.mul_sum]
  rw [show ∑ i, ∑ j, ginv g j i y * fderiv ℝ (fun z => gram g z i j) y (vec k) =
    2 * ∑ l, gamma g l k l y from sum_ginv_pd_gram hg hy k, volDensity]
  have hs := Real.sq_sqrt hpos.le
  have := (Real.sqrt_pos.2 hpos).ne'
  field_simp
  rw [hs]

/-- The Laplacian in divergence form. -/
theorem lap_eq_div (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) :
    volDensity g y * lap g f y =
      ∑ i, pd i (fun z => volDensity g z * ∑ j, ginv g i j z * pd j f z) y := by
  have hdg : ∀ i j, DifferentiableAt ℝ (ginv g i j) y := fun i j =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ginv hg i j) hy
  have hdf : ∀ j, DifferentiableAt ℝ (pd j f) y := fun j =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_pd hg.isOpen hf j) hy
  have hdv : DifferentiableAt ℝ (volDensity g) y :=
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_volDensity hg) hy
  simp only [fun i => pd_mul (h := fun z => ∑ j, ginv g i j z * pd j f z) hdv
      (DifferentiableAt.fun_sum fun j _ => (hdg i j).mul (hdf j)) i,
    fun i => pd_sum (F := fun j z => ginv g i j z * pd j f z) Finset.univ
      (fun j _ => (hdg i j).mul (hdf j)) i,
    fun i j => pd_mul (hdg i j) (hdf j) i, pd_volDensity hg hy, pd_ginv hg hy, lap, hess, cov1]
  simp only [mul_sub, sub_mul, mul_add, neg_mul, mul_neg, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have e1 : ∑ i, ∑ j, ∑ m, volDensity g y * gamma g m i m y * (ginv g i j y * pd j f y) =
      ∑ i, ∑ j, ∑ m, volDensity g y * (gamma g i i m y * ginv g m j y * pd j f y) := by
    rw [sum_comm_first_last]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [gamma_symm hg y a a m]
    ring
  have e2 : ∑ i, ∑ j, ∑ m, volDensity g y * (ginv g i j y * (gamma g m i j y * pd m f y)) =
      ∑ i, ∑ j, ∑ m, volDensity g y * (gamma g j i m y * ginv g i m y * pd j f y) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
  rw [e1, e2]
  ring

end Riemannian.Coord
