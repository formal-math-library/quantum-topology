/-
Index notation for a Riemannian metric in coordinates on Euclidean space.
-/
import Canon.Lemmas.Riemannian.Coordinate.Gram
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Riemannian.Ricci
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Index notation for a metric in coordinates

For a metric `g` in coordinates on `ℝⁿ` this file fixes the components used by the computations
of Ricci flow: `gram`, `ginv`, `gamma`, covariant derivatives of one- and two-tensors, `riem`,
`ric`, `scal`, `hess`, `lap`, `gradInner`, `tensorInner` and `volDensity`, with their smoothness.
-/

open scoped ContDiff Topology
open Matrix

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- The partial derivative in the `i`-th coordinate. -/
noncomputable def pd (i : Fin n) (f : Space n → ℝ) (y : Space n) : ℝ := fderiv ℝ f y (vec i)

variable (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The components `g^ij` of the inverse metric. -/
noncomputable def ginv (i j : Fin n) (y : Space n) : ℝ := (gram g y)⁻¹ i j

/-- The Christoffel symbols `Γ^k_ij`, as `gamma g k i j`. -/
noncomputable def gamma (k i j : Fin n) (y : Space n) : ℝ := christoffel g y (vec i) (vec j) k

/-- The covariant derivative `∇_i a_j` of a one-tensor. -/
noncomputable def cov1 (a : Fin n → Space n → ℝ) (i j : Fin n) (y : Space n) : ℝ :=
  pd i (a j) y - ∑ k, gamma g k i j y * a k y

/-- The covariant derivative `∇_i S_jl` of a two-tensor. -/
noncomputable def cov2 (S : Fin n → Fin n → Space n → ℝ) (i j l : Fin n) (y : Space n) : ℝ :=
  pd i (S j l) y - ∑ k, gamma g k i j y * S k l y - ∑ k, gamma g k i l y * S j k y

/-- The component `R_ijk^l`, the `l`-th coordinate of `R(∂_i, ∂_j) ∂_k`. -/
noncomputable def riem (i j k l : Fin n) (y : Space n) : ℝ :=
  curvature g y (vec i) (vec j) (vec k) l

/-- The Ricci tensor `R_jk`: the trace of `u ↦ R(u, ∂_j) ∂_k`. -/
noncomputable def ric (j k : Fin n) (y : Space n) : ℝ := ∑ i, riem g i j k i y

/-- The scalar curvature. -/
noncomputable def scal (y : Space n) : ℝ := ∑ i, ∑ j, ginv g i j y * ric g i j y

/-- The Hessian `∇_i ∂_j f`. -/
noncomputable def hess (f : Space n → ℝ) (i j : Fin n) (y : Space n) : ℝ :=
  cov1 g (fun j => pd j f) i j y

/-- The Laplacian: the trace of the Hessian. -/
noncomputable def lap (f : Space n → ℝ) (y : Space n) : ℝ :=
  ∑ i, ∑ j, ginv g i j y * hess g f i j y

/-- The inner product of the differentials of two functions. -/
noncomputable def gradInner (f h : Space n → ℝ) (y : Space n) : ℝ :=
  ∑ i, ∑ j, ginv g i j y * (pd i f y * pd j h y)

/-- The inner product of two two-tensors. -/
noncomputable def tensorInner (S T : Fin n → Fin n → Space n → ℝ) (y : Space n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * (S i j y * T k l y)

variable {g} {U : Set (Space n)} {y : Space n} {f h : Space n → ℝ}

/-- A derivative applied to a vector in terms of the partial derivatives. -/
theorem fderiv_apply_eq_sum (f : Space n → ℝ) (y v : Space n) :
    fderiv ℝ f y v = ∑ i, v i * pd i f y := by
  conv_lhs => rw [← sum_smul_vec v]
  simp [pd]

/-- Partial derivatives of smooth functions are smooth. -/
theorem contDiffOn_pd (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (pd i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- A function smooth on an open set is differentiable at each of its points. -/
theorem differentiableAt_of_contDiffOn (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) :
    DifferentiableAt ℝ f y :=
  (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)

/-- The partial derivative depends only on the germ of the function. -/
theorem pd_congr (hfh : f =ᶠ[𝓝 y] h) (i : Fin n) : pd i f y = pd i h y := by
  rw [pd, pd, hfh.fderiv_eq]

/-- Partial derivatives of a smooth function commute. -/
theorem pd_comm (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) (i j : Fin n) :
    pd i (pd j f) y = pd j (pd i f) y := by
  have h2 : ContDiffAt ℝ 2 f y :=
    (hf.contDiffAt (hU.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have e : ∀ a b : Fin n, pd a (pd b f) y = fderiv ℝ (fderiv ℝ f) y (vec a) (vec b) := by
    intro a b
    have := ((hd.clm_apply (hasFDerivAt_const (vec b) y))).fderiv
    show fderiv ℝ (fun z => fderiv ℝ f z (vec b)) y (vec a) = _
    rw [this]
    simp
  rw [e, e]
  exact (h2.isSymmSndFDerivAt (by simp)).eq _ _

/-- The components of a metric are symmetric. -/
theorem gram_symm (hg : IsMetricOn g U) (y : Space n) (i j : Fin n) :
    gram g y i j = gram g y j i := hg.symm y _ _

/-- The inverse metric is symmetric. -/
theorem ginv_symm (hg : IsMetricOn g U) (y : Space n) (i j : Fin n) :
    ginv g i j y = ginv g j i y := by
  have h : (gram g y)ᵀ = gram g y := by
    ext a b
    exact gram_symm hg y b a
  conv_lhs => rw [ginv, ← h, ← Matrix.transpose_nonsing_inv]
  rfl

/-- The inverse metric is the inverse matrix, from the left. -/
theorem sum_ginv_mul_gram (hg : IsMetricOn g U) (hy : y ∈ U) (i j : Fin n) :
    ∑ k, ginv g i k y * gram g y k j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul (gram g y)
    (isUnit_iff_ne_zero.2 (det_gram_pos hg hy).ne')) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- The inverse metric is the inverse matrix, from the right. -/
theorem sum_gram_mul_ginv (hg : IsMetricOn g U) (hy : y ∈ U) (i j : Fin n) :
    ∑ k, gram g y i k * ginv g k j y = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv (gram g y)
    (isUnit_iff_ne_zero.2 (det_gram_pos hg hy).ne')) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- The Christoffel symbols in terms of the first derivatives of the metric. -/
theorem gamma_eq (hg : IsMetricOn g U) (hy : y ∈ U) (k i j : Fin n) :
    gamma g k i j y = ∑ l, ginv g l k y *
      ((pd i (fun z => gram g z j l) y + pd j (fun z => gram g z i l) y -
        pd l (fun z => gram g z i j) y) / 2) := by
  set c := christoffel g y (vec i) (vec j) with hc
  have hd := (hg.contDiffAt hy).differentiableAt (by simp)
  have hl : ∀ l, (pd i (fun z => gram g z j l) y + pd j (fun z => gram g z i l) y -
      pd l (fun z => gram g z i j) y) / 2 = ∑ m, c m * gram g y m l := fun l => by
    calc _ = christoffelLower g y (vec i) (vec j) (vec l) := by
          rw [christoffelLower_eq]
          simp only [pd, gram, Matrix.of_apply, fderiv_bilin_apply hd]
      _ = g y c (vec l) := by
          rw [hc, christoffel, (hg.isInvertible hy).self_apply_inverse]
      _ = _ := bilin_eq_sum (g y) c (vec l)
  calc gamma g k i j y = ∑ m, c m * (if m = k then 1 else 0) := by simp [gamma, hc]
    _ = ∑ m, c m * ∑ l, gram g y m l * ginv g l k y := by
        simp only [sum_gram_mul_ginv hg hy]
    _ = _ := by
        simp only [hl, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

/-- The Christoffel symbols are symmetric in the lower indices. -/
theorem gamma_symm (hg : IsMetricOn g U) (y : Space n) (k i j : Fin n) :
    gamma g k i j y = gamma g k j i y := by
  rw [gamma, gamma, christoffel_comm hg.symm]

/-- The Christoffel symbols are smooth. -/
theorem contDiffOn_gamma (hg : IsMetricOn g U) (k i j : Fin n) :
    ContDiffOn ℝ ∞ (gamma g k i j) U :=
  (contDiffOn_euclidean.1
    ((hg.contDiffOn_christoffelCLM.clm_apply contDiffOn_const).clm_apply contDiffOn_const)) k

/-- The inverse metric is smooth. -/
theorem contDiffOn_ginv (hg : IsMetricOn g U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (ginv g i j) U := by
  have h : ∀ z ∈ U, ginv g i j z = (gram g z).adjugate i j / (gram g z).det := fun z hz => by
    rw [ginv, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    ring
  refine ContDiffOn.congr ((?_ : ContDiffOn ℝ ∞ (fun z => (gram g z).adjugate i j) U).div
    (contDiffOn_det_gram hg) fun z hz => (det_gram_pos hg hz).ne') h
  simp only [Matrix.adjugate_apply, Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun a _ => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs with hc
  · exact contDiffOn_const
  · exact contDiffOn_gram hg _ _

/-- The curvature components in terms of the Christoffel symbols. -/
theorem riem_eq (hg : IsMetricOn g U) (hy : y ∈ U) (i j k l : Fin n) :
    riem g i j k l y = pd i (gamma g l j k) y - pd j (gamma g l i k) y
      + ∑ m, gamma g l i m y * gamma g m j k y - ∑ m, gamma g l j m y * gamma g m i k y := by
  have hc : ∀ a b : Fin n, DifferentiableAt ℝ (fun z => christoffel g z (vec a) (vec b)) y :=
    fun a b => by
      have := ((hg.differentiableAt_christoffelCLM hy).clm_apply
        (differentiableAt_const (vec a))).clm_apply (differentiableAt_const (vec b))
      simpa using this
  have hp : ∀ a b c : Fin n, pd c (gamma g l a b) y =
      fderiv ℝ (fun z => christoffel g z (vec a) (vec b)) y (vec c) l := fun a b c => by
    have h := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) l).hasFDerivAt.comp y
      (hc a b).hasFDerivAt).fderiv
    exact congrArg (fun L : Space n →L[ℝ] ℝ => L (vec c)) h
  have hs : ∀ (u : Fin n) (x : Space n),
      christoffel g y (vec u) x l = ∑ m, gamma g l u m y * x m := fun u x => by
    rw [← christoffelCLM_apply]
    conv_lhs => rw [← sum_smul_vec x]
    simp [gamma, mul_comm]
  rw [riem, curvature, hp, hp]
  simp only [PiLp.add_apply, PiLp.sub_apply, hs]
  rfl

/-- The curvature components are smooth. -/
theorem contDiffOn_riem (hg : IsMetricOn g U) (i j k l : Fin n) :
    ContDiffOn ℝ ∞ (riem g i j k l) U := by
  refine ContDiffOn.congr ?_ fun z hz => riem_eq hg hz i j k l
  exact (((contDiffOn_pd hg.isOpen (contDiffOn_gamma hg _ _ _) i).sub
    (contDiffOn_pd hg.isOpen (contDiffOn_gamma hg _ _ _) j)).add
    (ContDiffOn.sum fun m _ => (contDiffOn_gamma hg _ _ _).mul (contDiffOn_gamma hg _ _ _))).sub
    (ContDiffOn.sum fun m _ => (contDiffOn_gamma hg _ _ _).mul (contDiffOn_gamma hg _ _ _))

/-- The Ricci tensor is smooth. -/
theorem contDiffOn_ric (hg : IsMetricOn g U) (j k : Fin n) : ContDiffOn ℝ ∞ (ric g j k) U :=
  ContDiffOn.sum fun _ _ => contDiffOn_riem hg _ _ _ _

/-- The scalar curvature is smooth. -/
theorem contDiffOn_scal (hg : IsMetricOn g U) : ContDiffOn ℝ ∞ (scal g) U :=
  ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
    (contDiffOn_ginv hg _ _).mul (contDiffOn_ric hg _ _)

/-- The Hessian of a smooth function is smooth. -/
theorem contDiffOn_hess (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (hess g f i j) U :=
  (contDiffOn_pd hg.isOpen (contDiffOn_pd hg.isOpen hf j) i).sub
    (ContDiffOn.sum fun k _ => (contDiffOn_gamma hg _ _ _).mul (contDiffOn_pd hg.isOpen hf k))

/-- The Laplacian of a smooth function is smooth. -/
theorem contDiffOn_lap (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (lap g f) U :=
  ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
    (contDiffOn_ginv hg _ _).mul (contDiffOn_hess hg hf _ _)

/-- The inner product of the differentials of smooth functions is smooth. -/
theorem contDiffOn_gradInner (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ContDiffOn ℝ ∞ h U) : ContDiffOn ℝ ∞ (gradInner g f h) U :=
  ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
    (contDiffOn_ginv hg _ _).mul
      ((contDiffOn_pd hg.isOpen hf _).mul (contDiffOn_pd hg.isOpen hh _))

/-- The Hessian of a smooth function is symmetric. -/
theorem hess_symm (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) (i j : Fin n) :
    hess g f i j y = hess g f j i y := by
  rw [hess, hess, cov1, cov1, pd_comm hg.isOpen hf hy i j]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [gamma_symm hg y k i j]

end Coord

end Riemannian
