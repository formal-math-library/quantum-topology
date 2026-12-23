/-
The evolution of the traceless Ricci tensor in dimension three.
-/
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Coordinate.TensorInnerLaplacian
import Canon.Lemmas.Riemannian.Entropy.CoordinateIdentity
import Canon.Lemmas.Riemannian.ThreeDim.FirstDerivative

/-!
# The evolution of `|Ric°|²`

* `Riemannian.Coord.IsFlowOn.hasDerivWithinAt_tensorInner_ric`: under Ricci flow
  `∂|Ric|² = Δ|Ric|² - 2|∇Ric|² + 4⟨g^il R_ijk^m R_ml, R_jk⟩`, in any dimension.
* `Riemannian.Coord.gradInner_tfSq_le`: `|d|Ric°|²|² ≤ 4 |Ric°|² |∇Ric°|²`.
* `Riemannian.ThreeDim.hasDerivWithinAt_tfSq`: in dimension three
  `∂|Ric°|² = Δ|Ric°|² - 2|∇Ric°|² + (26/3) R N - 8 Q - 2 R³`.
* `Riemannian.ThreeDim.exists_hasDerivWithinAt_tfSq_le`: with `Ric ≥ 0` the last three terms are
  at most `4 R |Ric°|²`.
-/

open Matrix Finset
open scoped ContDiff Topology

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- A sum over three indices. -/
theorem sum_three {α : Type*} [AddCommMonoid α] (F : (Fin 3 → Fin n) → α) :
    ∑ a, F a = ∑ i, ∑ j, ∑ k, F ![i, j, k] := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => Fin n).sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_two fun b => F (Fin.cons i b)

/-- The squared norm of the covariant derivative of a two-tensor in both notations. -/
theorem compSq_cov_two (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (S : Fin n → Fin n → Space n → ℝ) (y : Space n) :
    compSq g (cov g fun a : Fin 2 → Fin n => S (a 0) (a 1)) y = gradTensorSq g (cov2 g S) y := by
  have e : ∀ i j k : Fin n, cov g (fun a : Fin 2 → Fin n => S (a 0) (a 1)) ![i, j, k] y =
      cov2 g S i j k y := fun i j k => by
    simp [cov, cov2, Fin.sum_univ_two, Fin.tail, Function.update, sub_sub]
  have hsum : ∀ F : (Fin (2 + 1) → Fin n) → ℝ, ∑ a, F a = ∑ i, ∑ j, ∑ k, F ![i, j, k] :=
    fun F => sum_three F
  have hprod : ∀ f : Fin (2 + 1) → ℝ, ∏ s, f s = f 0 * f 1 * f 2 := Fin.prod_univ_three
  simp only [compSq, compInner, hsum, hprod, e, Matrix.cons_val, gradTensorSq, tensorInner,
    mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  ring

/-- The inner product of two-tensors as a trace. -/
theorem tensorInner_eq_trace (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (hg : IsMetricOn g U) (A B : Fin n → Fin n → Space n → ℝ) :
    tensorInner g A B y = ((gram g y)⁻¹ * Matrix.of (fun i j => A i j y) * (gram g y)⁻¹ *
      (Matrix.of fun i j => B i j y)ᵀ).trace := by
  simp only [tensorInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, sum_mul]
  symm
  calc ∑ k, ∑ l, ∑ j, ∑ i, (gram g y)⁻¹ k i * A i j y * (gram g y)⁻¹ j l * B k l y
      = ∑ i, ∑ j, ∑ k, ∑ l, (gram g y)⁻¹ k i * A i j y * (gram g y)⁻¹ j l * B k l y := by
        rw [sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_comm]
        rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
        sum_congr rfl fun l _ => by
          change ginv g k i y * _ * ginv g j l y * _ = ginv g i k y * ginv g j l y * _
          rw [ginv_symm hg y k i]
          ring

/-- The squared norm of the traceless Ricci tensor is `|Ric|² - R² / n`. -/
theorem tfSq_eq_sub (hg : IsMetricOn g U) (hy : y ∈ U) :
    tfSq g y = tensorInner g (ric g) (ric g) y - scal g y ^ 2 / n := by
  refine Eq.trans (compInner_two g
    (fun i j z => ric g i j z - scal g z / n * gram g z i j)
    (fun i j z => ric g i j z - scal g z / n * gram g z i j) y) ?_
  refine Eq.trans ?_ ((tensorInner_traceFree hg hy (ric g) (scal g y / n)).trans ?_)
  · simp only [tensorInner]
  rw [show ∑ i, ∑ j, ginv g i j y * ric g i j y = scal g y from rfl]
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- The squared norm of `∇Ric°` is `|∇Ric|² - |dR|² / n`. -/
theorem gradTensorSq_cov2_traceFree (hg : IsMetricOn g U) (hy : y ∈ U) :
    gradTensorSq g (cov2 g fun i j z => ric g i j z - scal g z / n * gram g z i j) y =
      gradTensorSq g (cov2 g (ric g)) y - gradInner g (scal g) (scal g) y / n := by
  have hr : ∀ i j, DifferentiableAt ℝ (ric g i j) y := fun i j =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg i j) hy
  have hd : ∀ i j, DifferentiableAt ℝ (fun z => gram g z i j) y := fun i j =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gram hg i j) hy
  have hs : DifferentiableAt ℝ (scal g) y :=
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_scal hg) hy
  have hsn : DifferentiableAt ℝ (fun z => scal g z / (n : ℝ)) y := by
    fun_prop
  have hD : ∀ a i j, cov2 g (fun i j z => ric g i j z - scal g z / n * gram g z i j) a i j y =
      cov2 g (ric g) a i j y - pd a (scal g) y / n * gram g y i j := fun a i j => by
    have h : pd a (fun z => ric g i j z - scal g z / n * gram g z i j) y =
        pd a (ric g i j) y - (pd a (scal g) y / n * gram g y i j +
          scal g y / n * pd a (fun z => gram g z i j) y) := by
      rw [pd_sub (hr i j) (hsn.fun_mul (hd i j)), pd_mul hsn (hd i j)]
      simp only [div_eq_inv_mul]
      rw [pd_const_mul hs]
    simp only [cov2, h, pd_gram hg hy, mul_sub, sum_sub_distrib, mul_add, mul_sum]
    simp only [mul_left_comm (gamma g _ _ _ _) (scal g y / (n : ℝ))]
    ring
  have htr : ∀ a, ∑ i, ∑ j, ginv g i j y * cov2 g (ric g) a i j y = pd a (scal g) y := fun a =>
    sum_ginv_cov2 hg hy hr a
  have hgg : ∑ i, ∑ j, ginv g i j y * gram g y i j = (n : ℝ) := by
    have : ∀ i, ∑ j, ginv g i j y * gram g y i j = 1 := fun i => by
      rw [← (show ∑ j, ginv g i j y * gram g y j i = 1 by simp [sum_ginv_mul_gram hg hy])]
      exact sum_congr rfl fun j _ => by rw [gram_symm hg y i j]
    simp [this]
  have hinner : ∀ (A : Fin n → Fin n → Space n → ℝ) (c : ℝ),
      tensorInner g A (fun i j z => c * gram g z i j) y =
        c * ∑ i, ∑ j, ginv g i j y * A i j y := fun A c => by
    have : ∀ i j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * (A i j y * (c * gram g y k l)) =
        c * (ginv g i j y * A i j y) := fun i j => by
      have h1 : ∀ k, ∑ l, ginv g i k y * ginv g j l y * (A i j y * (c * gram g y k l)) =
          c * A i j y * ginv g i k y * (if k = j then 1 else 0) := fun k => by
        rw [← sum_gram_mul_ginv hg hy k j, mul_sum]
        exact sum_congr rfl fun l _ => by rw [ginv_symm hg y j l]; ring
      simp [h1]
      ring
    simp only [tensorInner, this, mul_sum]
  have hsplit : ∀ a b, tensorInner g
      (cov2 g (fun i j z => ric g i j z - scal g z / n * gram g z i j) a)
      (cov2 g (fun i j z => ric g i j z - scal g z / n * gram g z i j) b) y =
      tensorInner g (cov2 g (ric g) a) (cov2 g (ric g) b) y -
        pd a (scal g) y * pd b (scal g) y / n := fun a b => by
    have e : tensorInner g
        (cov2 g (fun i j z => ric g i j z - scal g z / n * gram g z i j) a)
        (cov2 g (fun i j z => ric g i j z - scal g z / n * gram g z i j) b) y =
        tensorInner g (cov2 g (ric g) a) (cov2 g (ric g) b) y
        - tensorInner g (cov2 g (ric g) a) (fun i j z => pd b (scal g) y / n * gram g z i j) y
        - tensorInner g (fun i j z => pd a (scal g) y / n * gram g z i j) (cov2 g (ric g) b) y
        + tensorInner g (fun i j z => pd a (scal g) y / n * gram g z i j)
            (fun i j z => pd b (scal g) y / n * gram g z i j) y := by
      simp only [tensorInner, hD, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
        sum_congr rfl fun l _ => by ring
    rw [e, tensorInner_symm hg (fun i j z => pd a (scal g) y / n * gram g z i j) (cov2 g (ric g) b),
      hinner, hinner, hinner, htr, htr]
    have : ∑ i, ∑ j, ginv g i j y * (pd a (scal g) y / n * gram g y i j) =
        pd a (scal g) y / n * n := by
      rw [← hgg, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [this]
    rcases eq_or_ne (n : ℝ) 0 with h | h
    · simp [h]
    · field_simp
      ring
  simp only [gradTensorSq, gradInner, hsplit, sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- The squared norm of `∇Ric°` in both notations. -/
theorem compSq_cov_tfRic_eq (hg : IsMetricOn g U) (hy : y ∈ U) :
    compSq g (cov g (tfRic g)) y =
      gradTensorSq g (cov2 g (ric g)) y - gradInner g (scal g) (scal g) y / n :=
  (compSq_cov_two g (fun i j z => ric g i j z - scal g z / n * gram g z i j) y).trans
    (gradTensorSq_cov2_traceFree hg hy)

/-- **Kato's inequality** `|d|Ric°|²|² ≤ 4 |Ric°|² |∇Ric°|²`. -/
theorem gradInner_tfSq_le (hg : IsMetricOn g U) (hy : y ∈ U) :
    gradInner g (tfSq g) (tfSq g) y ≤ 4 * tfSq g y * compSq g (cov g (tfRic g)) y := by
  set T : Fin n → Fin n → Space n → ℝ := fun i j z => ric g i j z - scal g z / n * gram g z i j
  have hT : ∀ i j, DifferentiableAt ℝ (T i j) y := fun i j =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_tfRic hg ![i, j]) hy
  have e : ∀ z, tfSq g z = tensorInner g T T z := fun z => compInner_two g T T z
  have hp : ∀ a, pd a (tfSq g) y = 2 * tensorInner g (cov2 g T a) T y := fun a => by
    rw [pd_congr (Filter.Eventually.of_forall e) a, pd_tensorInner_self hg hy hT]
  rw [show compSq g (cov g (tfRic g)) y = gradTensorSq g (cov2 g T) y from compSq_cov_two g T y, e]
  have h := sum_ginv_tensorInner_mul_le hg hy (cov2 g T) T
  calc gradInner g (tfSq g) (tfSq g) y
      = 4 * ∑ a, ∑ b, ginv g a b y *
          (tensorInner g (cov2 g T a) T y * tensorInner g (cov2 g T b) T y) := by
        simp only [gradInner, hp, mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ ≤ _ := by linarith

namespace IsFlowOn

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ} {t : ℝ}

/-- **The evolution of `|Ric|²`**. -/
theorem hasDerivWithinAt_tensorInner_ric (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U) :
    HasDerivWithinAt (fun s => tensorInner (G s) (ric (G s)) (ric (G s)) y)
      (lap (G t) (tensorInner (G t) (ric (G t)) (ric (G t))) y
        - 2 * gradTensorSq (G t) (cov2 (G t) (ric (G t))) y
        + 4 * tensorInner (G t) (riemRic (G t)) (ric (G t)) y) I t := by
  have hm := hG.isMetricOn t
  have hgi := fun a b => hG.hasDerivWithinAt_ginv hI hI' ht hy a b
  have hr := fun a b => hG.hasDerivWithinAt_ric hI hI' ht hy a b
  have h : HasDerivWithinAt (fun s => tensorInner (G s) (ric (G s)) (ric (G s)) y) _ I t :=
    HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      HasDerivWithinAt.fun_sum fun k _ => HasDerivWithinAt.fun_sum fun l _ =>
        ((hgi i k).mul (hgi j l)).mul ((hr i j).mul (hr k l))
  refine h.congr_deriv ?_
  rw [lap_tensorInner_self hm hy (contDiffOn_ric hm)]
  set g := G t
  have hs : ∀ a b, ric g a b y = ric g b a y := fun a b => ric_symm hm hy a b
  -- the derivative of the inverse metric gives `⟨ricSq, Ric⟩`
  have e1 : ∑ i, ∑ j, ∑ k, ∑ l,
      (2 * ∑ a, ∑ b, ginv g i a y * ric g a b y * ginv g b k y) * ginv g j l y *
        (ric g i j y * ric g k l y) = 2 * tensorInner g (ric g) (ricSq g) y := by
    calc _ = ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b,
          2 * (ginv g i a y * ginv g j l y *
            (ric g i j y * (ginv g b k y * (ric g a b y * ric g k l y)))) := by
          simp only [mul_sum, sum_mul]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
            sum_congr rfl fun l _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      _ = ∑ i, ∑ j, ∑ a, ∑ l, ∑ b, ∑ k,
          2 * (ginv g i a y * ginv g j l y *
            (ric g i j y * (ginv g b k y * (ric g a b y * ric g k l y)))) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_comm
      _ = _ := by simp only [tensorInner, ricSq, mul_sum]
  have e2 : ∑ i, ∑ j, ∑ k, ∑ l, ginv g i k y *
      (2 * ∑ a, ∑ b, ginv g j a y * ric g a b y * ginv g b l y) * (ric g i j y * ric g k l y) =
      ∑ i, ∑ j, ∑ k, ∑ l, (2 * ∑ a, ∑ b, ginv g i a y * ric g a b y * ginv g b k y) *
        ginv g j l y * (ric g i j y * ric g k l y) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
    rw [hs i j, hs k l]
    ring
  have e3 : tensorInner g (fun a b z => riemRic g b a z) (ric g) y =
      tensorInner g (riemRic g) (ric g) y := by
    simp only [tensorInner]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
    rw [hs l k]
    ring
  have e4 : ∀ A : Fin n → Fin n → Space n → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * (A i j y * ric g k l y) =
        tensorInner g A (ric g) y := fun A => rfl
  have e5 : ∀ A : Fin n → Fin n → Space n → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, ginv g i k y * ginv g j l y * (ric g i j y * A k l y) =
        tensorInner g A (ric g) y := fun A => by
    rw [tensorInner_symm hm A]
    rfl
  have e6 : tensorInner g (ricRate g) (ric g) y = tensorInner g (lap2 g (ric g)) (ric g) y
      + tensorInner g (riemRic g) (ric g) y
      + tensorInner g (fun a b z => riemRic g b a z) (ric g) y
      - 2 * tensorInner g (ricSq g) (ric g) y := by
    simp only [tensorInner, ricRate, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by ring
  simp only [add_mul, mul_add, sum_add_distrib, Pi.mul_apply]
  rw [e2, e1, e4, e5, e6, e3, tensorInner_symm hm (ric g) (ricSq g)]
  ring

end IsFlowOn

end Coord

namespace ThreeDim

open Coord

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3}

/-- The reaction of the Ricci tensor paired with it: `(5/2) R N - R³/2 - 2 Q`. -/
theorem tensorInner_riemRic_eq (hg : IsMetricOn g U) (hy : y ∈ U) :
    let A := (gram g y)⁻¹ * ricMatrix g y
    tensorInner g (riemRic g) (ric g) y =
      5 / 2 * A.trace * (A ^ 2).trace - A.trace ^ 3 / 2 - 2 * (A ^ 3).trace := by
  intro A
  have hu : IsUnit (gram g y).det := isUnit_iff_ne_zero.2 (det_gram_pos hg hy).ne'
  have e : (Matrix.of fun i j => riemRic g i j y) =
      ((A ^ 2).trace - A.trace ^ 2 / 2) • gram g y + (3 / 2 * A.trace) • ricMatrix g y
        - (2 : ℝ) • (ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y) :=
    Matrix.ext fun i j => riemRic_eq hg hy i j
  have hS : (Matrix.of fun i j => ric g i j y)ᵀ = ricMatrix g y := (isSymm_ricMatrix hg hy).eq
  rw [tensorInner_eq_trace g hg, e, hS]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    nonsing_inv_mul _ hu, Matrix.one_mul]
  simp only [A, pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  ring

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {I : Set ℝ} {t : ℝ}

/-- **The evolution of `|Ric°|²` in dimension three.** -/
theorem hasDerivWithinAt_tfSq (hG : IsFlowOn G I U) (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (ht : t ∈ I) (hy : y ∈ U) :
    let A := (gram (G t) y)⁻¹ * ricMatrix (G t) y
    HasDerivWithinAt (fun s => tfSq (G s) y)
      (lap (G t) (tfSq (G t)) y - 2 * compSq (G t) (cov (G t) (tfRic (G t))) y
        + (26 / 3 * A.trace * (A ^ 2).trace - 8 * (A ^ 3).trace - 2 * A.trace ^ 3)) I t := by
  intro A
  have hm := hG.isMetricOn t
  have hN := hG.hasDerivWithinAt_tensorInner_ric hI hI' ht hy
  have hR := hG.hasDerivWithinAt_scal hI hI' ht hy
  refine ((hN.sub ((hR.mul hR).div_const 3)).congr
    (fun s _ => (tfSq_eq_sub (hG.isMetricOn s) hy).trans (by simp [pow_two]))
    ((tfSq_eq_sub hm hy).trans (by simp [pow_two]))).congr_deriv ?_
  have hTS : ContDiffOn ℝ ∞ (tensorInner (G t) (ric (G t)) (ric (G t))) U :=
    contDiffOn_tensorInner hm (contDiffOn_ric hm) (contDiffOn_ric hm)
  have hS := contDiffOn_scal hm
  have hlap : lap (G t) (tfSq (G t)) y = lap (G t) (tensorInner (G t) (ric (G t)) (ric (G t))) y
      - 1 / 3 * (2 * scal (G t) y * lap (G t) (scal (G t)) y
        + 2 * gradInner (G t) (scal (G t)) (scal (G t)) y) := by
    have e : tfSq (G t) =ᶠ[𝓝 y] tensorInner (G t) (ric (G t)) (ric (G t))
        - (1 / 3 : ℝ) • (scal (G t) * scal (G t)) :=
      Filter.eventually_of_mem (hm.isOpen.mem_nhds hy) fun z hz => by
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, tfSq_eq_sub hm hz]
        push_cast
        ring
    rw [Entropy.lap_congr e, lap_sub hm.isOpen hTS (show ContDiffOn ℝ ∞ ((1 / 3 : ℝ) • (scal (G t) * scal (G t))) U from
      (hS.mul hS).const_smul (1 / 3 : ℝ)) hy,
      lap_const_smul hm.isOpen (show ContDiffOn ℝ ∞ (scal (G t) * scal (G t)) U from hS.mul hS) hy, lap_mul hm hS hS hy]
    ring
  have hT : tensorInner (G t) (ric (G t)) (ric (G t)) y = (A ^ 2).trace := by
    rw [← compInner_two, ← compSq_ricComp_eq_trace hm hy]
    rfl
  rw [hlap, compSq_cov_tfRic_eq hm hy, tensorInner_riemRic_eq hm hy, scal_eq_trace hm hy, hT]
  push_cast
  ring

/-- **With nonnegative Ricci tensor the rate of `|Ric°|²` exceeds its Laplacian by at most
`-2 |∇Ric°|² + 4 R |Ric°|²`.** -/
theorem exists_hasDerivWithinAt_tfSq_le (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U)
    (hric : ∀ v, 0 ≤ ricci (G t) y v v) :
    ∃ r, HasDerivWithinAt (fun s => tfSq (G s) y) r I t ∧
      r - lap (G t) (tfSq (G t)) y ≤
        -2 * compSq (G t) (cov (G t) (tfRic (G t))) y + 4 * scal (G t) y * tfSq (G t) y := by
  refine ⟨_, hasDerivWithinAt_tfSq hG hI hI' ht hy, ?_⟩
  have hm := hG.isMetricOn t
  obtain ⟨P, d, hP, hd⟩ := exists_ricci_frame hm hy
  have hd0 : ∀ p, 0 ≤ d p := fun p => by
    have := hric (column P p)
    rwa [ricci_column hm hy, hd, Matrix.diagonal_apply_eq] at this
  have h1 := trace_pow_inv_mul hP hd 1
  rw [pow_one] at h1
  rw [tfSq_eq_trace hm hy, scal_eq_trace hm hy, h1, trace_pow_inv_mul hP hd 2,
    trace_pow_inv_mul hP hd 3]
  simp only [Fin.sum_univ_three, pow_one]
  have ha := hd0 0
  have hb := hd0 1
  have hc := hd0 2
  rcases eq_or_lt_of_le (by linarith : 0 ≤ d 0 + d 1 + d 2) with h | h
  · have h0 : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := ⟨by linarith, by linarith, by linarith⟩
    simp [h0]
  · have key := traceless_reaction_eq (d 0) (d 1) (d 2)
    have hq := quartic_ge (a := d 0) (b := d 1) (c := d 2) le_rfl h.le
      (by linarith) (by linarith) (by linarith)
    simp only at key
    set R := d 0 + d 1 + d 2
    set N := d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2
    set Q := d 0 ^ 3 + d 1 ^ 3 + d 2 ^ 3
    have hP0 : 0 ≤ N - R ^ 2 / 3 := by
      nlinarith [sq_nonneg (d 0 - d 1), sq_nonneg (d 1 - d 2), sq_nonneg (d 2 - d 0)]
    have hN : N ≤ R ^ 2 := by
      nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha]
    have : R * (26 / 3 * R * N - 8 * Q - 2 * R ^ 3) ≤ R * (4 * R * (N - R ^ 2 / 3)) := by
      nlinarith [mul_le_mul_of_nonneg_right hN hP0]
    linarith [le_of_mul_le_mul_left this h]

end ThreeDim

end Riemannian
