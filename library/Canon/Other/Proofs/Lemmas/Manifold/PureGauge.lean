import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Pure gauge forms

The form `gᴴ dg` of a map `g` into the unitary matrices has no curvature, and on three-space its
Chern–Simons density is minus one third of the alternating sum of the traces of its triple
products.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Canon

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- The derivative of a matrix-valued function in a direction, taken entry by entry. -/
def matrixDeriv (g : V → Matrix (Fin n) (Fin n) ℂ) (y v : V) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun z ↦ g z i j) y v

/-- The form `gᴴ dg`. -/
def pureGauge (g : V → Matrix (Fin n) (Fin n) ℂ) (y v : V) : Matrix (Fin n) (Fin n) ℂ :=
  (g y).conjTranspose * matrixDeriv g y v

variable {g h : V → Matrix (Fin n) (Fin n) ℂ} {y : V}

/-- The derivative of a product. -/
theorem matrixDeriv_mul (hg : ∀ i j, DifferentiableAt ℝ (fun z ↦ g z i j) y)
    (hh : ∀ i j, DifferentiableAt ℝ (fun z ↦ h z i j) y) (v : V) :
    matrixDeriv (fun z ↦ g z * h z) y v =
      matrixDeriv g y v * h y + g y * matrixDeriv h y v := by
  ext i j
  have hd := HasFDerivAt.fun_sum (u := Finset.univ)
    fun k _ ↦ (hg i k).hasFDerivAt.fun_mul (hh k j).hasFDerivAt
  simp only [matrixDeriv, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, hd.fderiv,
    sum_apply, add_apply, smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The derivative of the adjoint. -/
theorem matrixDeriv_conjTranspose (v : V) :
    matrixDeriv (fun z ↦ (g z).conjTranspose) y v = (matrixDeriv g y v).conjTranspose := by
  ext i j
  show fderiv ℝ (fun z ↦ star (g z j i)) y v = star (fderiv ℝ (fun z ↦ g z j i) y v)
  rw [fderiv_star]
  rfl

/-- The values of `gᴴ dg` are skew-Hermitian. -/
theorem pureGauge_conjTranspose (hg : ∀ i j, DifferentiableAt ℝ (fun z ↦ g z i j) y)
    (hu : ∀ᶠ z in 𝓝 y, (g z).conjTranspose * g z = 1) (v : V) :
    (pureGauge g y v).conjTranspose = -pureGauge g y v := by
  have h0 : matrixDeriv (fun z ↦ (g z).conjTranspose * g z) y v = 0 := by
    ext i j
    have e : (fun z ↦ ((g z).conjTranspose * g z) i j) =ᶠ[𝓝 y]
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j := hu.mono fun z hz ↦ by simp [hz]
    simp [matrixDeriv, e.fderiv_eq]
  rw [matrixDeriv_mul (fun i j ↦ by simpa using (hg j i).star) hg,
    matrixDeriv_conjTranspose] at h0
  rw [pureGauge, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left h0

/-- `d (gᴴ dg)` is the quadratic term and a symmetric one. -/
theorem directionalDerivative_pureGauge (hg : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ g z i j) y)
    (hu : ∀ᶠ z in 𝓝 y, (g z).conjTranspose * g z = 1) (u v : V) :
    directionalDerivative (pureGauge g) y u v = -(pureGauge g y u * pureGauge g y v) +
      (g y).conjTranspose * Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ fun z ↦ g z i j) y u v := by
  have hg1 : ∀ i j, DifferentiableAt ℝ (fun z ↦ g z i j) y :=
    fun i j ↦ (hg i j).differentiableAt (by decide)
  have hg2 : ∀ i j, DifferentiableAt ℝ (fderiv ℝ fun z ↦ g z i j) y :=
    fun i j ↦ ((hg i j).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hd : matrixDeriv (fun z ↦ matrixDeriv g z v) y u =
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ fun z ↦ g z i j) y u v := by
    ext i j
    simp [matrixDeriv, fderiv_clm_apply (hg2 i j) (differentiableAt_const v)]
  have hp : (matrixDeriv g y u).conjTranspose * matrixDeriv g y v =
      -(pureGauge g y u * pureGauge g y v) := by
    have h1 := pureGauge_conjTranspose hg1 hu u
    rw [pureGauge, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
    have h2 : g y * (g y).conjTranspose = 1 := mul_eq_one_comm.1 hu.self_of_nhds
    calc (matrixDeriv g y u).conjTranspose * matrixDeriv g y v
        = (matrixDeriv g y u).conjTranspose * (g y * (g y).conjTranspose) * matrixDeriv g y v := by
          rw [h2, mul_one]
      _ = (matrixDeriv g y u).conjTranspose * g y * pureGauge g y v := by
          rw [pureGauge]; simp only [mul_assoc]
      _ = -(pureGauge g y u * pureGauge g y v) := by
          rw [h1, neg_mul]
          rfl
  show matrixDeriv (fun z ↦ (g z).conjTranspose * matrixDeriv g z v) y u = _
  rw [matrixDeriv_mul (fun i j ↦ by simpa using (hg1 j i).star)
    (fun i j ↦ by simpa [matrixDeriv] using (hg2 i j).clm_apply (differentiableAt_const v)),
    matrixDeriv_conjTranspose, hd, hp]

/-- The form `gᴴ dg` has no curvature. -/
theorem curvature_pureGauge (hg : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ g z i j) y)
    (hu : ∀ᶠ z in 𝓝 y, (g z).conjTranspose * g z = 1) (u v : V) :
    curvature (pureGauge g) y u v = 0 := by
  have hs : (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ fun z ↦ g z i j) y u v) =
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ fun z ↦ g z i j) y v u := by
    ext i j
    exact ((hg i j).isSymmSndFDerivAt (by simp)).eq u v
  rw [curvature, directionalDerivative_pureGauge hg hu, directionalDerivative_pureGauge hg hu, hs]
  abel

/-- The Chern–Simons density of `gᴴ dg` is minus a third of the trace of its cube. -/
theorem chernSimonsDensity_pureGauge {g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {t : Fin 3 → ℝ} (hg : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ g z i j) t)
    (hu : ∀ᶠ z in 𝓝 t, (g z).conjTranspose * g z = 1) :
    chernSimonsDensity (pureGauge g) t = -(1 / 3) * ∑ π : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign π : ℤ) : ℝ) * (Matrix.trace (pureGauge g t (coordinateVector (π 0)) *
        pureGauge g t (coordinateVector (π 1)) * pureGauge g t (coordinateVector (π 2)))).re := by
  set D : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun j k ↦ Matrix.of fun a b ↦
    fderiv ℝ (fderiv ℝ fun z ↦ g z a b) t (coordinateVector j) (coordinateVector k)
  have h0 := ChernSimonsForm.alternation_symm (fun i j k ↦
    (Matrix.trace (pureGauge g t (coordinateVector i) * ((g t).conjTranspose * D j k))).re)
    fun i j k ↦ by
      rw [show D j k = D k j from Matrix.ext fun a b ↦
        ((hg a b).isSymmSndFDerivAt (by simp)).eq _ _]
  rw [← add_zero (-(1 / 3) * _), ← h0, Finset.mul_sum, ← Finset.sum_add_distrib, chernSimonsDensity]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [directionalDerivative_pureGauge hg hu, mul_add, mul_neg, ← mul_assoc]
  simp [Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, Complex.mul_re, D, mul_assoc]
  ring

end Canon

end
