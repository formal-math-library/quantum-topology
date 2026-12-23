import Mathlib

/-!
# Gaussian integrals along a shifted real space

For a positive definite real matrix `A` and a real vector `σ`, the Gaussian `exp (-wᵀ A w)` on
`ℝ^V + iσ` has Fourier integral `exp (-π² xᵀ A⁻¹ x)`, up to a positive constant that is
independent of `σ`, and all its moments are finite.

## Main statements

* `Plumbing.integral_gauss_mul_exp`: the Fourier integral.
* `Plumbing.integrable_pow_mul_gauss`: the moments.
-/

open MeasureTheory Matrix

namespace Plumbing

variable {V : Type*} [Fintype V]

/-- The Gaussian `exp (-wᵀ A w)` on complex vectors. -/
noncomputable def gauss (A : Matrix V V ℝ) (w : V → ℂ) : ℂ :=
  Complex.exp (-(w ⬝ᵥ A.map Complex.ofReal *ᵥ w))

/-- The point `u + iσ`. -/
noncomputable def shiftPoint (σ u : V → ℝ) (v : V) : ℂ := u v + σ v * Complex.I

/-- The bilinear form of a complexified matrix on real vectors. -/
theorem ofReal_dotProduct_mulVec (A : Matrix V V ℝ) (x y : V → ℝ) :
    (fun v => (x v : ℂ)) ⬝ᵥ A.map Complex.ofReal *ᵥ (fun v => (y v : ℂ)) =
      ((x ⬝ᵥ A *ᵥ y : ℝ) : ℂ) := by
  simp [dotProduct, mulVec]

/-- The quadratic form at `u + iσ`. -/
theorem shiftPoint_dotProduct (A : Matrix V V ℝ) (hA : A.IsSymm) (σ u : V → ℝ) :
    shiftPoint σ u ⬝ᵥ A.map Complex.ofReal *ᵥ shiftPoint σ u =
      ((u ⬝ᵥ A *ᵥ u - σ ⬝ᵥ A *ᵥ σ : ℝ) : ℂ) + 2 * ((A *ᵥ σ ⬝ᵥ u : ℝ) : ℂ) * Complex.I := by
  have h : shiftPoint σ u = (fun v => (u v : ℂ)) + Complex.I • fun v => (σ v : ℂ) := by
    funext v; simp [shiftPoint, mul_comm]
  have hs : σ ⬝ᵥ A *ᵥ u = A *ᵥ σ ⬝ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
  have hs' : u ⬝ᵥ A *ᵥ σ = A *ᵥ σ ⬝ᵥ u := dotProduct_comm _ _
  rw [h, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
  simp only [ofReal_dotProduct_mulVec, hs, hs', smul_eq_mul]
  push_cast
  linear_combination ((σ ⬝ᵥ A *ᵥ σ : ℝ) : ℂ) * Complex.I_mul_I

variable [DecidableEq V]

/-- A positive definite matrix is `Bᵀ B` with `B` invertible. -/
theorem exists_eq_transpose_mul_self {A : Matrix V V ℝ} (hA : A.PosDef) :
    ∃ B : Matrix V V ℝ, IsUnit B.det ∧ A = Bᵀ * B := by
  open MatrixOrder in
  obtain ⟨B, hB, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    (Matrix.PosDef.isStrictlyPositive hA)
  exact ⟨B, (Matrix.isUnit_iff_isUnit_det B).1 hB, by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]⟩

/-- The quadratic form of a positive definite matrix dominates a multiple of the sum of
squares. -/
theorem exists_pos_mul_sum_sq_le {A : Matrix V V ℝ} (hA : A.PosDef) :
    ∃ a : ℝ, 0 < a ∧ ∀ u : V → ℝ, a * ∑ v, u v ^ 2 ≤ u ⬝ᵥ A *ᵥ u := by
  obtain ⟨B, hB, rfl⟩ := exists_eq_transpose_mul_self hA
  set S := ∑ i, ∑ j, B⁻¹ i j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨1 / (S + 1), by positivity, fun u => ?_⟩
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  set y := B *ᵥ u with hy
  have hu : u = B⁻¹ *ᵥ y := by rw [hy, mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, one_mulVec]
  have hyy : y ⬝ᵥ y = ∑ j, y j ^ 2 := Finset.sum_congr rfl fun j _ => (pow_two _).symm
  have h : ∑ i, u i ^ 2 ≤ S * ∑ j, y j ^ 2 := by
    rw [hS, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hu]
    simpa [mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B⁻¹ i) y
  have h0 : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hyy, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  nlinarith

/-- The integral of a Gaussian with a complex linear term. -/
theorem integral_exp_neg_quadratic_add {A : Matrix V V ℝ} (hA : A.PosDef) (c : V → ℂ) :
    ∫ u : V → ℝ, Complex.exp (-((u ⬝ᵥ A *ᵥ u : ℝ) : ℂ) + ∑ v, c v * u v) =
      (∫ u : V → ℝ, Complex.exp (-((u ⬝ᵥ A *ᵥ u : ℝ) : ℂ))) *
        Complex.exp (c ⬝ᵥ A⁻¹.map Complex.ofReal *ᵥ c / 4) := by
  obtain ⟨B, hB, rfl⟩ := exists_eq_transpose_mul_self hA
  have hdet : LinearMap.det (Matrix.toLin' B) ≠ 0 := by
    rw [LinearMap.det_toLin']; exact hB.ne_zero
  have hemb : MeasurableEmbedding (Matrix.toLin' B) :=
    ((LinearEquiv.ofIsUnitDet (f := Matrix.toLin' B) (v := Pi.basisFun ℝ V)
      (v' := Pi.basisFun ℝ V) (by simpa using hB)).toContinuousLinearEquiv.toHomeomorph).toMeasurableEquiv.measurableEmbedding
  set κ : ℂ := ((|(LinearMap.det (Matrix.toLin' B))⁻¹| : ℝ) : ℂ) with hκ
  set d : V → ℂ := (B⁻¹)ᵀ.map Complex.ofReal *ᵥ c with hd
  have key : ∀ c : V → ℂ, (∫ u : V → ℝ,
      Complex.exp (-((u ⬝ᵥ (Bᵀ * B) *ᵥ u : ℝ) : ℂ) + ∑ v, c v * u v)) =
      κ * ∫ y : V → ℝ, Complex.exp (-(1 : ℂ) * ∑ i, (y i : ℂ) ^ 2 +
        ∑ i, ((B⁻¹)ᵀ.map Complex.ofReal *ᵥ c) i * y i) := by
    intro c
    have h := integral_map (μ := (volume : Measure (V → ℝ))) hemb.measurable.aemeasurable
      (f := fun y : V → ℝ => Complex.exp (-(1 : ℂ) * ∑ i, (y i : ℂ) ^ 2 +
        ∑ i, ((B⁻¹)ᵀ.map Complex.ofReal *ᵥ c) i * y i)) (by fun_prop)
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul, ← hκ] at h
    rw [h]
    congr 1; funext u; congr 1
    rw [Matrix.toLin'_apply]
    have h1 : ((B⁻¹)ᵀ.map Complex.ofReal *ᵥ c) ⬝ᵥ (fun i => ((B *ᵥ u) i : ℂ)) =
        c ⬝ᵥ fun i => (u i : ℂ) := by
      have hu : B⁻¹ *ᵥ (B *ᵥ u) = u := by
        rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, one_mulVec]
      rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
      congr 1; funext i
      conv_rhs => rw [← hu]
      simp [vecMul, mulVec, dotProduct, mul_comm]
    congr 1
    · rw [← mulVec_mulVec, dotProduct_mulVec u Bᵀ, ← mulVec_transpose, transpose_transpose]
      simp [dotProduct, pow_two]
    · exact h1.symm
  have h0 := key 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mulVec_zero] at h0
  rw [key c, h0, GaussianFourier.integral_cexp_neg_mul_sum_add (by norm_num)]
  have hz := GaussianFourier.integral_cexp_neg_mul_sum_add (b := 1) (by norm_num) (0 : V → ℂ)
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hz
  rw [hz]
  have hsq : ∑ i, ((B⁻¹)ᵀ.map Complex.ofReal *ᵥ c) i ^ 2 =
      c ⬝ᵥ (Bᵀ * B)⁻¹.map Complex.ofReal *ᵥ c := by
    rw [Matrix.mul_inv_rev, ← transpose_nonsing_inv,
      show (B⁻¹ * (B⁻¹)ᵀ).map Complex.ofReal =
        B⁻¹.map Complex.ofReal * (B⁻¹)ᵀ.map Complex.ofReal from
          Matrix.map_mul (f := Complex.ofRealHom),
      ← mulVec_mulVec, dotProduct_mulVec c, ← mulVec_transpose, transpose_map]
    exact Finset.sum_congr rfl fun i _ => pow_two _
  rw [hsq]
  simp [mul_assoc]

/-- The constant of the Fourier integral is not zero. -/
theorem integral_exp_neg_quadratic_ne_zero {A : Matrix V V ℝ} (hA : A.PosDef) :
    (∫ u : V → ℝ, Complex.exp (-((u ⬝ᵥ A *ᵥ u : ℝ) : ℂ))) ≠ 0 := by
  obtain ⟨a, ha, H⟩ := exists_pos_mul_sum_sq_le hA
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_exp, integral_complex_ofReal,
    Complex.ofReal_ne_zero]
  refine (integral_exp_pos ?_).ne'
  refine Integrable.mono' (g := fun u : V → ℝ => Real.exp (-(a * ∑ v, u v ^ 2))) ?_
    (by simp only [dotProduct, mulVec]; fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  · simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
    exact Integrable.fintype_prod (f := fun _ x => Real.exp (-a * x ^ 2))
      fun _ => integrable_exp_neg_mul_sq ha
  · rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]; linarith [H u]

/-- **Fourier integral of the Gaussian** on `ℝ^V + iσ`. -/
theorem integral_gauss_mul_exp {A : Matrix V V ℝ} (hA : A.PosDef) (σ x : V → ℝ) :
    ∫ u : V → ℝ, gauss A (shiftPoint σ u) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ v, (x v : ℂ) * shiftPoint σ u v) =
      (∫ u : V → ℝ, Complex.exp (-((u ⬝ᵥ A *ᵥ u : ℝ) : ℂ))) *
        Complex.exp (-((Real.pi ^ 2 * (x ⬝ᵥ A⁻¹ *ᵥ x) : ℝ) : ℂ)) := by
  have hsymm : A.IsSymm := by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq
  have hunit : IsUnit A.det := hA.det_pos.ne'.isUnit
  set y : V → ℝ := Real.pi • x - A *ᵥ σ with hy
  set c : V → ℂ := (2 * Complex.I) • fun v => (y v : ℂ) with hc
  set S : ℝ := σ ⬝ᵥ A *ᵥ σ - 2 * Real.pi * (x ⬝ᵥ σ) with hS
  have h : ∀ u : V → ℝ, gauss A (shiftPoint σ u) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ v, (x v : ℂ) * shiftPoint σ u v) =
      Complex.exp S * Complex.exp (-((u ⬝ᵥ A *ᵥ u : ℝ) : ℂ) + ∑ v, c v * u v) := by
    intro u
    rw [gauss, shiftPoint_dotProduct A hsymm, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [hc, hy, hS, shiftPoint, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dotProduct]
    push_cast
    simp only [mul_sub, sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul]
    have hI : ∀ v, 2 * (Real.pi : ℂ) * Complex.I * (↑(x v) * (↑(σ v) * Complex.I)) =
        -(2 * (Real.pi : ℂ) * (↑(x v) * ↑(σ v))) := fun v => by
      linear_combination (2 * (Real.pi : ℂ) * ↑(x v) * ↑(σ v)) * Complex.I_mul_I
    simp only [hI, Finset.sum_neg_distrib]
    simp only [mul_comm, mul_left_comm, mul_assoc]
    ring
  simp only [h, integral_const_mul, integral_exp_neg_quadratic_add hA]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [hc, mulVec_smul, dotProduct_smul, smul_dotProduct, ofReal_dotProduct_mulVec]
  have hinv : A⁻¹ *ᵥ (A *ᵥ σ) = σ := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec]
  have hcross : A *ᵥ σ ⬝ᵥ A⁻¹ *ᵥ x = x ⬝ᵥ σ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hsymm.eq, hinv,
      dotProduct_comm]
  have hy2 : y ⬝ᵥ A⁻¹ *ᵥ y = Real.pi ^ 2 * (x ⬝ᵥ A⁻¹ *ᵥ x) - 2 * Real.pi * (x ⬝ᵥ σ) +
      σ ⬝ᵥ A *ᵥ σ := by
    rw [hy, mulVec_sub, mulVec_smul, hinv]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hcross, dotProduct_comm (A *ᵥ σ) σ]
    ring
  rw [hS, hy2]
  push_cast [smul_eq_mul]
  linear_combination ((Real.pi : ℂ) ^ 2 * ((x ⬝ᵥ A⁻¹ *ᵥ x : ℝ) : ℂ) -
    2 * (Real.pi : ℂ) * ((x ⬝ᵥ σ : ℝ) : ℂ) + ((σ ⬝ᵥ A *ᵥ σ : ℝ) : ℂ)) * Complex.I_mul_I

/-- All moments of the Gaussian on `ℝ^V + iσ` are finite. -/
theorem integrable_pow_mul_gauss {A : Matrix V V ℝ} (hA : A.PosDef) (σ : V → ℝ) (N : ℕ) :
    Integrable fun u : V → ℝ => (1 + ‖shiftPoint σ u‖) ^ N * ‖gauss A (shiftPoint σ u)‖ := by
  have hsymm : A.IsSymm := by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq
  obtain ⟨a, ha, H⟩ := exists_pos_mul_sum_sq_le hA
  set C := N * (1 + ‖σ‖) + σ ⬝ᵥ A *ᵥ σ + (N : ℝ) ^ 2 / (2 * a) with hC
  refine Integrable.mono' (g := fun u : V → ℝ =>
      Real.exp C * Real.exp (-((a / 2) * ∑ v, u v ^ 2))) (Integrable.const_mul ?_ _)
    (by unfold gauss shiftPoint; simp only [dotProduct, mulVec]; fun_prop)
    (Filter.Eventually.of_forall fun u => ?_)
  · simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
    exact Integrable.fintype_prod (f := fun _ x => Real.exp (-(a / 2) * x ^ 2))
      fun _ => integrable_exp_neg_mul_sq (by linarith)
  · have hg : ‖gauss A (shiftPoint σ u)‖ = Real.exp (σ ⬝ᵥ A *ᵥ σ - u ⬝ᵥ A *ᵥ u) := by
      rw [gauss, shiftPoint_dotProduct A hsymm, Complex.norm_exp]
      simp
    have hw : ‖shiftPoint σ u‖ ≤ ‖u‖ + ‖σ‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro v
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
      exact add_le_add (norm_le_pi_norm u v) (norm_le_pi_norm σ v)
    have hpow : (1 + ‖shiftPoint σ u‖) ^ N ≤ Real.exp (N * (1 + ‖σ‖ + ‖u‖)) := by
      rw [Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ N
      linarith [Real.add_one_le_exp (1 + ‖σ‖ + ‖u‖)]
    have hu2 : ‖u‖ ^ 2 ≤ ∑ v, u v ^ 2 := by
      have h0 : 0 ≤ ∑ v, u v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
      rw [← Real.sq_sqrt h0]
      refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
        fun v => Real.le_sqrt_of_sq_le ?_) 2
      rw [Real.norm_eq_abs, sq_abs]
      exact Finset.single_le_sum (f := fun v => u v ^ 2) (fun w _ => sq_nonneg _)
        (Finset.mem_univ v)
    have hN : (N : ℝ) * ‖u‖ ≤ (N : ℝ) ^ 2 / (2 * a) + a / 2 * ∑ v, u v ^ 2 := by
      have h2 : (N : ℝ) * ‖u‖ ≤ (N : ℝ) ^ 2 / (2 * a) + a / 2 * ‖u‖ ^ 2 := by
        rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ((N : ℝ) - a * ‖u‖)]
      nlinarith
    rw [Real.norm_of_nonneg (by positivity), hg, ← Real.exp_add C]
    refine (mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, hC]
    nlinarith [H u]

end Plumbing
