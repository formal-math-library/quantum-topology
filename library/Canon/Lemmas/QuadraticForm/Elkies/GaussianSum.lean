/-
Poisson summation for the Gaussian of a positive definite unimodular integral matrix.
-/
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Gaussian sums over a unimodular lattice

Let `A` be a symmetric positive definite integer matrix of determinant one and write `A[x]` for
`x ⬝ᵥ A *ᵥ x`.  Poisson summation turns the sum of `exp (-b A[x + m])` over the integer vectors
`m` into a multiple of the sum of `exp (-π² A[m] / b + 2πi (A m) ⬝ᵥ x)`.

## Main definitions

* `QuadraticForm.Elkies.value A x`: the real number `A[x]`.
* `QuadraticForm.Elkies.latticeSum A x τ`: the sum of `exp (πiτ A[x + m])` over the integer vectors `m`.

## Main results

* `QuadraticForm.Elkies.summable_exp_value`: the majorant of these sums converges, locally uniformly in `x`.
* `QuadraticForm.Elkies.poisson`: Poisson summation.
-/

open Complex MeasureTheory Set Matrix
open scoped Real MatrixOrder

noncomputable section

namespace QuadraticForm.Elkies

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

/-- The matrix `A` with real entries. -/
def realMatrix : Matrix (Fin n) (Fin n) ℝ := A.map (Int.castRingHom ℝ)

/-- The value `A[x]` of the quadratic form of `A` on the real vector `x`. -/
def value (x : Fin n → ℝ) : ℝ := x ⬝ᵥ realMatrix A *ᵥ x

/-- An integer vector as a real vector. -/
def toReal (m : Fin n → ℤ) : Fin n → ℝ := fun i => (m i : ℝ)

/-- The sum of `exp (πiτ A[x + m])` over the integer vectors `m`. -/
def latticeSum (x : Fin n → ℝ) (τ : ℂ) : ℂ :=
  ∑' m : Fin n → ℤ, cexp (π * I * τ * value A (x + toReal m))

variable {A}

/-- A positive definite real matrix is `Tᵀ T` for an invertible `T`. -/
theorem exists_sqrt (hA : (realMatrix A).PosDef) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ Tᵀ * T = realMatrix A := by
  have h0 : 0 ≤ realMatrix A := nonneg_iff_posSemidef.2 hA.posSemidef
  set T := CFC.sqrt (realMatrix A) with hT
  have hmul : T * T = realMatrix A := CFC.sqrt_mul_sqrt_self _ h0
  have hsym : Tᵀ = T := by
    have : T.IsHermitian := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (realMatrix A))).isHermitian
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
  refine ⟨T, ?_, by rw [hsym, hmul]⟩
  have := hA.det_pos
  rw [← hmul, det_mul] at this
  exact isUnit_iff_ne_zero.2 fun h => by simp [h] at this

/-- The value of the form is the squared length of the image under a square root. -/
theorem value_eq_sum_sq {T : Matrix (Fin n) (Fin n) ℝ} (hT : Tᵀ * T = realMatrix A)
    (x : Fin n → ℝ) : value A x = ∑ i, (T *ᵥ x) i ^ 2 := by
  rw [value, ← hT, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

/-- The product of two convergent Gaussian series over integer vectors of length `n`. -/
theorem summable_exp_neg_mul_sum_sq {c : ℝ} (hc : 0 < c) :
    ∀ n : ℕ, Summable fun m : Fin n → ℤ => Real.exp (-c * ∑ i, (m i : ℝ) ^ 2)
  | 0 => Summable.of_finite
  | n + 1 => by
    have h1 : Summable fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2) := by
      have hτ : 0 < (((c / π : ℝ) : ℂ) * I).im := by
        simpa using div_pos hc Real.pi_pos
      have := ((summable_jacobiTheta₂_term_iff 0 (((c / π : ℝ) : ℂ) * I)).2 hτ).norm
      refine this.congr fun k => ?_
      rw [norm_jacobiTheta₂_term]
      simp only [zero_im, mul_zero, sub_zero, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        add_zero]
      congr 1
      field_simp
    have h2 := h1.mul_of_nonneg (summable_exp_neg_mul_sum_sq hc n) (fun _ => (Real.exp_pos _).le)
      fun _ => (Real.exp_pos _).le
    refine ((Fin.consEquiv fun _ => ℤ).summable_iff).1 ?_
    refine h2.congr fun p => ?_
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, ← Real.exp_add]
    ring_nf

/-- A positive definite form dominates a multiple of the sum of the squares. -/
theorem exists_le_value (hA : (realMatrix A).PosDef) :
    ∃ c > 0, ∀ x, c * ∑ i, x i ^ 2 ≤ value A x := by
  obtain ⟨T, hT, hTT⟩ := exists_sqrt hA
  set C : ℝ := ∑ i, ∑ j, T⁻¹ i j ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨(C + 1)⁻¹, by positivity, fun x => ?_⟩
  rw [value_eq_sum_sq hTT, inv_mul_le_iff₀ (by positivity)]
  have hx : x = T⁻¹ *ᵥ (T *ᵥ x) := by rw [mulVec_mulVec, nonsing_inv_mul T hT, one_mulVec]
  calc ∑ i, x i ^ 2 = ∑ i, (T⁻¹ *ᵥ (T *ᵥ x)) i ^ 2 := by rw [← hx]
    _ ≤ ∑ i, (∑ j, T⁻¹ i j ^ 2) * ∑ j, (T *ᵥ x) j ^ 2 := by
      gcongr with i
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => T⁻¹ i j) (T *ᵥ x)
    _ = C * ∑ j, (T *ᵥ x) j ^ 2 := by rw [hC, Finset.sum_mul]
    _ ≤ (C + 1) * ∑ j, (T *ᵥ x) j ^ 2 := by gcongr; linarith

/-- On a bounded set of `x` the terms `exp (-t A[x + m])` have a convergent majorant. -/
theorem exists_majorant (hA : (realMatrix A).PosDef) {t : ℝ} (ht : 0 < t) (R : ℝ) :
    ∃ u : (Fin n → ℤ) → ℝ, Summable u ∧ ∀ (x : Fin n → ℝ), (∀ i, |x i| ≤ R) →
      ∀ m, Real.exp (-t * value A (x + toReal m)) ≤ u m := by
  obtain ⟨c, hc, hle⟩ := exists_le_value hA
  refine ⟨fun m => Real.exp (t * c * n * R ^ 2) * Real.exp (-(t * c / 2) * ∑ i, (m i : ℝ) ^ 2),
    (summable_exp_neg_mul_sum_sq (by positivity) n).mul_left _, fun x hx m => ?_⟩
  simp only [← Real.exp_add, Real.exp_le_exp]
  have h1 : (1 / 2) * ∑ i, (m i : ℝ) ^ 2 - n * R ^ 2 ≤ ∑ i, (x + toReal m) i ^ 2 := by
    have : ∀ i : Fin n, (1 / 2) * (m i : ℝ) ^ 2 - R ^ 2 ≤ (x + toReal m) i ^ 2 := by
      intro i
      have := sq_le_sq' (abs_le.1 (hx i)).1 (abs_le.1 (hx i)).2
      simp only [Pi.add_apply, toReal]
      nlinarith [sq_nonneg (2 * x i + (m i : ℝ))]
    calc _ = ∑ i : Fin n, ((1 / 2) * (m i : ℝ) ^ 2 - R ^ 2) := by
          simp [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => this i
  have h2 : t * (c * ((1 / 2) * ∑ i, (m i : ℝ) ^ 2 - n * R ^ 2)) ≤ t * value A (x + toReal m) := by
    gcongr
    exact le_trans (by gcongr) (hle _)
  nlinarith [h2]

/-- The norm of a term of a lattice sum. -/
theorem norm_exp_value (τ : ℂ) (x : Fin n → ℝ) :
    ‖cexp (π * I * τ * value A x)‖ = Real.exp (-(π * τ.im) * value A x) := by
  rw [Complex.norm_exp]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring_nf

/-- A lattice sum converges absolutely in the upper half plane. -/
theorem summable_exp_value (hA : (realMatrix A).PosDef) {τ : ℂ} (hτ : 0 < τ.im) (x : Fin n → ℝ) :
    Summable fun m => ‖cexp (π * I * τ * value A (x + toReal m))‖ := by
  obtain ⟨u, hu, hle⟩ := exists_majorant hA (mul_pos Real.pi_pos hτ) (∑ i, |x i|)
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hu
  rw [norm_exp_value]
  exact hle x (fun i => Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)) m

/-- The Gaussian of the form. -/
def gaussian (A : Matrix (Fin n) (Fin n) ℤ) (b : ℂ) (x : Fin n → ℝ) : ℂ :=
  cexp (-b * value A x)

/-- The norm of the Gaussian. -/
theorem norm_gaussian (b : ℂ) (x : Fin n → ℝ) :
    ‖gaussian A b x‖ = Real.exp (-b.re * value A x) := by
  simp [gaussian, Complex.norm_exp, mul_re]

/-- The form is continuous. -/
theorem continuous_value : Continuous (value A) := by
  unfold value
  simp only [dotProduct, mulVec]
  fun_prop

/-- The Gaussian is continuous. -/
theorem continuous_gaussian (b : ℂ) : Continuous (gaussian A b) := by
  unfold gaussian
  exact Complex.continuous_exp.comp
    (continuous_const.mul (continuous_ofReal.comp continuous_value))

/-- The half open unit cube. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)}

/-- The cube is measurable. -/
theorem measurableSet_cube : MeasurableSet (cube n) := by
  rw [show cube n = Set.pi univ fun _ => Ioc (0 : ℝ) (0 + 1) by ext x; simp [cube]]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- The translates of the cube by the integer vectors are disjoint. -/
theorem pairwise_disjoint_cube :
    Pairwise (Function.onFun Disjoint fun m : Fin n → ℤ => (fun x => x + toReal m) '' cube n) := by
  intro m m' hne
  refine Set.disjoint_left.2 fun y hy hy' => hne ?_
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨x', hx', he⟩ := hy'
  funext i
  have h1 := hx i
  have h2 := hx' i
  have h3 : x' i + (m' i : ℝ) = x i + (m i : ℝ) := congrFun he i
  simp only [mem_Ioc, zero_add] at h1 h2
  have h4 : ((m i - m' i : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h5 : (-1 : ℝ) < ((m i - m' i : ℤ) : ℝ) := by push_cast; linarith
  have h6 : m i - m' i < 1 := by exact_mod_cast h4
  have h7 : (-1 : ℤ) < m i - m' i := by exact_mod_cast h5
  omega

/-- The translates of the cube by the integer vectors cover the space. -/
theorem iUnion_cube : (⋃ m : Fin n → ℤ, (fun x => x + toReal m) '' cube n) = univ := by
  refine eq_univ_of_forall fun y => mem_iUnion.2 ⟨fun i => ⌈y i⌉ - 1, ?_⟩
  refine ⟨y - toReal fun i => ⌈y i⌉ - 1, fun i => ?_, by simp⟩
  have h1 := Int.le_ceil (y i)
  have h2 := Int.ceil_lt_add_one (y i)
  simp only [Pi.sub_apply, toReal, Int.cast_sub, Int.cast_one, mem_Ioc, zero_add]
  constructor <;> linarith

/-- An integral over the space is the sum of the integrals of the translates over the cube. -/
theorem hasSum_setIntegral_cube {f : (Fin n → ℝ) → ℂ} (hf : Integrable f) :
    HasSum (fun m : Fin n → ℤ => ∫ x in cube n, f (x + toReal m)) (∫ x, f x) := by
  have hmeas : ∀ m : Fin n → ℤ, MeasurableSet ((fun x => x + toReal m) '' cube n) := fun m =>
    (measurableEmbedding_addRight (toReal m)).measurableSet_image' measurableSet_cube
  have h := hasSum_integral_iUnion (μ := volume) (f := f) hmeas pairwise_disjoint_cube
    hf.integrableOn
  rw [iUnion_cube, setIntegral_univ] at h
  refine h.congr_fun fun m => ?_
  exact ((measurePreserving_add_right volume (toReal m)).setIntegral_image_emb
    (measurableEmbedding_addRight (toReal m)) f (cube n)).symm

/-- The character `x ↦ exp (-2πi k ⬝ᵥ x)`. -/
def character (k : Fin n → ℤ) (x : Fin n → ℝ) : ℂ :=
  cexp (-(2 * π * I) * ∑ i, (k i : ℂ) * (x i : ℂ))

/-- A character does not change under integer translations. -/
theorem character_add (k m : Fin n → ℤ) (x : Fin n → ℝ) :
    character k (x + toReal m) = character k x := by
  simp only [character, Pi.add_apply, toReal, ofReal_add, ofReal_intCast, mul_add,
    Finset.sum_add_distrib, Complex.exp_add, mul_eq_left₀ (Complex.exp_ne_zero _)]
  rw [show -(2 * π * I) * ∑ i, (k i : ℂ) * (m i : ℂ) =
    ((-∑ i, k i * m i : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- A character has norm one. -/
theorem norm_character (k : Fin n → ℤ) (x : Fin n → ℝ) : ‖character k x‖ = 1 := by
  rw [character, Complex.norm_exp]
  simp [mul_re, mul_im, Complex.re_sum, Complex.im_sum]

/-- The multiplication by the basic character on the torus. -/
theorem mFourier_coe (k : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier (-k) (fun i => (x i : UnitAddCircle)) = character k x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, character,
    ← Complex.exp_sum, Finset.mul_sum, Pi.neg_apply, Int.cast_neg, ofReal_one, div_one]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The Gaussian against a character at `A m`. -/
theorem integral_gaussian_character (hA : (realMatrix A).PosDef) (hdet : A.det = 1) {b : ℂ}
    (hb : 0 < b.re) (m : Fin n → ℤ) :
    Integrable (fun x => character (A *ᵥ m) x * gaussian A b x) ∧
      ∫ x, character (A *ᵥ m) x * gaussian A b x =
        (π / b) ^ (Fintype.card (Fin n) / 2 : ℂ) *
          cexp (-(π : ℂ) ^ 2 * value A (toReal m) / b) := by
  obtain ⟨T, hT, hTT⟩ := exists_sqrt hA
  have hd : (realMatrix A).det = 1 := by
    rw [realMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_one]
  have habs : |T.det| = 1 := by
    rw [← hTT, det_mul, det_transpose] at hd
    nlinarith [abs_nonneg T.det, abs_mul_abs_self T.det]
  set c : Fin n → ℂ := fun i => -(2 * π * I) * ((T *ᵥ toReal m) i : ℝ) with hc
  set g : (Fin n → ℝ) → ℂ := fun v => cexp (-b * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i) with hg
  have key : ∀ x, character (A *ᵥ m) x * gaussian A b x = g (T *ᵥ x) := by
    intro x
    have h1 : ∑ i, ((A *ᵥ m) i : ℝ) * x i = ∑ i, (T *ᵥ toReal m) i * (T *ᵥ x) i := by
      have hAm : (fun i => ((A *ᵥ m) i : ℝ)) = realMatrix A *ᵥ toReal m := by
        funext i
        exact RingHom.map_mulVec (Int.castRingHom ℝ) A m i
      calc ∑ i, ((A *ᵥ m) i : ℝ) * x i = (realMatrix A *ᵥ toReal m) ⬝ᵥ x := by
            rw [← hAm]; rfl
        _ = _ := by
            rw [← hTT, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, vecMul_transpose,
              dotProduct_comm]
            rfl
    rw [character, gaussian, hg, ← Complex.exp_add]
    congr 1
    rw [value_eq_sum_sq hTT]
    have h2 : ∑ i, (((A *ᵥ m) i : ℤ) : ℂ) * (x i : ℂ) =
        ∑ i, (((T *ᵥ toReal m) i : ℝ) : ℂ) * (((T *ᵥ x) i : ℝ) : ℂ) := by exact_mod_cast h1
    rw [h2, hc]
    simp only [mul_assoc, ← Finset.mul_sum]
    push_cast
    ring
  have hdne : T.det ≠ 0 := hT.ne_zero
  have hmp : MeasurePreserving (fun x => T *ᵥ x) (volume : Measure (Fin n → ℝ)) volume := by
    refine ⟨(Continuous.matrix_mulVec continuous_const continuous_id).measurable, ?_⟩
    have := Real.map_matrix_volume_pi_eq_smul_volume_pi hdne
    rw [abs_inv, habs, inv_one, ENNReal.ofReal_one, one_smul] at this
    exact this
  have hemb : MeasurableEmbedding fun x : Fin n → ℝ => T *ᵥ x :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurableEmbedding
      (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det T).2 hT))
  refine ⟨?_, ?_⟩
  · rw [funext key]
    exact (hmp.integrable_comp_emb hemb).2
      (GaussianFourier.integrable_cexp_neg_mul_sum_add hb c)
  · rw [funext key, hmp.integral_comp hemb g, hg, GaussianFourier.integral_cexp_neg_mul_sum_add hb c]
    congr 2
    have hsum : ∑ i, c i ^ 2 = -(4 * (π : ℂ) ^ 2) * value A (toReal m) := by
      rw [value_eq_sum_sq hTT]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc]
      linear_combination (4 * (π : ℂ) ^ 2 * (((T *ᵥ toReal m) i : ℝ) : ℂ) ^ 2) * I_sq
    rw [hsum]
    have hb0 : b ≠ 0 := fun h => by simp [h] at hb
    field_simp

/-- A vector of integers is `A m` for exactly one `m` when the determinant is one. -/
theorem mulVec_bijective (hdet : A.det = 1) : Function.Bijective fun m : Fin n → ℤ => A *ᵥ m := by
  have hu : IsUnit A.det := by simp [hdet]
  refine ⟨mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).2 hu), fun k => ⟨A⁻¹ *ᵥ k, ?_⟩⟩
  simp [mulVec_mulVec, mul_nonsing_inv A hu]

/-- **Poisson summation** for the Gaussian of a positive definite form of determinant one. -/
theorem poisson (hA : (realMatrix A).PosDef) (hdet : A.det = 1) {b : ℂ} (hb : 0 < b.re)
    (x : Fin n → ℝ) :
    ∑' m : Fin n → ℤ, gaussian A b (x + toReal m) =
      (π / b) ^ (Fintype.card (Fin n) / 2 : ℂ) * ∑' m : Fin n → ℤ,
        cexp (-(π : ℂ) ^ 2 * value A (toReal m) / b) * (starRingEnd ℂ) (character (A *ᵥ m) x) := by
  set F : (Fin n → ℝ) → ℂ := fun y => ∑' m : Fin n → ℤ, gaussian A b (y + toReal m) with hF
  have hcont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    obtain ⟨u, hu, hle⟩ := exists_majorant hA hb ((∑ i, |y i|) + 1)
    have hon : ContinuousOn F (Metric.closedBall y 1) := by
      refine continuousOn_tsum (fun m => ((continuous_gaussian b).comp
        (continuous_id.add continuous_const)).continuousOn) hu fun m z hz => ?_
      simp only [norm_gaussian]
      refine hle z (fun i => ?_) m
      have h1 : |z i - y i| ≤ 1 :=
        le_trans (norm_le_pi_norm (z - y) i) (by simpa [dist_eq_norm] using hz)
      have h2 := Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
      calc |z i| = |y i + (z i - y i)| := by ring_nf
        _ ≤ |y i| + |z i - y i| := abs_add_le _ _
        _ ≤ _ := by linarith
    exact hon.continuousAt (Metric.closedBall_mem_nhds y one_pos)
  have hper : ∀ y (k : Fin n → ℤ), F (y + toReal k) = F y := by
    intro y k
    simp only [hF]
    rw [← (Equiv.addLeft k).tsum_eq fun m => gaussian A b (y + toReal m)]
    refine tsum_congr fun m => ?_
    congr 1
    funext i
    simp [toReal]
    ring
  set q : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun y i => (y i : UnitAddCircle) with hq
  have hqq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  obtain ⟨G, hG⟩ : ∃ G : UnitAddTorus (Fin n) → ℂ, ∀ y, G (q y) = F y := by
    refine ⟨fun t => F (Function.surjInv hqq.surjective t), fun y => ?_⟩
    have hy : q (Function.surjInv hqq.surjective (q y)) = q y := Function.surjInv_eq _ _
    have : ∀ i, ∃ k : ℤ, Function.surjInv hqq.surjective (q y) i = y i + k := by
      intro i
      have h := congrFun hy i
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h.symm)
      exact ⟨k, by simp at hk; linarith⟩
    choose k hk using this
    dsimp only
    rw [show Function.surjInv hqq.surjective (q y) = y + toReal k by funext i; simp [toReal, hk i]]
    exact hper y k
  have hGc : Continuous G := by
    rw [hqq.isQuotientMap.continuous_iff, show G ∘ q = F from funext hG]
    exact hcont
  have hcoef : ∀ m : Fin n → ℤ, UnitAddTorus.mFourierCoeff G (A *ᵥ m) =
      (π / b) ^ (Fintype.card (Fin n) / 2 : ℂ) *
        cexp (-(π : ℂ) ^ 2 * value A (toReal m) / b) := by
    intro m
    obtain ⟨hint, hval⟩ := integral_gaussian_character hA hdet hb m
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ 0, ← hval,
      ← (hasSum_setIntegral_cube hint).tsum_eq]
    obtain ⟨u, hu, hle⟩ := exists_majorant hA hb 1
    have hswap := (hasSum_integral_of_dominated_convergence (μ := volume.restrict (cube n))
      (F := fun (k : Fin n → ℤ) (y : Fin n → ℝ) =>
        character (A *ᵥ m) (y + toReal k) * gaussian A b (y + toReal k))
      (f := fun y => character (A *ᵥ m) y * F y)
      (fun k _ => u k) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_).tsum_eq
    · rw [hswap]
      change ∫ y in cube n, UnitAddTorus.mFourier (-(A *ᵥ m)) (q y) • G (q y) = _
      refine setIntegral_congr_fun measurableSet_cube fun y _ => ?_
      rw [hG, smul_eq_mul, ← mFourier_coe]
    · refine Continuous.aestronglyMeasurable ?_
      simp only [character]
      exact (Complex.continuous_exp.comp (by fun_prop)).mul
        ((continuous_gaussian b).comp (continuous_id.add continuous_const))
    · filter_upwards [ae_restrict_mem measurableSet_cube] with y hy
      rw [norm_mul, norm_character, one_mul, norm_gaussian]
      refine hle y (fun i => ?_) k
      have := hy i
      simp only [mem_Ioc, zero_add] at this
      rw [abs_le]; constructor <;> linarith
    · exact Filter.Eventually.of_forall fun _ => hu
    · have : volume (cube n) ≠ ⊤ := by
        rw [show cube n = Set.pi univ fun _ => Ioc (0 : ℝ) (0 + 1) by ext x; simp [cube],
          Real.volume_pi_Ioc]
        simp
      exact integrableOn_const (C := ∑' k, u k) this
    · filter_upwards [ae_restrict_mem measurableSet_cube] with y hy
      simp only [character_add]
      refine (Summable.hasSum ?_).mul_left _
      refine .of_norm (.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hu)
      rw [norm_gaussian]
      refine hle y (fun i => ?_) k
      have := hy i
      simp only [mem_Ioc, zero_add] at this
      rw [abs_le]; constructor <;> linarith
  have hbij := mulVec_bijective hdet
  have hsummable : Summable (UnitAddTorus.mFourierCoeff G) := by
    refine (Equiv.ofBijective _ hbij).summable_iff.1 ?_
    refine Summable.congr ?_ fun m => (hcoef m).symm
    refine Summable.mul_left _ (.of_norm ?_)
    have hb0 : b ≠ 0 := fun h => by simp [h] at hb
    set τ : ℂ := I * π / b with hτ
    have him : 0 < τ.im := by
      rw [hτ, div_eq_mul_inv, mul_assoc, I_mul_im, re_ofReal_mul, inv_re]
      have := normSq_pos.2 hb0
      positivity
    refine (summable_exp_value hA him 0).congr fun m => ?_
    rw [zero_add, hτ]
    congr 2
    field_simp
    linear_combination (value A (toReal m) : ℂ) * I_sq
  have hsum := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := ⟨G, hGc⟩) hsummable
    (q x)).tsum_eq
  simp only [ContinuousMap.coe_mk, hG] at hsum
  rw [show (∑' m : Fin n → ℤ, gaussian A b (x + toReal m)) = F x from rfl, ← hsum,
    ← (Equiv.ofBijective _ hbij).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [Equiv.ofBijective_apply, smul_eq_mul, hcoef, ← mFourier_coe, UnitAddTorus.mFourier_neg,
    Complex.conj_conj]
  ring

end QuadraticForm.Elkies
