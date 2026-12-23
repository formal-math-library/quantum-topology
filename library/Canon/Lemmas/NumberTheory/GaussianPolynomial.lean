/-
The Fourier transform of Gaussian times polynomial functions.
-/
import Canon.NumberTheory.Automorphic.JacquetLanglands.LocalZeta
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The Fourier transform of Gaussian times polynomial functions

A Fourier transform that sends a Gaussian to a multiple of another one sends the polynomial
multiples of the first to polynomial multiples of the second, since it turns the product with a
coordinate into a derivative.

## Main result

* `GaussianPolynomial.fourierIntegral_mem`: the transform of a polynomial multiple.
-/

open MeasureTheory ComplexConjugate FourierTransform VectorFourier

noncomputable section

namespace GaussianPolynomial

variable {V W ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The coordinates and their conjugates. -/
def coord (z : κ → W →L[ℝ] ℂ) : κ ⊕ κ → W →L[ℝ] ℂ :=
  Sum.elim z fun i => (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (z i)

/-- The value of a polynomial in the coordinates and their conjugates. -/
def value (z : κ → W →L[ℝ] ℂ) (P : MvPolynomial (κ ⊕ κ) ℂ) (w : W) : ℂ :=
  MvPolynomial.aeval (fun j => coord z j w) P

/-- The derivative of polynomials in the direction of a vector. -/
def along (z : κ → W →L[ℝ] ℂ) (u : W) :
    Derivation ℂ (MvPolynomial (κ ⊕ κ) ℂ) (MvPolynomial (κ ⊕ κ) ℂ) :=
  MvPolynomial.mkDerivation ℂ fun j => MvPolynomial.C (coord z j u)

/-- The values of a polynomial are differentiable. -/
theorem exists_hasFDerivAt (z : κ → W →L[ℝ] ℂ) (P : MvPolynomial (κ ⊕ κ) ℂ) (w : W) :
    ∃ D : W →L[ℝ] ℂ, HasFDerivAt (value z P) D w ∧ ∀ u, D u = value z (along z u P) w := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, fun u => ?_⟩
    · have : value z (MvPolynomial.C a) = fun _ => a := funext fun w => by simp [value]
      rw [this]
      exact hasFDerivAt_const a w
    · simp [value, along]
  | add p q hp hq =>
    obtain ⟨D, hD, hD'⟩ := hp
    obtain ⟨D₂, hD₂, hD₂'⟩ := hq
    refine ⟨D + D₂, ?_, fun u => ?_⟩
    · have : value z (p + q) = value z p + value z q := funext fun w => by simp [value]
      rw [this]
      exact hD.add hD₂
    · rw [add_apply, hD', hD₂']
      simp [value]
  | mul_X p j hp =>
    obtain ⟨D, hD, hD'⟩ := hp
    refine ⟨value z p w • coord z j + coord z j w • D, ?_, fun u => ?_⟩
    · have : value z (p * MvPolynomial.X j) = value z p * coord z j :=
        funext fun w => by simp [value]
      rw [this]
      exact hD.mul (coord z j).hasFDerivAt
    · rw [add_apply, smul_apply, smul_apply, hD']
      simp [value, along, MvPolynomial.mkDerivation_X]

/-- The values of a polynomial are continuous. -/
theorem continuous_value (z : κ → W →L[ℝ] ℂ) (P : MvPolynomial (κ ⊕ κ) ℂ) :
    Continuous (value z P) :=
  continuous_iff_continuousAt.2 fun w => (exists_hasFDerivAt z P w).choose_spec.1.continuousAt

variable [Fintype ι] [Fintype κ]

/-- The exponent of the Gaussian. -/
def exponent (κ : Type*) [Fintype κ] (c : ℝ) : MvPolynomial (κ ⊕ κ) ℂ :=
  MvPolynomial.C (-(c : ℂ)) * ∑ i, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)

/-- A polynomial times the Gaussian. -/
def multiple (c : ℝ) (z : κ → W →L[ℝ] ℂ) (P : MvPolynomial (κ ⊕ κ) ℂ) (w : W) : ℂ :=
  Complex.exp (value z (exponent κ c) w) * value z P w

/-- The members of the space. -/
theorem mem_iff {c : ℝ} {z : κ → W →L[ℝ] ℂ} {f : W → ℂ} :
    f ∈ gaussianPolynomialSpace c (fun i => ⇑(z i)) ↔ ∃ P, multiple c z P = f := by
  have h : ∀ w, (fun j => coord z j w) = Sum.elim (fun i => z i w) fun i => conj (z i w) :=
    fun w => funext fun j => by cases j <;> simp [coord]
  refine exists_congr fun P => (Eq.congr_left (funext fun w => ?_)).symm
  simp [multiple, value, exponent, h]

/-- The derivative of a polynomial times the Gaussian. -/
theorem exists_hasFDerivAt_multiple (c : ℝ) (z : κ → W →L[ℝ] ℂ) (P : MvPolynomial (κ ⊕ κ) ℂ)
    (w : W) : ∃ D : W →L[ℝ] ℂ, HasFDerivAt (multiple c z P) D w ∧ ∀ u,
      D u = multiple c z (along z u (exponent κ c) * P + along z u P) w := by
  obtain ⟨D, hD, hD'⟩ := exists_hasFDerivAt z (exponent κ c) w
  obtain ⟨D₂, hD₂, hD₂'⟩ := exists_hasFDerivAt z P w
  refine ⟨_, hD.cexp.mul hD₂, fun u => ?_⟩
  rw [add_apply, smul_apply, smul_apply, smul_apply, hD', hD₂']
  simp only [multiple, value, map_add, map_mul, smul_eq_mul]
  ring

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {c : ℝ} {z : ι → V →L[ℝ] ℂ}

/-- When the Gaussian has all moments, so have its polynomial multiples. -/
theorem integrable_pow_mul (h : ∀ k : ℕ, Integrable (fun v => ‖v‖ ^ k * ‖multiple c z 1 v‖) μ)
    (P : MvPolynomial (ι ⊕ ι) ℂ) (k : ℕ) :
    Integrable (fun v => ‖v‖ ^ k * ‖multiple c z P v‖) μ := by
  have hm : ∀ (P) (k : ℕ), AEStronglyMeasurable (fun v => ‖v‖ ^ k * ‖multiple c z P v‖) μ :=
    fun P k => ((continuous_norm.pow k).mul ((Complex.continuous_exp.comp
      (continuous_value z _)).mul (continuous_value z P)).norm).aestronglyMeasurable
  induction P using MvPolynomial.induction_on generalizing k with
  | C a =>
    refine ((h k).mul_const ‖a‖).congr (.of_forall fun v => ?_)
    simp [multiple, value, mul_assoc]
  | add p q hp hq =>
    refine ((hp k).add (hq k)).mono' (hm _ k) (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : multiple c z (p + q) v = multiple c z p v + multiple c z q v := by
      simp [multiple, value, mul_add]
    rw [this]
    exact norm_add_le _ _
  | mul_X p j hp =>
    refine ((hp (k + 1)).const_mul ‖coord z j‖).mono' (hm _ k) (.of_forall fun v => ?_)
    have : multiple c z (p * MvPolynomial.X j) v = multiple c z p v * coord z j v := by
      simp [multiple, value, mul_assoc]
    rw [Real.norm_of_nonneg (by positivity), this, norm_mul]
    calc ‖v‖ ^ k * (‖multiple c z p v‖ * ‖coord z j v‖) ≤
        ‖v‖ ^ k * (‖multiple c z p v‖ * (‖coord z j‖ * ‖v‖)) := by
          gcongr
          exact (coord z j).le_opNorm v
      _ = ‖coord z j‖ * (‖v‖ ^ (k + 1) * ‖multiple c z p v‖) := by ring

/-- **The transform of a polynomial times a Gaussian**, when the Gaussian is sent to a multiple of
another one. -/
theorem fourierIntegral_mem [SecondCountableTopology V] (L : V →L[ℝ] W →L[ℝ] ℝ) {c' : ℝ}
    {z' : κ → W →L[ℝ] ℂ} {a : ℂ}
    (h : ∀ k : ℕ, Integrable (fun v => ‖v‖ ^ k * ‖multiple c z 1 v‖) μ)
    (ha : ∀ w, fourierIntegral 𝐞 μ L.toLinearMap₁₂ (multiple c z 1) w = a * multiple c' z' 1 w)
    (hL : ∀ i, ∃ u u', ∀ v, z i v = L v u + L v u' * Complex.I) {f : V → ℂ}
    (hf : f ∈ gaussianPolynomialSpace c fun i => ⇑(z i)) :
    fourierIntegral 𝐞 μ L.toLinearMap₁₂ f ∈ gaussianPolynomialSpace c' fun i => ⇑(z' i) := by
  obtain ⟨P, rfl⟩ := mem_iff.1 hf
  clear hf
  refine mem_iff.2 ?_
  have hi : ∀ P, Integrable (multiple c z P) μ ∧
      Integrable (fun v => ‖v‖ * ‖multiple c z P v‖) μ := fun P => by
    have h0 := integrable_pow_mul h P 0
    have h1 := integrable_pow_mul h P 1
    simp only [pow_zero, one_mul, pow_one] at h0 h1
    exact ⟨(integrable_norm_iff (((Complex.continuous_exp.comp (continuous_value z _)).mul
      (continuous_value z P)).aestronglyMeasurable)).1 h0, h1⟩
  have hL' : ∀ j, ∃ u u', ∀ v, coord z j v = L v u + L v u' * Complex.I := by
    rintro (i | i) <;> obtain ⟨u, u', hu⟩ := hL i
    · exact ⟨u, u', hu⟩
    · exact ⟨u, -u', fun v => by simp [coord, hu]⟩
  have hLc : Continuous fun p : V × W => L.toLinearMap₁₂ p.1 p.2 := L.continuous₂
  induction P using MvPolynomial.induction_on with
  | C b =>
    refine ⟨MvPolynomial.C (b * a), funext fun w => ?_⟩
    have : multiple c z (MvPolynomial.C b) = b • multiple c z 1 := funext fun v => by
      simp [multiple, value, mul_comm]
    rw [this, fourierIntegral_const_smul, Pi.smul_apply, ha]
    simp [multiple, value]
    ring
  | add p q hp hq =>
    obtain ⟨Q, hQ⟩ := hp
    obtain ⟨R, hR⟩ := hq
    refine ⟨Q + R, ?_⟩
    have : multiple c z (p + q) = multiple c z p + multiple c z q := funext fun v => by
      simp [multiple, value, mul_add]
    rw [this, fourierIntegral_add Real.continuous_fourierChar hLc (hi p).1 (hi q).1, ← hQ, ← hR]
    funext w
    simp [multiple, value, mul_add]
  | mul_X p j hp =>
    obtain ⟨Q, hQ⟩ := hp
    have hs : Integrable (fourierSMulRight L (multiple c z p)) μ :=
      ((hi p).2.const_mul (2 * Real.pi * ‖L‖)).mono' (hi p).1.1.fourierSMulRight
        (.of_forall fun v => (norm_fourierSMulRight_le L _ v).trans_eq (by ring))
    let S : W → MvPolynomial (κ ⊕ κ) ℂ := fun u => along z' u (exponent κ c') * Q + along z' u Q
    have hS : ∀ u w, fourierIntegral 𝐞 μ L.toLinearMap₁₂
        (fun v => fourierSMulRight L (multiple c z p) v u) w = multiple c' z' (S u) w := by
      intro u w
      obtain ⟨D, hD, hD'⟩ := exists_hasFDerivAt_multiple c' z' Q w
      rw [hQ] at hD
      rw [← Real.fourierIntegral_continuousLinearMap_apply' hs, ← hD',
        hD.unique (hasFDerivAt_fourierIntegral L (hi p).1 (hi p).2 w)]
    obtain ⟨u, u', hu⟩ := hL' j
    let b : ℂ := -(2 * Real.pi * Complex.I)
    have hb : b ≠ 0 := neg_ne_zero.2 Complex.two_pi_I_ne_zero
    refine ⟨MvPolynomial.C b⁻¹ * S u + MvPolynomial.C (b⁻¹ * Complex.I) * S u', ?_⟩
    have : multiple c z (p * MvPolynomial.X j) =
        b⁻¹ • (fun v => fourierSMulRight L (multiple c z p) v u) +
          (b⁻¹ * Complex.I) • fun v => fourierSMulRight L (multiple c z p) v u' := by
      funext v
      have h1 : multiple c z (p * MvPolynomial.X j) v = multiple c z p v * coord z j v := by
        simp [multiple, value, mul_assoc]
      rw [h1, hu, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, fourierSMulRight_apply,
        fourierSMulRight_apply]
      simp only [smul_eq_mul, Complex.real_smul]
      linear_combination (-(multiple c z p v * (L v u + L v u' * Complex.I))) * inv_mul_cancel₀ hb
    rw [this, fourierIntegral_add Real.continuous_fourierChar hLc
      ((hs.apply_continuousLinearMap u).smul b⁻¹)
      ((hs.apply_continuousLinearMap u').smul (b⁻¹ * Complex.I)), fourierIntegral_const_smul,
      fourierIntegral_const_smul]
    funext w
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hS, hS]
    simp [multiple, value]
    ring

section Complex

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The entries of complex matrices. -/
def entry {m n : Type*} (ij : m × n) : (m → n → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℂ) ij.2).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => n → ℂ) ij.1)

/-- Minus twice the real part of the trace of the product of two matrices. -/
def pairing (m n : Type*) [Fintype m] [Fintype n] : (m → n → ℂ) →L[ℝ] (n → m → ℂ) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun (y : m → n → ℂ) (x : n → m → ℂ) =>
      -2 * (Matrix.of y * Matrix.of x).trace.re)
    (fun y y' x => by
      rw [← Matrix.of_add_of, Matrix.add_mul, Matrix.trace_add, Complex.add_re, mul_add])
    (fun r y x => by
      rw [← Matrix.smul_of, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
        smul_eq_mul, mul_left_comm])
    (fun y x x' => by
      rw [← Matrix.of_add_of, Matrix.mul_add, Matrix.trace_add, Complex.add_re, mul_add])
    (fun r y x => by
      rw [← Matrix.smul_of, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
        smul_eq_mul, mul_left_comm])).toContinuousBilinearMap

/-- The Fourier transform of a Gaussian of one complex variable. -/
theorem integral_gaussian {b : ℝ} (hb : 0 < b) (w : ℂ) :
    ∫ z : ℂ, Complex.exp (2 * Real.pi * Complex.I * (z * w + conj (z * w))) *
      Complex.exp (-(b : ℂ) * (z * conj z)) =
        (Real.pi / b : ℂ) * Complex.exp (-(4 * Real.pi ^ 2 / b : ℂ) * (w * conj w)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (b : ℂ))
    (by simpa using hb) (4 * Real.pi * Complex.I) (conj w)
  have e : ∀ z : ℂ, Complex.exp (2 * Real.pi * Complex.I * (z * w + conj (z * w))) *
      Complex.exp (-(b : ℂ) * (z * conj z)) = Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 +
        4 * Real.pi * Complex.I * (inner ℝ (conj w) z : ℝ)) := fun z => by
    rw [← Complex.exp_add, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.add_conj,
      Complex.inner, Complex.conj_conj]
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [h, Complex.finrank_real_complex, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.norm_conj, show ((2 : ℕ) / 2 : ℂ) = 1 by norm_num, Complex.cpow_one, mul_pow,
    Complex.I_sq]
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  congr 2
  push_cast
  field_simp

/-- The Gaussian itself. -/
theorem multiple_one (c : ℝ) (z : κ → W →L[ℝ] ℂ) (w : W) :
    multiple c z 1 w = Complex.exp (-(c : ℂ) * ∑ i, z i w * conj (z i w)) := by
  simp [multiple, value, exponent, coord]

/-- The Gaussian of a matrix is the product of those of its entries. -/
theorem multiple_entry (c : ℝ) (y : m → n → ℂ) : multiple c (entry (m := m) (n := n)) 1 y =
    ∏ i, ∏ j, Complex.exp (-(c : ℂ) * (y i j * conj (y i j))) := by
  rw [multiple_one, Fintype.sum_prod_type, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Complex.exp_sum]
  rfl

/-- The exponential of a multiple of the square is a polynomial only when it is constant. -/
theorem eq_zero_of_eval_eq_exp {q : Polynomial ℂ} {a : ℂ}
    (h : ∀ t : ℝ, q.eval (t : ℂ) = Complex.exp (a * t ^ 2)) : a = 0 := by
  by_contra ha
  have hq : q ≠ 0 := fun h0 => by simpa [h0] using h 0
  have hd : ∀ t : ℝ, q.derivative.eval (t : ℂ) = (Polynomial.C (2 * a) * Polynomial.X * q).eval
      (t : ℂ) := fun t => by
    have h1 := (q.hasDerivAt (t : ℂ)).comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (a * t ^ 2))
        (Complex.exp (a * t ^ 2) * (a * (2 * t))) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp.pow 2).const_mul a).cexp
    rw [show (fun t : ℝ => q.eval (t : ℂ)) = _ from funext h] at h1
    rw [h1.unique h2]
    simp [h]
    ring
  have he : q.derivative = Polynomial.C (2 * a) * Polynomial.X * q :=
    Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      Complex.ofReal_injective).mono (Set.range_subset_iff.2 hd))
  have h1 := Polynomial.natDegree_derivative_le q
  rw [he, Polynomial.natDegree_mul (by simp [ha]) hq,
    Polynomial.natDegree_C_mul_X _ (mul_ne_zero two_ne_zero ha)] at h1
  omega

/-- The Gaussian in the space determines its width. -/
theorem gaussian_mem_iff [Nonempty m] [Nonempty n] {b c : ℝ} :
    (fun x : Matrix m n ℂ => Complex.exp (-(b : ℂ) * ∑ ij : m × n, x ij.1 ij.2 *
      conj (x ij.1 ij.2))) ∈ gaussianPolynomialSpace c (fun (ij : m × n) (x : Matrix m n ℂ) =>
        x ij.1 ij.2) ↔ b = c := by
  classical
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨i⟩ := ‹Nonempty m›
    obtain ⟨j⟩ := ‹Nonempty n›
    let v : m × n → Polynomial ℂ := fun k => if k = (i, j) then Polynomial.X else 0
    have h : ∀ t : ℝ, (MvPolynomial.aeval (Sum.elim v v) P).eval (t : ℂ) =
        Complex.exp ((c - b : ℝ) * t ^ 2) := fun t => by
      have h1 := congrFun hP (Matrix.single i j (t : ℂ))
      have h2 : ∑ ij : m × n, Matrix.single i j (t : ℂ) ij.1 ij.2 *
          conj (Matrix.single i j (t : ℂ) ij.1 ij.2) = (t : ℂ) ^ 2 := by
        rw [Finset.sum_eq_single (i, j) (fun k _ hk => ?_) (by simp)]
        · simp [sq]
        · rw [Matrix.single_apply_of_ne _ _ _ _ _ fun h => hk (Prod.ext h.1.symm h.2.symm),
            zero_mul]
      have h3 : (MvPolynomial.aeval (Sum.elim v v) P).eval (t : ℂ) = MvPolynomial.aeval
          (Sum.elim (fun ij : m × n => Matrix.single i j (t : ℂ) ij.1 ij.2)
            fun ij => conj (Matrix.single i j (t : ℂ) ij.1 ij.2)) P := by
        rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
        congr 2
        funext k
        have hk : ∀ k : m × n, (v k).eval (t : ℂ) = Matrix.single i j (t : ℂ) k.1 k.2 ∧
            (v k).eval (t : ℂ) = conj (Matrix.single i j (t : ℂ) k.1 k.2) := fun k => by
          by_cases h : k = (i, j)
          · simp [v, h]
          · rw [Matrix.single_apply_of_ne _ _ _ _ _ fun h' => h (Prod.ext h'.1.symm h'.2.symm)]
            simp [v, h]
        rcases k with k | k
        · exact (hk k).1
        · exact (hk k).2
      have h4 : Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2) * MvPolynomial.aeval
          (Sum.elim (fun ij : m × n => Matrix.single i j (t : ℂ) ij.1 ij.2)
            fun ij => conj (Matrix.single i j (t : ℂ) ij.1 ij.2)) P =
          Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2) := by
        rw [← h2]
        exact h1
      rw [h3, ← mul_right_inj' (Complex.exp_ne_zero (-(c : ℂ) * (t : ℂ) ^ 2)), h4,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have := eq_zero_of_eval_eq_exp h
    exact (sub_eq_zero.1 (Complex.ofReal_eq_zero.1 this)).symm
  · rintro rfl
    exact ⟨1, funext fun x => by simp⟩

/-- Gaussians of matrices are integrable. -/
theorem integrable_multiple_entry {c : ℝ} (hc : 0 < c) :
    Integrable (multiple c (entry (m := m) (n := n)) 1) := by
  have h1 : Integrable fun z : ℂ => Complex.exp (-(c : ℂ) * (z * conj z)) := by
    refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (c : ℂ))
      (by simpa using hc) 0 0).congr (.of_forall fun z => ?_)
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact (Integrable.fintype_prod (ι := m) fun _ => Integrable.fintype_prod (ι := n)
    fun _ => h1).congr (.of_forall fun y => (multiple_entry c y).symm)

/-- Gaussians of matrices have all moments. -/
theorem integrable_moment {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable fun y : m → n → ℂ => ‖y‖ ^ k * ‖multiple c (entry (m := m) (n := n)) 1 y‖ := by
  let N : (m → n → ℂ) → ℝ := fun y => ∑ i, ∑ j, ‖y i j‖ ^ 2
  have hN : ∀ y, ‖y‖ ^ 2 ≤ N y := fun y => by
    have h0 : 0 ≤ N y := by positivity
    rw [← Real.le_sqrt (norm_nonneg y) h0, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    rw [Real.le_sqrt (norm_nonneg _) h0]
    exact (Finset.single_le_sum (f := fun j => ‖y i j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖y i j‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i))
  have hg : ∀ (b : ℝ) (y : m → n → ℂ), ‖multiple b (entry (m := m) (n := n)) 1 y‖ =
      Real.exp (-b * N y) := fun b y => by
    have : ∑ ij : m × n, entry ij y * conj (entry ij y) = (N y : ℂ) := by
      rw [Fintype.sum_prod_type, Complex.ofReal_sum]
      simp only [Complex.ofReal_sum, Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Complex.mul_conj' _
    rw [multiple_one, this, Complex.norm_exp]
    simp
  refine ((integrable_multiple_entry (half_pos hc)).norm.const_mul
    (1 + k.factorial / (c / 2) ^ k)).mono' ?_ (.of_forall fun y => ?_)
  · exact ((continuous_norm.pow k).mul ((Complex.continuous_exp.comp
      (continuous_value _ _)).mul (continuous_value _ _)).norm).aestronglyMeasurable
  · have h0 : 0 ≤ N y := by positivity
    have h1 : ‖y‖ ^ k ≤ 1 + N y ^ k := by
      rcases le_total ‖y‖ 1 with h | h
      · exact (pow_le_one₀ (norm_nonneg y) h).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_left₀ (norm_nonneg y) ((le_self_pow₀ h two_ne_zero).trans (hN y)) k).trans
          (le_add_of_nonneg_left zero_le_one)
    have h2 : N y ^ k ≤ k.factorial / (c / 2) ^ k * Real.exp (c / 2 * N y) := by
      have h := Real.pow_div_factorial_le_exp (x := c / 2 * N y) (by positivity) k
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity), mul_pow] at h
      linarith
    have h3 : 1 ≤ Real.exp (c / 2 * N y) := Real.one_le_exp (by positivity)
    rw [Real.norm_of_nonneg (by positivity), hg, hg]
    calc ‖y‖ ^ k * Real.exp (-c * N y) ≤
        (1 + k.factorial / (c / 2) ^ k) * Real.exp (c / 2 * N y) * Real.exp (-c * N y) := by
          gcongr
          linarith
      _ = (1 + k.factorial / (c / 2) ^ k) * Real.exp (-(c / 2) * N y) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- **The space of Gaussian times polynomial functions of complex matrices is stable** under the
Fourier transform. -/
theorem integral_mem_schwartzOneComplex {f : Matrix m n ℂ → ℂ}
    (hf : f ∈ Matrix.schwartzOneComplex m n) :
    (fun x : Matrix n m ℂ => ∫ y : m → n → ℂ, Complex.exp (2 * Real.pi * Complex.I *
      ((Matrix.of y * x).trace + conj (Matrix.of y * x).trace)) * f (Matrix.of y)) ∈
        Matrix.schwartzOneComplex n m := by
  classical
  have hint : ∀ (x : n → m → ℂ) (y : m → n → ℂ),
      ((𝐞 (-(pairing m n).toLinearMap₁₂ y x) : Circle) : ℂ) = Complex.exp (2 * Real.pi * Complex.I *
        ((Matrix.of y * Matrix.of x).trace + conj (Matrix.of y * Matrix.of x).trace)) := by
    intro x y
    rw [Real.fourierChar_apply, Complex.add_conj]
    show Complex.exp ((2 * Real.pi * -(-2 * (Matrix.of y * Matrix.of x).trace.re) : ℝ) *
      Complex.I) = _
    congr 1
    push_cast
    ring
  have h := fourierIntegral_mem (μ := volume) (c := 2 * Real.pi) (c' := 2 * Real.pi)
    (z := entry (m := m) (n := n)) (z' := entry (m := n) (n := m)) (a := ∏ _i : m, ∏ _j : n, 2⁻¹)
    (pairing m n) (integrable_moment Real.two_pi_pos) (fun x => ?_) (fun ij => ?_) hf
  · have he : (fun x : Matrix n m ℂ => ∫ y : m → n → ℂ, Complex.exp (2 * Real.pi * Complex.I *
        ((Matrix.of y * x).trace + conj (Matrix.of y * x).trace)) * f (Matrix.of y)) =
          fourierIntegral 𝐞 volume (pairing m n).toLinearMap₁₂ f :=
      funext fun x => integral_congr_ae (.of_forall fun y =>
        (congrArg (· * f (Matrix.of y)) (hint x y)).symm)
    rw [he]
    exact h
  · have hx : ∀ y : m → n → ℂ, 𝐞 (-(pairing m n).toLinearMap₁₂ y x) •
        multiple (2 * Real.pi) (entry (m := m) (n := n)) 1 y =
          ∏ i, ∏ j, (Complex.exp (2 * Real.pi * Complex.I *
            (y i j * x j i + conj (y i j * x j i))) *
              Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (y i j * conj (y i j)))) := fun y => by
      rw [Circle.smul_def, hint, multiple_entry, smul_eq_mul]
      simp only [Finset.prod_mul_distrib]
      congr 1
      simp only [← Complex.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
      simp [Matrix.trace, Matrix.mul_apply]
    calc fourierIntegral 𝐞 volume (pairing m n).toLinearMap₁₂
          (multiple (2 * Real.pi) (entry (m := m) (n := n)) 1) x = _ :=
          integral_congr_ae (.of_forall hx)
      _ = ∏ i, ∏ j, ((Real.pi / (2 * Real.pi : ℝ) : ℂ) * Complex.exp
          (-(4 * Real.pi ^ 2 / (2 * Real.pi : ℝ) : ℂ) * (x j i * conj (x j i)))) := by
          rw [integral_fintype_prod_volume_eq_prod (fun i (v : n → ℂ) => ∏ j,
            (Complex.exp (2 * Real.pi * Complex.I * (v j * x j i + conj (v j * x j i))) *
              Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (v j * conj (v j)))))]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [integral_fintype_prod_volume_eq_prod (fun j (v : ℂ) =>
            (Complex.exp (2 * Real.pi * Complex.I * (v * x j i + conj (v * x j i))) *
              Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (v * conj v))))]
          exact Finset.prod_congr rfl fun j _ => integral_gaussian Real.two_pi_pos (x j i)
      _ = _ := by
          have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
          rw [multiple_entry, Finset.prod_comm (s := (Finset.univ : Finset n)),
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          congr 1
          · push_cast
            field_simp
          · congr 2
            push_cast
            field_simp
            norm_num
  · have hs : ∀ (y : m → n → ℂ) (c : ℂ),
        pairing m n y (Matrix.single ij.2 ij.1 c) = -2 * (y ij.1 ij.2 * c).re := fun y c =>
      congrArg (fun z : ℂ => -2 * z.re) (Matrix.trace_mul_single ..)
    refine ⟨Matrix.single ij.2 ij.1 (-1 / 2), Matrix.single ij.2 ij.1 (Complex.I / 2), fun y => ?_⟩
    rw [hs, hs]
    apply Complex.ext <;> simp [entry] <;> ring

end Complex

end GaussianPolynomial
