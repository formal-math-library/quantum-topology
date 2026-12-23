/-
Lemmas on the bar involution and the integral forms of the integrable highest weight modules.
-/
import Canon.Lemmas.QuantumGroup.IntegrableRootFormBar
import Canon.QuantumGroup.IntegralForm
import Canon.Lemmas.QuantumGroup.IntegrableModule
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra
import Canon.Lemmas.QuantumGroup.RatFuncInv
import Canon.Lemmas.QuantumGroup.VermaRelations

/-!
# Lemmas on the bar involution and the integral forms of `V(λ)`

The bar involution of `V(λ) = QuantumGroup.IntegrableModule.RootForm C n` sends `P • v_λ` to
`bar P • v_λ`.  It is an involution, semilinear over the bar involution of `ℚ(q)` and over the bar
involution of the negative part `f`; it fixes `v_λ` and the vectors `θ_i^(m) • v_λ`, and it is not
the identity.

The `S`-form of `V(λ)` is the set of the vectors `P • v_λ` with `P` in the `S`-form of `f`.  It is
stable under the `S`-form of `f`, it spans `V(λ)` over `ℚ(q)`, the coefficient of `v_λ` of each of
its vectors lies in `S`, and it is stable under the bar involution when `S` is.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The bar involution of `ℚ(q)` fixes the quantum factorials of `q_i = q ^ d`. -/
theorem ratFuncBar_qFactorial (d m : ℕ) :
    ratFuncBar (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) m) =
      qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) m := by
  rw [map_qFactorial]
  have h : Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) =
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d)⁻¹ := by
    ext
    simp
  rw [h, qFactorial_inv]

/-- The bar involution of `f` fixes the divided powers `θ_i^(m)`. -/
theorem bar_dividedPower_theta (i : I) (m : ℕ) :
    bar C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) m) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) m := by
  rw [dividedPowerB, bar_smul, map_pow, bar_theta, Ring.inverse_eq_inv', map_inv₀,
    ratFuncBar_qFactorial]

variable {R₀ : Type*} [CommRing R₀] {_ : Algebra R₀ (RatFunc ℚ)} (S : Subalgebra R₀ (RatFunc ℚ))

/-- The divided powers `θ_i^(m)` lie in every form of `f`. -/
theorem dividedPower_theta_mem_integralForm (i : I) (m : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) m ∈
      dividedPowerSubalgebra C S :=
  Algebra.subset_adjoin ⟨i, m, rfl⟩

/-- The generators `θ_i` lie in every form of `f`. -/
theorem theta_mem_integralForm (i : I) : theta C i ∈ dividedPowerSubalgebra C S := by
  have h := dividedPower_theta_mem_integralForm C S i 1
  rwa [dividedPower_one] at h

/-- The classes of the words in the generators lie in every form of `f`. -/
theorem mk_word_mem_integralForm (w : List I) :
    mk C (LusztigFree.word w) ∈ dividedPowerSubalgebra C S := by
  induction w with
  | nil =>
    rw [LusztigFree.word_nil, map_one]
    exact one_mem _
  | cons j w ih =>
    rw [LusztigFree.word_cons, map_mul, mk_ι]
    exact mul_mem (theta_mem_integralForm C S j) ih

/-- A form of `f` is stable under multiplication by the scalars of its ring. -/
theorem smul_mem_integralForm {a : RatFunc ℚ} (ha : a ∈ S) {P : LusztigAlgebraB C}
    (hP : P ∈ dividedPowerSubalgebra C S) : a • P ∈ dividedPowerSubalgebra C S :=
  (dividedPowerSubalgebra C S).smul_mem hP (⟨a, ha⟩ : S)

/-- The constant term of a divided power `θ_i^(m)` is `1` for `m = 0` and `0` otherwise. -/
theorem form_one_dividedPower_theta (i : I) (m : ℕ) :
    form C 1 (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) m) = if m = 0 then 1 else 0 := by
  rcases m with _ | m
  · rw [dividedPower_zero, form_one_one, if_pos rfl]
  · rw [dividedPowerB, map_smul, pow_succ, form_one_mul, form_one_theta, mul_zero, smul_zero,
      if_neg (Nat.succ_ne_zero m)]

/-- The constant term of an element of the `S`-form of `f` lies in `S`. -/
theorem form_one_mem_of_mem_integralForm {P : LusztigAlgebraB C}
    (hP : P ∈ dividedPowerSubalgebra C S) :
    form C 1 P ∈ S := by
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, m, rfl⟩ := hx
    rw [form_one_dividedPower_theta]
    split_ifs
    · exact one_mem S
    · exact zero_mem S
  | algebraMap r =>
    have h : algebraMap S (LusztigAlgebraB C) r = (r : RatFunc ℚ) • (1 : LusztigAlgebraB C) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h, map_smul, form_one_one, smul_eq_mul, mul_one]
    exact r.2
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [form_one_mul]
    exact mul_mem hx hy

/-- If the ring `S` is stable under the bar involution of `ℚ(q)`, the `S`-form of `f` is stable
under the bar involution of `f`. -/
theorem bar_mem_integralForm (hS : ∀ a ∈ S, ratFuncBar a ∈ S) {P : LusztigAlgebraB C}
    (hP : P ∈ dividedPowerSubalgebra C S) : bar C P ∈ dividedPowerSubalgebra C S := by
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, m, rfl⟩ := hx
    rw [bar_dividedPower_theta]
    exact dividedPower_theta_mem_integralForm C S i m
  | algebraMap r =>
    have h : algebraMap S (LusztigAlgebraB C) r = (r : RatFunc ℚ) • (1 : LusztigAlgebraB C) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h, bar_smul, map_one]
    exact smul_mem_integralForm C S (hS _ r.2) (one_mem _)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

end LusztigAlgebraB

/-! ### Laurent polynomials in `q` -/

/-- The inverse of `q` is a Laurent polynomial in `q`. -/
theorem inv_X_mem_laurentSubalgebra (R₀ : Type*) [CommRing R₀] [Algebra R₀ ℚ]
    [FaithfulSMul R₀ ℚ] :
    (RatFunc.X : RatFunc ℚ)⁻¹ ∈
      laurentSubalgebra R₀ ℚ :=
  Algebra.subset_adjoin (Or.inr (by simp))

/-- `1/2` is a Laurent polynomial in `q` with rational coefficients. -/
theorem inv_two_mem_laurentSubalgebra_rat :
    (2 : RatFunc ℚ)⁻¹ ∈
      laurentSubalgebra ℚ ℚ := by
  have h := @Subalgebra.algebraMap_mem ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
      (laurentSubalgebra ℚ ℚ) (2⁻¹ : ℚ)
  rwa [map_inv₀, map_ofNat] at h

/-- `1/2` is not a Laurent polynomial in `q` with integer coefficients: it does not survive
reduction modulo `2`. -/
theorem inv_two_notMem_laurentSubalgebra_int :
    (2 : RatFunc ℚ)⁻¹ ∉
      laurentSubalgebra ℤ ℚ := by
  refine not_mem_adjoin_unit (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
    transcendental_int_ratFunc_X (1 : (ZMod 2)ˣ) (LaurentPolynomial.C 2) 1 ?_ ?_ ?_
  · rw [laurentAEval_C]
    exact (by decide : ((2 : ℤ) : ZMod 2) = 0)
  · rw [map_one]
    exact one_ne_zero
  · rw [laurentAEval_C, map_one]
    simp

/-- `1/(q + 1)` is not a Laurent polynomial in `q`, over any commutative ring of coefficients
that is not the zero ring and over which `q` is transcendental: it has a pole at `q = -1`. -/
theorem inv_X_add_one_notMem_laurentSubalgebra (R₀ : Type*) [CommRing R₀] [Nontrivial R₀]
    [Algebra R₀ ℚ] [FaithfulSMul R₀ ℚ] (hX : Transcendental R₀ (RatFunc.X : RatFunc ℚ)) :
    ((RatFunc.X : RatFunc ℚ) + 1)⁻¹ ∉
      laurentSubalgebra R₀ ℚ := by
  have hne : (RatFunc.X : RatFunc ℚ) + 1 ≠ 0 := by
    intro h
    have h1 : (RatFunc.X : RatFunc ℚ) ^ 2 = 1 := by
      rw [eq_neg_of_add_eq_zero_left h]
      ring
    exact ratFunc_X_pow_ne_one (by norm_num) h1
  refine not_mem_adjoin_unit (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) hX
    (-1 : R₀ˣ) (LaurentPolynomial.T 1 + 1) 1 ?_ ?_ ?_
  · rw [map_add, laurentAEval_T, map_one]
    simp
  · rw [map_one]
    exact one_ne_zero
  · rw [map_add, laurentAEval_T, map_one, zpow_one, Units.val_mk0]
    exact mul_inv_cancel₀ hne

/-- The ring of Laurent polynomials in `q` over the integers is stable under the bar involution
of `ℚ(q)`. -/
theorem ratFuncBar_mem_laurentSubalgebra_int {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℤ ℚ) :
    ratFuncBar a ∈ laurentSubalgebra ℤ ℚ := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [Units.val_mk0, ratFuncBar_X]
      exact Algebra.subset_adjoin (Or.inr (by simp))
    · have h : ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ : (RatFunc ℚ)ˣ) =
          ((RatFunc.X : RatFunc ℚ)⁻¹ : RatFunc ℚ) := by simp
      rw [h, map_inv₀, ratFuncBar_X, inv_inv]
      exact Algebra.subset_adjoin (Or.inl (by simp))
  | algebraMap r =>
    rw [eq_intCast, map_intCast]
    exact intCast_mem _ r
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- The ring of Laurent polynomials in `q` over the rationals is stable under the bar involution
of `ℚ(q)`. -/
theorem ratFuncBar_mem_laurentSubalgebra_rat {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℚ ℚ) :
    ratFuncBar a ∈ laurentSubalgebra ℚ ℚ := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [Units.val_mk0, ratFuncBar_X]
      exact @Algebra.subset_adjoin ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _ _
        (Or.inr (by simp))
    · have h : ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ : (RatFunc ℚ)ˣ) =
          ((RatFunc.X : RatFunc ℚ)⁻¹ : RatFunc ℚ) := by simp
      rw [h, map_inv₀, ratFuncBar_X, inv_inv]
      exact @Algebra.subset_adjoin ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _ _
        (Or.inl (by simp))
  | algebraMap r =>
    have h := @Subalgebra.algebraMap_mem ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
      (laurentSubalgebra ℚ ℚ) r
    rw [eq_ratCast] at h ⊢
    rwa [map_ratCast]
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- A Laurent polynomial in `q` with integer coefficients is a Laurent polynomial in `q` with
rational coefficients. -/
theorem mem_laurentSubalgebra_rat_of_mem_int {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ) :
    a ∈ laurentSubalgebra ℚ ℚ := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    exact @Algebra.subset_adjoin ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _ _ hx
  | algebraMap r =>
    rw [eq_intCast]
    exact intCast_mem _ r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- Lusztig's integral form of `f`, over the Laurent polynomials with integer coefficients, lies
in the rational form of `f`, over the Laurent polynomials with rational coefficients. -/
theorem LusztigAlgebraB.mem_rationalForm_of_mem_integralForm {I : Type*} (C : CartanDatum I)
    {P : LusztigAlgebraB C} (hP : P ∈ LusztigAlgebraB.integralForm C) :
    P ∈ LusztigAlgebraB.rationalForm C := by
  induction hP using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    have h := LusztigAlgebraB.smul_mem_integralForm C (laurentSubalgebra ℚ ℚ)
      (mem_laurentSubalgebra_rat_of_mem_int r.2)
      (one_mem (LusztigAlgebraB.dividedPowerSubalgebra C (laurentSubalgebra ℚ ℚ)))
    rwa [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### The bar involution -/

/-- The bar involution of `V(λ)` sends `P • v_λ` to `bar P • v_λ`. -/
theorem bar_smul_vector (P : LusztigAlgebraB C) :
    bar C n (P • vector C n) = LusztigAlgebraB.bar C P • vector C n := by
  rw [← mk_eq_smul_vector, ← mk_eq_smul_vector]
  rfl

/-- The bar involution fixes the highest weight vector. -/
theorem bar_vector : bar C n (vector C n) = vector C n := by
  have h := bar_smul_vector C n 1
  rwa [map_one, one_smul] at h

/-- The bar involution of `V(λ)` is an involution. -/
theorem bar_bar (x : IntegrableModule.RootForm C n) : bar C n (bar C n x) = x := by
  obtain ⟨P, rfl⟩ := exists_smul_vector C n x
  rw [bar_smul_vector, bar_smul_vector, LusztigAlgebraB.bar_bar]

/-- The bar involution of `V(λ)` is semilinear over the bar involution of `ℚ(q)`. -/
theorem bar_smul (a : RatFunc ℚ) (x : IntegrableModule.RootForm C n) :
    bar C n (a • x) = ratFuncBar a • bar C n x := by
  obtain ⟨P, rfl⟩ := exists_smul_vector C n x
  rw [← smul_assoc, bar_smul_vector, bar_smul_vector, LusztigAlgebraB.bar_smul, smul_assoc]

/-- The bar involution of `V(λ)` is semilinear over the bar involution of `f`. -/
theorem bar_smul_of_algebra (P : LusztigAlgebraB C) (x : IntegrableModule.RootForm C n) :
    bar C n (P • x) = LusztigAlgebraB.bar C P • bar C n x := by
  obtain ⟨Q, rfl⟩ := exists_smul_vector C n x
  rw [← mul_smul, bar_smul_vector, bar_smul_vector, map_mul, mul_smul]

/-- The bar involution of `V(λ)` commutes with the action of the generators `θ_i`. -/
theorem bar_theta_smul (i : I) (x : IntegrableModule.RootForm C n) :
    bar C n (LusztigAlgebraB.theta C i • x) = LusztigAlgebraB.theta C i • bar C n x := by
  rw [bar_smul_of_algebra, LusztigAlgebraB.bar_theta]

/-- The bar involution fixes the vectors `θ_i^(m) • v_λ`. -/
theorem bar_dividedPower_smul_vector (i : I) (m : ℕ) :
    bar C n (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) m • vector C n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • vector C n := by
  rw [bar_smul_vector, LusztigAlgebraB.bar_dividedPower_theta]

/-- The bar involution sends `q • v_λ` to `q⁻¹ • v_λ`. -/
theorem bar_X_smul_vector :
    bar C n ((RatFunc.X : RatFunc ℚ) • vector C n) = (RatFunc.X : RatFunc ℚ)⁻¹ • vector C n := by
  rw [bar_smul, bar_vector, ratFuncBar_X]

/-- The vectors `q • v_λ` and `q⁻¹ • v_λ` are different. -/
theorem X_smul_vector_ne :
    (RatFunc.X : RatFunc ℚ) • vector C n ≠ (RatFunc.X : RatFunc ℚ)⁻¹ • vector C n := by
  intro h
  have h1 : ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹) • vector C n = 0 := by
    rw [sub_smul, h, sub_self]
  rw [smul_vector_eq_zero_iff_of_field, sub_eq_zero] at h1
  have h2 := ratFunc_X_zpow_injective (a₁ := 1) (a₂ := -1) (by simpa using h1)
  exact absurd h2 (by decide)

/-- The bar involution of `V(λ)` is not the identity. -/
theorem bar_ne_id : bar C n ≠ AddMonoidHom.id (IntegrableModule.RootForm C n) := by
  intro h
  have h1 := bar_X_smul_vector C n
  rw [h, AddMonoidHom.id_apply] at h1
  exact X_smul_vector_ne C n h1

/-! ### The integral forms -/

variable {R₀ : Type*} [CommRing R₀] {_ : Algebra R₀ (RatFunc ℚ)} (S : Subalgebra R₀ (RatFunc ℚ))

/-- The `S`-submodule `U_S⁻ • v_λ` of `V(λ)`, for a subring `S` of `ℚ(q)`: the span over `S` of
the vectors `P • v_λ` with `P` in the `S`-subalgebra of `f` generated by the divided powers.
Lusztig's form `integralForm C n` and Kashiwara's form `rationalForm C n` are the cases
`S = ℤ[q, q⁻¹]` and `S = ℚ[q, q⁻¹]`. -/
noncomputable def dividedPowerSpan : Submodule S (IntegrableModule.RootForm C n) :=
  Submodule.span S {x | ∃ P ∈ LusztigAlgebraB.dividedPowerSubalgebra C S, x = P • vector C n}

/-- Lusztig's form of `V(λ)` is the span `U_S⁻ • v_λ` for `S = ℤ[q, q⁻¹]`. -/
theorem integralForm_eq_dividedPowerSpan :
    integralForm C n = dividedPowerSpan C n (laurentSubalgebra ℤ ℚ) :=
  rfl

/-- The vector `P • v_λ` lies in the `S`-form of `V(λ)` when `P` lies in the `S`-form of `f`. -/
theorem smul_vector_mem_dividedPowerSpan {P : LusztigAlgebraB C}
    (hP : P ∈ LusztigAlgebraB.dividedPowerSubalgebra C S) : P • vector C n ∈ dividedPowerSpan C n S :=
  Submodule.subset_span ⟨P, hP, rfl⟩

/-- The highest weight vector lies in every form of `V(λ)`. -/
theorem vector_mem_dividedPowerSpan : vector C n ∈ dividedPowerSpan C n S := by
  have h := smul_vector_mem_dividedPowerSpan C n S (one_mem (LusztigAlgebraB.dividedPowerSubalgebra C S))
  rwa [one_smul] at h

/-- The vectors `θ_i^(m) • v_λ` lie in every form of `V(λ)`. -/
theorem dividedPower_smul_vector_mem_dividedPowerSpan (i : I) (m : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) m • vector C n ∈ dividedPowerSpan C n S :=
  smul_vector_mem_dividedPowerSpan C n S (LusztigAlgebraB.dividedPower_theta_mem_integralForm C S i m)

/-- Every vector of the `S`-form of `V(λ)` is `P • v_λ` with `P` in the `S`-form of `f`. -/
theorem exists_smul_vector_of_mem_dividedPowerSpan {x : IntegrableModule.RootForm C n}
    (hx : x ∈ dividedPowerSpan C n S) :
    ∃ P ∈ LusztigAlgebraB.dividedPowerSubalgebra C S, P • vector C n = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨P, hP, rfl⟩
  | zero => exact ⟨0, zero_mem _, zero_smul _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, add_mem hP hQ, add_smul _ _ _⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨(a : RatFunc ℚ) • P, LusztigAlgebraB.smul_mem_integralForm C S a.2 hP,
      smul_assoc _ _ _⟩

/-- The `S`-form of `V(λ)` is stable under the `S`-form of `f`. -/
theorem smul_mem_dividedPowerSpan {P : LusztigAlgebraB C}
    (hP : P ∈ LusztigAlgebraB.dividedPowerSubalgebra C S)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ dividedPowerSpan C n S) : P • x ∈ dividedPowerSpan C n S := by
  obtain ⟨Q, hQ, rfl⟩ := exists_smul_vector_of_mem_dividedPowerSpan C n S hx
  rw [← mul_smul]
  exact smul_vector_mem_dividedPowerSpan C n S (mul_mem hP hQ)

/-- The coefficient of `v_λ` of a vector of the `S`-form of `V(λ)` lies in `S`. -/
theorem counit_mem_of_mem_dividedPowerSpan {x : IntegrableModule.RootForm C n} (hx : x ∈ dividedPowerSpan C n S) :
    counit C n x ∈ S := by
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_dividedPowerSpan C n S hx
  rw [counit_smul_vector]
  exact LusztigAlgebraB.form_one_mem_of_mem_integralForm C S hP

/-- A scalar multiple `a • v_λ` of the highest weight vector lies in the `S`-form exactly when
`a` lies in `S`. -/
theorem smul_vector_mem_dividedPowerSpan_iff (a : RatFunc ℚ) :
    a • vector C n ∈ dividedPowerSpan C n S ↔ a ∈ S := by
  constructor
  · intro h
    have h1 := counit_mem_of_mem_dividedPowerSpan C n S h
    rwa [map_smul, counit_vector, smul_eq_mul, mul_one] at h1
  · intro ha
    exact (dividedPowerSpan C n S).smul_mem (⟨a, ha⟩ : S) (vector_mem_dividedPowerSpan C n S)

/-- For `λ = 0` the `S`-form of `V(λ)` is the set of the multiples `a • v_λ` with `a` in `S`. -/
theorem mem_dividedPowerSpan_iff_of_eq_zero (hn : ∀ i, n i = 0) (x : IntegrableModule.RootForm C n) :
    x ∈ dividedPowerSpan C n S ↔ ∃ a ∈ S, x = a • vector C n := by
  constructor
  · intro hx
    exact ⟨counit C n x, counit_mem_of_mem_dividedPowerSpan C n S hx,
      eq_counit_smul_vector_of_eq_zero C n hn x⟩
  · rintro ⟨a, ha, rfl⟩
    exact (smul_vector_mem_dividedPowerSpan_iff C n S a).2 ha

/-- Every form of `V(λ)` spans `V(λ)` over `ℚ(q)`. -/
theorem span_dividedPowerSpan :
    Submodule.span (RatFunc ℚ) (dividedPowerSpan C n S : Set (IntegrableModule.RootForm C n)) = ⊤ := by
  have key : ∀ a : FreeAlgebra (RatFunc ℚ) I, LusztigAlgebraB.mk C a • vector C n ∈
      Submodule.span (RatFunc ℚ) (dividedPowerSpan C n S : Set (IntegrableModule.RootForm C n)) := by
    intro a
    induction a using LusztigFree.induction_word with
    | hw w =>
      exact Submodule.subset_span
        (smul_vector_mem_dividedPowerSpan C n S (LusztigAlgebraB.mk_word_mem_integralForm C S w))
    | hadd a b ha hb =>
      rw [map_add, add_smul]
      exact add_mem ha hb
    | hsmul c a ha =>
      rw [map_smul, smul_assoc]
      exact Submodule.smul_mem _ c ha
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨P, rfl⟩ := exists_smul_vector C n x
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective C P
  exact key a

/-- If the ring `S` is stable under the bar involution of `ℚ(q)`, the `S`-form of `V(λ)` is
stable under the bar involution of `V(λ)`. -/
theorem bar_mem_dividedPowerSpan (hS : ∀ a ∈ S, ratFuncBar a ∈ S) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ dividedPowerSpan C n S) : bar C n x ∈ dividedPowerSpan C n S := by
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_dividedPowerSpan C n S hx
  rw [bar_smul_vector]
  exact smul_vector_mem_dividedPowerSpan C n S (LusztigAlgebraB.bar_mem_integralForm C S hS hP)

/-- Lusztig's form of `V(λ)`, over the Laurent polynomials with integer coefficients, is stable
under the bar involution. -/
theorem bar_mem_integralForm {x : IntegrableModule.RootForm C n} (hx : x ∈ integralForm C n) :
    bar C n x ∈ integralForm C n :=
  bar_mem_dividedPowerSpan C n _ (fun _ ha => ratFuncBar_mem_laurentSubalgebra_int ha) hx

/-- Kashiwara's form of `V(λ)`, over the Laurent polynomials with rational coefficients, is
stable under the bar involution. -/
theorem bar_mem_rationalForm {x : IntegrableModule.RootForm C n} (hx : x ∈ rationalForm C n) :
    bar C n x ∈ rationalForm C n :=
  bar_mem_dividedPowerSpan C n _ (fun _ ha => ratFuncBar_mem_laurentSubalgebra_rat ha) hx

/-- Lusztig's form of `V(λ)`, over `ℤ[q, q⁻¹]`, lies in Kashiwara's form, over `ℚ[q, q⁻¹]`. -/
theorem mem_rationalForm_of_mem_integralForm {x : IntegrableModule.RootForm C n}
    (hx : x ∈ integralForm C n) : x ∈ rationalForm C n := by
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_dividedPowerSpan C n _ hx
  exact smul_vector_mem_dividedPowerSpan C n _ (LusztigAlgebraB.mem_rationalForm_of_mem_integralForm C hP)

end IntegrableModule.RootForm

end QuantumGroup
