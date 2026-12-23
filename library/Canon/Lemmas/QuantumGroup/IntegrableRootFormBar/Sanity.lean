/-
Tests for the bar involution and the integral forms of the root lattice form of `V(λ)`.
-/
import Canon.Lemmas.Crystal.Global.IntegrableStable
import Canon.Lemmas.QuantumGroup.BarOperator
import Canon.Lemmas.QuantumGroup.IntegrableRootFormBar
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.IntegrableFormLusztig
import Canon.Lemmas.QuantumGroup.IntegrableFormStable
import Canon.Lemmas.QuantumGroup.IntegrableFormString
import Canon.Lemmas.QuantumGroup.ThetaSpan
import Canon.QuantumGroup.IntegrableForm
import Canon.QuantumGroup.UqBar

/-!
# Tests for the bar involution and the integral forms of the root lattice form of `V(λ)`

The bar involution is the only additive map that is semilinear over `q ↦ q⁻¹`, commutes with the
`θ_i` and fixes the highest weight vector `v_λ`.

* It is an involution and sends `P • v_λ` to `bar P • v_λ`.  It commutes with the generators `E_i`
  and `F_i` of the quantum group and exchanges `K_i` with its inverse.
* It sends `q • v_λ` to `q⁻¹ • v_λ`, so it is not the identity.  On the span of `v_λ` and
  `θ_i • v_λ` it acts on the coefficients.

The vectors of the two integral forms are the `P • v_λ` with `P` in the form of `f`.

* A multiple `a • v_λ` lies in Lusztig's form exactly when `a` is a Laurent polynomial with integer
  coefficients, and in Kashiwara's form exactly when its coefficients are rational.
* Both forms contain `v_λ`, span the module and are stable under the bar involution and under the
  divided powers of the generators `E_i` and `F_i`.
-/

namespace QuantumGroup.IntegrableRootFormBarSanity

open IntegrableModule IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### The bar involution -/

/-- **The bar involution sends `P • v_λ` to `bar P • v_λ`.** -/
theorem bar_smul_vector (P : LusztigAlgebraB C) :
    bar C n (P • vector C n) = LusztigAlgebraB.bar C P • vector C n :=
  RootForm.bar_smul_vector C n P

/-- **It fixes the highest weight vector.** -/
theorem bar_vector : bar C n (vector C n) = vector C n :=
  RootForm.bar_vector C n

/-- **It is an involution.** -/
theorem bar_bar (x : IntegrableModule.RootForm C n) : bar C n (bar C n x) = x :=
  RootForm.bar_bar C n x

/-- **It is semilinear over `q ↦ q⁻¹`.** -/
theorem bar_smul (a : RatFunc ℚ) (x : IntegrableModule.RootForm C n) :
    bar C n (a • x) = ratFuncBar a • bar C n x :=
  RootForm.bar_smul C n a x

/-- **It commutes with the generators `θ_i`.** -/
theorem bar_theta_smul (i : I) (x : IntegrableModule.RootForm C n) :
    bar C n (LusztigAlgebraB.theta C i • x) = LusztigAlgebraB.theta C i • bar C n x :=
  RootForm.bar_theta_smul C n i x

/-- **It commutes with the generators `E_i` and `F_i` and exchanges `K_i` with its inverse.** -/
theorem bar_generators (i : I) (x : IntegrableModule.RootForm C n) :
    bar C n (opE C n i x) = opE C n i (bar C n x) ∧ bar C n (opF C n i x) = opF C n i (bar C n x) ∧
      bar C n (opK C n i x) = opKInv C n i (bar C n x) :=
  ⟨bar_opE C n i x, bar_opF C n i x, bar_opK C n i x⟩

/-- **It is the only additive map that is semilinear, commutes with the `θ_i` and fixes the highest
weight vector.** -/
theorem eq_bar {T : IntegrableModule.RootForm C n →+ IntegrableModule.RootForm C n}
    (h1 : T (vector C n) = vector C n) (h2 : ∀ (a : RatFunc ℚ) x, T (a • x) = ratFuncBar a • T x)
    (h3 : ∀ i x, T (LusztigAlgebraB.theta C i • x) = LusztigAlgebraB.theta C i • T x) :
    T = bar C n := by
  ext x
  induction x using induction_word_smul_vector C n with
  | hw w =>
    change T (wordVector C n w) = bar C n (wordVector C n w)
    induction w with
    | nil => rw [wordVector_nil, h1, RootForm.bar_vector]
    | cons i w ih => rw [wordVector_cons, opF_apply, h3, ih, RootForm.bar_theta_smul]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul a x hx => rw [h2, hx, RootForm.bar_smul]

/-- **It sends `q • v_λ` to `q⁻¹ • v_λ`.** -/
theorem bar_X_smul_vector :
    bar C n ((RatFunc.X : RatFunc ℚ) • vector C n) = (RatFunc.X : RatFunc ℚ)⁻¹ • vector C n :=
  RootForm.bar_X_smul_vector C n

/-- **It is not the identity.** -/
theorem bar_ne_id : bar C n ≠ AddMonoidHom.id (IntegrableModule.RootForm C n) :=
  RootForm.bar_ne_id C n

/-- **On the span of `v_λ` and `θ_i • v_λ` it acts on the coefficients.** -/
theorem bar_smul_add_smul (i : I) (a b : RatFunc ℚ) :
    bar C n (a • vector C n + b • LusztigAlgebraB.theta C i • vector C n) =
      ratFuncBar a • vector C n + ratFuncBar b • LusztigAlgebraB.theta C i • vector C n := by
  rw [map_add, bar_smul, bar_smul, bar_theta_smul, bar_vector]

/-! ### The integral forms -/

variable {C n}

/-- **The vectors of Lusztig's form are the `P • v_λ` with `P` in the integral form of `f`.** -/
theorem mem_integralForm_iff {x : IntegrableModule.RootForm C n} :
    x ∈ integralForm C n ↔ ∃ P ∈ LusztigAlgebraB.integralForm C, P • vector C n = x :=
  ⟨exists_smul_vector_of_mem_dividedPowerSpan C n _, fun ⟨_, hP, h⟩ =>
    h ▸ smul_vector_mem_dividedPowerSpan C n _ hP⟩

/-- **The vectors of Kashiwara's form are the `P • v_λ` with `P` in the rational form of `f`.** -/
theorem mem_rationalForm_iff {x : IntegrableModule.RootForm C n} :
    x ∈ rationalForm C n ↔ ∃ P ∈ LusztigAlgebraB.rationalForm C, P • vector C n = x :=
  ⟨exists_smul_vector_of_mem_dividedPowerSpan C n _, fun ⟨_, hP, h⟩ =>
    h ▸ smul_vector_mem_dividedPowerSpan C n _ hP⟩

/-- **A multiple of the highest weight vector lies in Lusztig's form exactly when it is one by a
Laurent polynomial with integer coefficients.** -/
theorem smul_vector_mem_integralForm_iff {a : RatFunc ℚ} :
    a • vector C n ∈ integralForm C n ↔ a ∈ laurentSubalgebra ℤ ℚ :=
  smul_vector_mem_dividedPowerSpan_iff C n _ a

/-- **In Kashiwara's form the coefficients are rational.** -/
theorem smul_vector_mem_rationalForm_iff {a : RatFunc ℚ} :
    a • vector C n ∈ rationalForm C n ↔ a ∈ laurentSubalgebra ℚ ℚ :=
  smul_vector_mem_dividedPowerSpan_iff C n _ a

variable (C n)

/-- **Half of the highest weight vector lies in Kashiwara's form and not in Lusztig's.** -/
theorem inv_two_smul_vector : (2 : RatFunc ℚ)⁻¹ • vector C n ∈ rationalForm C n ∧
    (2 : RatFunc ℚ)⁻¹ • vector C n ∉ integralForm C n :=
  ⟨smul_vector_mem_rationalForm_iff.2 inv_two_mem_laurentSubalgebra_rat, fun h =>
    inv_two_notMem_laurentSubalgebra_int (smul_vector_mem_integralForm_iff.1 h)⟩

/-- **The highest weight vector lies in both forms.** -/
theorem vector_mem : vector C n ∈ integralForm C n ∧ vector C n ∈ rationalForm C n :=
  ⟨vector_mem_dividedPowerSpan C n _, vector_mem_dividedPowerSpan C n _⟩

/-- **Lusztig's form is stable under the divided powers of the generators `E_i` and `F_i`.** -/
theorem dividedPower_mem_integralForm (i : I) (m : ℕ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ integralForm C n) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) m x ∈
        integralForm C n ∧
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) m x ∈
        integralForm C n :=
  ⟨dividedPower_opE_mem_dividedPowerSpan C n _ (X_mem_laurentSubalgebra ℤ)
    (inv_X_mem_laurentSubalgebra ℤ) i m hx, by
      rw [dividedPower_opF_apply]
      exact smul_mem_dividedPowerSpan C n _
        (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i m) hx⟩

/-- **So is Kashiwara's form.** -/
theorem dividedPower_mem_rationalForm (i : I) (m : ℕ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ rationalForm C n) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) m x ∈
        rationalForm C n ∧
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) m x ∈
        rationalForm C n :=
  ⟨dividedPower_opE_mem_rationalForm C n i m hx, by
      rw [dividedPower_opF_apply]
      exact smul_mem_dividedPowerSpan C n _
        (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i m) hx⟩

/-- **Both forms span the module.** -/
theorem span_eq_top :
    Submodule.span (RatFunc ℚ) (integralForm C n : Set (IntegrableModule.RootForm C n)) = ⊤ ∧
      Submodule.span (RatFunc ℚ) (rationalForm C n : Set (IntegrableModule.RootForm C n)) = ⊤ :=
  ⟨span_dividedPowerSpan C n _, span_dividedPowerSpan C n _⟩

/-- **Both forms are stable under the bar involution.** -/
theorem bar_mem {x : IntegrableModule.RootForm C n} :
    (x ∈ integralForm C n → bar C n x ∈ integralForm C n) ∧
      (x ∈ rationalForm C n → bar C n x ∈ rationalForm C n) :=
  ⟨bar_mem_integralForm C n, bar_mem_rationalForm C n⟩

end QuantumGroup.IntegrableRootFormBarSanity
