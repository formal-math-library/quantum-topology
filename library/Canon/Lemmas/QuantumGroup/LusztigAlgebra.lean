/-
Basic lemmas on Lusztig's algebra `f`.
-/
import Canon.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigForm

/-!
# Lemmas on Lusztig's algebra `f`

The values of the form, of the skew derivations `_i r`, `r_i` and of the bar involution on classes
of elements of the free algebra; the defining rules of these maps on `f`; the nondegeneracy of
the form; the twist automorphisms `τ_i` of `f` and the Leibniz rules.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open FreeAlgebra

variable {I : Type*} (C : CartanDatum I)

/-- Every element of `f` is the class of an element of the free algebra. -/
theorem mk_surjective : Function.Surjective (mk C) :=
  Ideal.Quotient.mk_surjective

/-- Induction principle: a property of the classes of all elements of the free algebra holds on
all of `f`. -/
theorem induction_on {P : LusztigAlgebraB C → Prop} (x : LusztigAlgebraB C)
    (h : ∀ a : FreeAlgebra (RatFunc ℚ) I, P (mk C a)) : P x := by
  obtain ⟨a, rfl⟩ := mk_surjective C x
  exact h a

/-- The class of `x` in `f` is zero exactly when `x` lies in the radical of the form. -/
theorem mk_eq_zero_iff (x : FreeAlgebra (RatFunc ℚ) I) :
    mk C x = 0 ↔ ∀ y, LusztigFree.form C x y = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The class of the generator `θ_i` of the free algebra is the generator `θ_i` of `f`. -/
theorem mk_ι (i : I) : mk C (ι (RatFunc ℚ) i) = theta C i := rfl

/-- The value of an induced linear map on a class. -/
theorem liftLinear_mk {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    (g : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] M)
    (hg : ∀ x, (∀ y, LusztigFree.form C x y = 0) → g x = 0) (x : FreeAlgebra (RatFunc ℚ) I) :
    liftLinear C g hg (mk C x) = g x := rfl

/-- The form of `f` on classes is the form of the free algebra. -/
theorem form_mk (x y : FreeAlgebra (RatFunc ℚ) I) :
    form C (mk C x) (mk C y) = LusztigFree.form C x y := rfl

/-- `_i r` on a class is the class of `_i r`. -/
theorem der_mk (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    der C i (mk C x) = mk C (LusztigFree.der C i x) := rfl

/-- `r_i` on a class is the class of `r_i`. -/
theorem derRight_mk (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    derRight C i (mk C x) = mk C (LusztigFree.derRight C i x) := rfl

/-- The bar involution on a class is the class of the bar involution. -/
theorem bar_mk (x : FreeAlgebra (RatFunc ℚ) I) :
    bar C (mk C x) = mk C (LusztigFree.bar x) := rfl

/-- The form on `f` is symmetric. -/
theorem form_symm (x y : LusztigAlgebraB C) : form C x y = form C y x := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b => rw [form_mk, form_mk, LusztigFree.form_symm]

/-- The form on `f` is nondegenerate: an element orthogonal to everything is zero. -/
theorem eq_zero_of_form_eq_zero {x : LusztigAlgebraB C} (h : ∀ y, form C x y = 0) : x = 0 := by
  induction x using induction_on with
  | h a => exact (mk_eq_zero_iff C a).mpr fun y => by rw [← form_mk, h]

/-- `(1, 1) = 1`. -/
@[simp] theorem form_one_one : form C 1 1 = 1 := by
  rw [← map_one (mk C), form_mk, LusztigFree.form_one, map_one]

/-- The defining rule of the form: `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))`. -/
theorem form_theta_mul (i : I) (x y : LusztigAlgebraB C) :
    form C (theta C i * x) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * form C x (der C i y) := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b => rw [← mk_ι, ← map_mul, form_mk, der_mk, form_mk, LusztigFree.form_ι_mul]

/-- The form against right multiples: `(x θ_i, y) = (1 - q_i²)⁻¹ (x, r_i (y))`. -/
theorem form_mul_theta (i : I) (x y : LusztigAlgebraB C) :
    form C (x * theta C i) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ * form C x (derRight C i y) := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b => rw [← mk_ι, ← map_mul, form_mk, derRight_mk, form_mk, LusztigFree.form_mul_ι]

/-- `_i r (1) = 0`. -/
@[simp] theorem der_one (i : I) : der C i 1 = 0 := by
  rw [← map_one (mk C), der_mk, LusztigFree.der_one, map_zero]

/-- `r_i (1) = 0`. -/
@[simp] theorem derRight_one (i : I) : derRight C i 1 = 0 := by
  rw [← map_one (mk C), derRight_mk, LusztigFree.derRight_one, map_zero]

open Classical in
/-- The defining rule of `_i r` on `f`: `_i r (θ_j x) = δ_ij x + q^(-i·j) θ_j _i r (x)`. -/
theorem der_theta_mul (i j : I) (x : LusztigAlgebraB C) :
    der C i (theta C j * x) = (if j = i then x else 0) +
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (theta C j * der C i x) := by
  induction x using induction_on with
  | h a =>
    rw [← mk_ι, ← map_mul, der_mk, LusztigFree.der_ι_mul, map_add, map_smul, map_mul, der_mk]
    split_ifs <;> simp

open Classical in
/-- `_i r (θ_j) = δ_ij`. -/
theorem der_theta (i j : I) : der C i (theta C j) = if j = i then 1 else 0 := by
  have h := der_theta_mul C i j 1
  rw [mul_one, der_one, mul_zero, smul_zero, add_zero] at h
  exact h

/-- The twist automorphism `τ_i` of `f`, with `τ_i θ_j = q^(-i·j) θ_j`: it multiplies an element
of weight `ν` by `q^(-i·ν)`. -/
noncomputable def twist (i : I) : LusztigAlgebraB C →ₐ[RatFunc ℚ] LusztigAlgebraB C :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical C) ((mk C).comp (LusztigFree.twist C i))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (LusztigFree.form_twist_eq_zero C i hx))

/-- `τ_i` on a class is the class of `τ_i`. -/
theorem twist_mk (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    twist C i (mk C x) = mk C (LusztigFree.twist C i x) := rfl

/-- `τ_i θ_j = q^(-i·j) θ_j`. -/
@[simp] theorem twist_theta (i j : I) :
    twist C i (theta C j) = ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • theta C j := by
  rw [← mk_ι, twist_mk, LusztigFree.twist_ι, map_smul]

/-- The Leibniz rule of `_i r` on `f`: `_i r (x y) = _i r (x) y + τ_i (x) _i r (y)`. -/
theorem der_mul (i : I) (x y : LusztigAlgebraB C) :
    der C i (x * y) = der C i x * y + twist C i x * der C i y := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b =>
      rw [← map_mul, der_mk, LusztigFree.der_mul, map_add, map_mul, map_mul, der_mk, der_mk,
        twist_mk]

/-- The Leibniz rule of `r_i` on `f`: `r_i (x y) = r_i (x) τ_i (y) + x r_i (y)`. -/
theorem derRight_mul (i : I) (x y : LusztigAlgebraB C) :
    derRight C i (x * y) = derRight C i x * twist C i y + x * derRight C i y := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b =>
      rw [← map_mul, derRight_mk, LusztigFree.derRight_mul, map_add, map_mul, map_mul,
        derRight_mk, derRight_mk, twist_mk]

open Classical in
/-- `r_i (θ_j) = δ_ij`. -/
theorem derRight_theta (i j : I) : derRight C i (theta C j) = if j = i then 1 else 0 := by
  rw [← mk_ι, derRight_mk, ← mul_one (ι (RatFunc ℚ) j), LusztigFree.derRight_ι_mul,
    LusztigFree.derRight_one, mul_zero, add_zero]
  split_ifs <;> simp

/-- `_i r` and `r_j` commute on `f`. -/
theorem der_derRight_comm (i j : I) (x : LusztigAlgebraB C) :
    der C i (derRight C j x) = derRight C j (der C i x) := by
  induction x using induction_on with
  | h a => rw [derRight_mk, der_mk, der_mk, derRight_mk, LusztigFree.der_derRight_comm]

/-- The bar involution fixes the generators `θ_i`. -/
@[simp] theorem bar_theta (i : I) : bar C (theta C i) = theta C i := by
  rw [← mk_ι, bar_mk, LusztigFree.bar_ι]

/-- The bar involution of `f` is an involution. -/
@[simp] theorem bar_bar (x : LusztigAlgebraB C) : bar C (bar C x) = x := by
  induction x using induction_on with
  | h a => rw [bar_mk, bar_mk, LusztigFree.bar_bar]

/-- The bar involution of `f` is semilinear over the bar involution of `ℚ(q)`. -/
theorem bar_smul (a : RatFunc ℚ) (x : LusztigAlgebraB C) :
    bar C (a • x) = ratFuncBar a • bar C x := by
  induction x using induction_on with
  | h b => rw [← map_smul, bar_mk, LusztigFree.bar_smul, map_smul, bar_mk]

/-- The bar involution of `f` on scalars. -/
theorem bar_algebraMap (a : RatFunc ℚ) :
    bar C (algebraMap (RatFunc ℚ) (LusztigAlgebraB C) a) =
      algebraMap (RatFunc ℚ) (LusztigAlgebraB C) (ratFuncBar a) := by
  rw [Algebra.algebraMap_eq_smul_one, bar_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- The bar involution of `f` is bijective. -/
theorem bar_bijective : Function.Bijective (bar C) :=
  Function.Involutive.bijective (bar_bar C)

end LusztigAlgebraB

end QuantumGroup
