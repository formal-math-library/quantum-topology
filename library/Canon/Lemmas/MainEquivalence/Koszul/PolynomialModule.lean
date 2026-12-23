import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Tactic.Abel

/-!
# Polynomials with coefficients in a module

For a module `M` the polynomials `M[t_i]` are the finitely supported families of elements of `M`
indexed by exponents. On them act the endomorphisms of `M`, the variables and the partial
derivatives. If endomorphisms `σ_i` and `s_i` of `M` satisfy `[σ_i, s_j] = δ_{ij}`, then
`t_i + σ_i` and `s_i + ∂/∂t_i` commute.

## Main results

* `MvPolynomialModule.coeffs`, `MvPolynomialModule.var`, `MvPolynomialModule.der`: the operators.
* `MvPolynomialModule.commute_var_add_der_add`: the shifted variables and derivatives commute.
-/

noncomputable section

/-- The polynomials in the variables `t_i` with coefficients in `M`. -/
abbrev MvPolynomialModule (ι M : Type*) [Zero M] : Type _ := (ι →₀ ℕ) →₀ M

namespace MvPolynomialModule

variable {A ι M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Endomorphisms of `M` act on the coefficients. -/
def coeffs : Module.End A M →+* Module.End A (MvPolynomialModule ι M) where
  toFun f := Finsupp.mapRange.linearMap f
  map_one' := Finsupp.mapRange.linearMap_id
  map_mul' f g := Finsupp.mapRange.linearMap_comp f g
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

variable (A M) in
/-- Multiplication by the variable `t_i`. -/
def var (i : ι) : Module.End A (MvPolynomialModule ι M) :=
  Finsupp.lmapDomain M A (· + Finsupp.single i 1)

variable (A M) in
/-- The derivative with respect to the variable `t_i`. -/
def der (i : ι) : Module.End A (MvPolynomialModule ι M) :=
  Finsupp.lsum A fun a => a i • Finsupp.lsingle (a - Finsupp.single i 1)

@[simp]
theorem coeffs_single (f : Module.End A M) (a : ι →₀ ℕ) (m : M) :
    coeffs f (Finsupp.single a m) = Finsupp.single a (f m) :=
  Finsupp.mapRange_single (hf := f.map_zero)

@[simp]
theorem coeffs_apply (f : Module.End A M) (x : MvPolynomialModule ι M) (a : ι →₀ ℕ) :
    coeffs f x a = f (x a) :=
  Finsupp.mapRange_apply (hf := f.map_zero)

@[simp]
theorem var_single (i : ι) (a : ι →₀ ℕ) (m : M) :
    var A M i (Finsupp.single a m) = Finsupp.single (a + Finsupp.single i 1) m :=
  Finsupp.mapDomain_single

@[simp]
theorem der_single (i : ι) (a : ι →₀ ℕ) (m : M) :
    der A M i (Finsupp.single a m) = Finsupp.single (a - Finsupp.single i 1) (a i • m) := by
  simp [der]

/-- The coefficients of a product with a variable. -/
theorem var_apply_add_single (i : ι) (x : MvPolynomialModule ι M) (a : ι →₀ ℕ) :
    var A M i x (a + Finsupp.single i 1) = x a :=
  Finsupp.mapDomain_apply (add_left_injective _) _ _

/-- Endomorphisms of `M` commute with the variables. -/
theorem commute_coeffs_var (f : Module.End A M) (i : ι) : Commute (coeffs f) (var A M i) :=
  Finsupp.lhom_ext fun a m => by simp

/-- Endomorphisms of `M` commute with the derivatives. -/
theorem commute_coeffs_der (f : Module.End A M) (i : ι) : Commute (coeffs f) (der A M i) :=
  Finsupp.lhom_ext fun a m => by simp

/-- The variables commute. -/
theorem commute_var (i j : ι) : Commute (var A M i) (var A M j) :=
  Finsupp.lhom_ext fun a m => by simp [add_right_comm]

/-- The derivatives commute. -/
theorem commute_der (i j : ι) : Commute (der A M i) (der A M j) :=
  Finsupp.lhom_ext fun a m => by
    classical
    rcases eq_or_ne i j with rfl | h
    · rfl
    · simp [h, h.symm, smul_smul, mul_comm (a i), tsub_right_comm]

/-- The commutators of derivatives and variables. -/
theorem der_mul_var [DecidableEq ι] (i j : ι) :
    der A M i * var A M j = var A M j * der A M i + if i = j then 1 else 0 :=
  Finsupp.lhom_ext fun a m => by
    rcases eq_or_ne i j with rfl | h
    · rcases Nat.eq_zero_or_pos (a i) with h0 | h0
      · simp [h0]
      · have : a - Finsupp.single i 1 + Finsupp.single i 1 = a :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h0)
        simp [this, add_smul]
    · have : a + Finsupp.single j 1 - Finsupp.single i 1 =
          a - Finsupp.single i 1 + Finsupp.single j 1 := by
        ext k
        rcases eq_or_ne k i with rfl | hk
        · simp [h.symm]
        · simp [Finsupp.single_apply, hk.symm]
      simp [h, this]

/-- If `[σ_i, s_j] = δ_{ij}`, the operators `t_i + σ_i` and `∂/∂t_j + s_j` commute. -/
theorem commute_var_add_der_add [DecidableEq ι] {σ s : ι → Module.End A M} (i j : ι)
    (h : σ i * s j = s j * σ i + if i = j then 1 else 0) :
    Commute (var A M i + coeffs (σ i)) (der A M j + coeffs (s j)) := by
  have h' := congrArg (coeffs (ι := ι)) h
  have e : coeffs (ι := ι) (if i = j then 1 else 0 : Module.End A M) = if i = j then 1 else 0 := by
    split <;> simp
  simp only [map_add, map_mul, e] at h'
  have h₁ := der_mul_var (A := A) (M := M) j i
  rw [if_congr (eq_comm (a := j)) rfl rfl] at h₁
  simp only [Commute, SemiconjBy, mul_add, add_mul, h', h₁, (commute_coeffs_der (σ i) j).eq,
    (commute_coeffs_var (s j) i).eq]
  abel

end MvPolynomialModule

end
