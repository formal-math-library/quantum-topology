import Canon.Lemmas.Poisson.PlaneBracket
import Canon.Lemmas.Poisson.StarQuantization
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The Moyal–Weyl product

Two commuting derivations `D` and `E` of a commutative algebra over a field of characteristic zero
give the star product `m ∘ exp (ε / 2 (D ⊗ E - E ⊗ D))`.  For the partial derivatives of polynomials
in `x` and `y` this is the Moyal–Weyl product.  The power series with this product are a deformation
quantization of the plane with the bracket `{x, y} = 1`.

## Main definitions

* `StarProduct.ofExp`: star products `m ∘ exp (ε P)`.
* `StarProduct.moyal`: the Moyal–Weyl product of two commuting derivations.
* `StarProduct.moyalPlane`: the Moyal–Weyl product of polynomials in two variables.

## Main results

* `StarProduct.coeff_moyalPlane_apply`: the product of two polynomials.
* `StarProduct.inducesBracket_moyalPlane`: its commutators induce the bracket of the plane.
-/

noncomputable section

open TensorProduct Finset

namespace StarProduct

section Map

variable {k M N : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- Maps of tensor products commute if those of the factors do. -/
theorem commute_map {f f' : Module.End k M} {g g' : Module.End k N} (h : Commute f f')
    (h' : Commute g g') : Commute (TensorProduct.map f g) (TensorProduct.map f' g') := by
  rw [Commute, SemiconjBy, ← TensorProduct.map_mul, ← TensorProduct.map_mul, h.eq, h'.eq]

/-- The operator `½ (D ⊗ E' - E ⊗ D')`. -/
def half (D E : Module.End k M) (D' E' : Module.End k N) : Module.End k (M ⊗[k] N) :=
  (2⁻¹ : k) • (TensorProduct.map D E' - TensorProduct.map E D')

/-- An operator on both factors of a tensor product. -/
def both (D : Module.End k M) : Module.End k (M ⊗[k] M) :=
  TensorProduct.map D 1 + TensorProduct.map 1 D

theorem commute_both {D E F : Module.End k M} (h : Commute D E) (h' : Commute D F) :
    Commute (both D) (half E F E F) :=
  .smul_right (.add_left (.sub_right (commute_map h (.one_left _)) (commute_map h' (.one_left _)))
    (.sub_right (commute_map (.one_left _) h') (commute_map (.one_left _) h))) _

end Map

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- The powers of the sum of two commuting elements, divided by factorials. -/
theorem sum_smul_pow_mul_pow {B : Type*} [Ring B] [Algebra k B] {x y : B} (h : Commute x y)
    (n : ℕ) : ∑ p ∈ antidiagonal n, ((p.1.factorial : k)⁻¹ * (p.2.factorial : k)⁻¹) •
      (x ^ p.1 * y ^ p.2) = (n.factorial : k)⁻¹ • (x + y) ^ n := by
  rw [h.add_pow', smul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  obtain rfl : i + j = n := mem_antidiagonal.1 hp
  have h₁ : ((i + j).choose i * i.factorial * j.factorial : k) = (i + j).factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  have hj : (j.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  have hij : ((i + j).factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (i + j).factorial_ne_zero
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul]
  congr 1
  rw [← h₁] at hij ⊢
  have hc : ((i + j).choose i : k) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hij)
  field_simp

/-- **The star product `m ∘ exp (ε P)`** of an operator `P` on `A ⊗ A`.  The operators `R` and `R'`
on `A ⊗ A ⊗ A` are compatible with the products of the first two and of the last two factors. -/
def ofExp (P : Module.End k (A ⊗[k] A)) (R : Module.End k ((A ⊗[k] A) ⊗[k] A))
    (R' : Module.End k (A ⊗[k] (A ⊗[k] A)))
    (h : P ∘ₗ (LinearMap.mul' k A).rTensor A = (LinearMap.mul' k A).rTensor A ∘ₗ R)
    (h' : P ∘ₗ (LinearMap.mul' k A).lTensor A = (LinearMap.mul' k A).lTensor A ∘ₗ R')
    (hc : Commute R (P.rTensor A)) (hc' : Commute R' (P.lTensor A))
    (ha : (TensorProduct.assoc k A A A).toLinearMap ∘ₗ (R + P.rTensor A) =
      (R' + P.lTensor A) ∘ₗ (TensorProduct.assoc k A A A).toLinearMap) : StarProduct k A where
  coeff n := TensorProduct.curry ((n.factorial : k)⁻¹ • LinearMap.mul' k A ∘ₗ P ^ n)
  coeff_zero := by
    ext
    simp
  assoc n a b c := by
    let m := LinearMap.mul' k A
    let u := (a ⊗ₜ[k] b) ⊗ₜ[k] c
    let u' := a ⊗ₜ[k] (b ⊗ₜ[k] c)
    have h₁ (p : ℕ × ℕ) : (p.1.factorial : k)⁻¹ • m ((P ^ p.1)
        (((p.2.factorial : k)⁻¹ • m ((P ^ p.2) (a ⊗ₜ b))) ⊗ₜ c)) =
          (m ∘ₗ m.rTensor A) (((p.1.factorial : k)⁻¹ * (p.2.factorial : k)⁻¹) •
            (R ^ p.1 * P.rTensor A ^ p.2) u) := by
      rw [LinearMap.rTensor_pow, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul,
        smul_smul]
      exact congrArg (_ • m ·) (LinearMap.congr_fun
        (Module.End.commute_pow_left_of_commute h p.1) ((P ^ p.2) (a ⊗ₜ b) ⊗ₜ c))
    have h₂ (p : ℕ × ℕ) : (p.1.factorial : k)⁻¹ • m ((P ^ p.1)
        (a ⊗ₜ ((p.2.factorial : k)⁻¹ • m ((P ^ p.2) (b ⊗ₜ c))))) =
          (m ∘ₗ m.lTensor A) (((p.1.factorial : k)⁻¹ * (p.2.factorial : k)⁻¹) •
            (R' ^ p.1 * P.lTensor A ^ p.2) u') := by
      rw [LinearMap.lTensor_pow, TensorProduct.tmul_smul, map_smul, map_smul, map_smul, smul_smul]
      exact congrArg (_ • m ·) (LinearMap.congr_fun
        (Module.End.commute_pow_left_of_commute h' p.1) (a ⊗ₜ (P ^ p.2) (b ⊗ₜ c)))
    have h₃ := sum_smul_pow_mul_pow (k := k) (B := Module.End k ((A ⊗[k] A) ⊗[k] A)) hc n
    have h₄ := sum_smul_pow_mul_pow (k := k) (B := Module.End k (A ⊗[k] (A ⊗[k] A))) hc' n
    replace h₃ := LinearMap.congr_fun h₃ u
    replace h₄ := LinearMap.congr_fun h₄ u'
    rw [LinearMap.sum_apply] at h₃ h₄
    have h₅ := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute ha.symm n) u
    have h₆ : m ∘ₗ m.rTensor A =
        (m ∘ₗ m.lTensor A) ∘ₗ (TensorProduct.assoc k A A A).toLinearMap := by
      ext
      simp [m, mul_assoc]
    refine (sum_congr rfl fun p _ => h₁ p).trans
      (((map_sum _ _ _).symm.trans (congrArg _ h₃)).trans (Eq.trans ?_
        ((sum_congr rfl fun p _ => h₂ p).trans ((map_sum _ _ _).symm.trans (congrArg _ h₄))).symm))
    rw [h₆]
    exact congrArg (m ∘ₗ m.lTensor A) ((map_smul (TensorProduct.assoc k A A A) _ _).trans
      (congrArg ((n.factorial : k)⁻¹ • ·) h₅.symm))

variable (D E : Derivation k A A) (h : ∀ a, D (E a) = E (D a))

/-- **The Moyal–Weyl product** `m ∘ exp (ε / 2 (D ⊗ E - E ⊗ D))` of two commuting derivations. -/
def moyal : StarProduct k A :=
  have hDE : Commute D.toLinearMap E.toLinearMap := LinearMap.ext h
  have h₁ := commute_both (.refl D.toLinearMap) hDE
  have h₂ := commute_both hDE.symm (.refl E.toLinearMap)
  ofExp (half D.toLinearMap E.toLinearMap D.toLinearMap E.toLinearMap)
    (half (both D.toLinearMap) (both E.toLinearMap) D.toLinearMap E.toLinearMap)
    (half D.toLinearMap E.toLinearMap (both D.toLinearMap) (both E.toLinearMap))
    (by
      ext a b c
      simp only [half, both, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.curry_apply,
        TensorProduct.curry_apply, LinearMap.coe_restrictScalars, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply,
        LinearMap.add_apply, TensorProduct.map_tmul, Derivation.coeFn_coe, Derivation.leibniz,
        smul_eq_mul, map_smul, map_sub, map_add, TensorProduct.add_tmul, mul_comm]
      module)
    (by
      ext a b c
      simp only [half, both, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.curry_apply,
        TensorProduct.curry_apply, LinearMap.coe_restrictScalars, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply,
        LinearMap.add_apply, TensorProduct.map_tmul, Derivation.coeFn_coe, Derivation.leibniz,
        smul_eq_mul, map_smul, map_sub, map_add, TensorProduct.tmul_add, mul_comm]
      module)
    (.smul_left (.sub_left (commute_map h₁ (.one_right _)) (commute_map h₂ (.one_right _))) _)
    (.smul_left (.sub_left (commute_map (.one_right _) h₂) (commute_map (.one_right _) h₁)) _)
    (by
      ext a b c
      simp only [half, both, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.curry_apply,
        TensorProduct.curry_apply, LinearMap.coe_restrictScalars, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply,
        LinearMap.add_apply, TensorProduct.map_tmul, Derivation.coeFn_coe, map_smul, map_sub,
        map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
      module)

theorem moyal_coeff (n : ℕ) (a b : A) : (moyal D E h).coeff n a b = (n.factorial : k)⁻¹ •
    LinearMap.mul' k A (((2⁻¹ : k) • (TensorProduct.map D.toLinearMap E.toLinearMap -
      TensorProduct.map E.toLinearMap D.toLinearMap) : Module.End k (A ⊗[k] A)) ^ n <| a ⊗ₜ b) :=
  rfl

theorem moyal_bracket (a b : A) : (moyal D E h).bracket a b = D a * E b - E a * D b := by
  have h₁ : ∀ a b, (moyal D E h).coeff 1 a b = (2⁻¹ : k) • (D a * E b - E a * D b) := fun a b => by
    rw [moyal_coeff]
    simp
  rw [bracket_apply, h₁, h₁, ← smul_sub, mul_comm (D b), mul_comm (E b)]
  module

/-- The element `1` is neutral for the Moyal–Weyl product. -/
theorem isUnital_moyal : (moyal D E h).IsUnital := by
  rintro (_ | n) hn a
  · exact (hn rfl).elim
  rw [moyal_coeff, moyal_coeff, pow_succ]
  simp

section Plane

open MvPolynomial PoissonPlane

variable (k)

/-- **The Moyal–Weyl product of polynomials in two variables.** -/
def moyalPlane : StarProduct k (Plane k) :=
  moyal (pderiv 0) (pderiv 1) fun f => (pderiv_comm f).symm

theorem isUnital_moyalPlane : (moyalPlane k).IsUnital :=
  isUnital_moyal _ _ _

/-- The coefficients of the Moyal–Weyl product of two polynomials. -/
theorem coeff_moyalPlane_apply (n : ℕ) (f g : Plane k) : (moyalPlane k).coeff n f g =
    ∑ p ∈ antidiagonal n, ((-1) ^ p.2 / (2 ^ n * p.1.factorial * p.2.factorial) : k) •
      ((pderiv 0)^[p.1] ((pderiv 1)^[p.2] f) * (pderiv 1)^[p.1] ((pderiv 0)^[p.2] g)) := by
  let D (i : Fin 2) : Module.End k (Plane k) := (pderiv i : Derivation k _ _)
  have hD : Commute (D 0) (D 1) := LinearMap.ext fun f => (pderiv_comm f).symm
  have hc : Commute ((2⁻¹ : k) • TensorProduct.map (D 0) (D 1))
      ((-2⁻¹ : k) • TensorProduct.map (D 1) (D 0)) :=
    .smul_left (.smul_right (commute_map hD hD.symm) _) _
  have h := LinearMap.congr_fun (sum_smul_pow_mul_pow (k := k)
    (B := Module.End k (Plane k ⊗[k] Plane k)) hc n) (f ⊗ₜ g)
  rw [moyalPlane, moyal_coeff, smul_sub, sub_eq_add_neg, ← neg_smul, ← map_smul,
    ← LinearMap.smul_apply]
  refine (congrArg (LinearMap.mul' k _) h.symm).trans ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_pow, TensorProduct.map_pow,
    smul_mul_smul_comm, Module.End.mul_apply, TensorProduct.map_tmul, map_sum, map_smul,
    LinearMap.mul'_apply, Module.End.pow_apply, smul_smul, D, Derivation.coeFn_coe]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp]
  congr 1
  rw [pow_add, neg_pow, inv_pow, inv_pow]
  field_simp

/-- **The power series with the Moyal–Weyl product** are a deformation quantization of the plane
whose commutators induce the bracket `{x, y} = 1`. -/
theorem inducesBracket_moyalPlane :
    (Series.quantization (isUnital_moyalPlane k)).InducesBracket (planeBracket 1) :=
  Series.inducesBracket _ _ fun f g => by
    rw [planeBracket_apply, one_mul]
    exact (moyal_bracket _ _ _ f g).symm

end Plane

end StarProduct

end
