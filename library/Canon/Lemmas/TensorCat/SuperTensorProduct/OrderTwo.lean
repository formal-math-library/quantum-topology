import Canon.Lemmas.TensorCat.GroupTheoretical.FunctionAlgebra
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.SuperTensorProduct.UnitPlus

/-!
# Functions on a group of order two

The algebra of functions on a group of order two is the sum of the constants and of the multiples
of the sign character, which squares to one.

* `TensorCat.GroupTheoretical.orderTwoSign`: the sign character.
* `TensorCat.GroupTheoretical.funUnitPlus`: the decomposition.
-/

universe w

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace TensorCat.GroupTheoretical

variable {k : Type w} [Field k] {K : Type w} [Group K] [Finite K] (e : K ≃* ℤˣ)

/-- The sign character of a group of order two. -/
abbrev orderTwoSign (k : Type w) [Field k] (e : K ≃* ℤˣ) : K →* k :=
  (intUnitsSign k).comp e.toMonoidHom

omit [Finite K] in
theorem eq_one_or (g : K) : g = 1 ∨ g = e.symm (-1) :=
  (Int.units_eq_one_or (e g)).imp (fun h => e.injective (h.trans (map_one e).symm)) fun h =>
    e.injective (h.trans (e.apply_symm_apply _).symm)

omit [Finite K] in
theorem orderTwoSign_neg_one : orderTwoSign k e (e.symm (-1)) = -1 := by
  simp [orderTwoSign, intUnitsSign]

omit [Finite K] in
theorem symm_neg_one_mul_self : e.symm (-1) * e.symm (-1) = 1 := by
  rw [← map_mul]; simp

omit [Finite K] in
theorem inv_symm_neg_one : (e.symm (-1))⁻¹ = e.symm (-1) :=
  inv_eq_of_mul_eq_one_right (symm_neg_one_mul_self e)

/-- The mean of a function on a group of order two. -/
def evenPart : (K → k) →ₗ[k] k :=
  (2 : k)⁻¹ • ((LinearMap.proj 1 : (K → k) →ₗ[k] k) + LinearMap.proj (e.symm (-1)))

/-- The coefficient of the sign character in a function on a group of order two. -/
def oddPart : (K → k) →ₗ[k] k :=
  (2 : k)⁻¹ • ((LinearMap.proj 1 : (K → k) →ₗ[k] k) - LinearMap.proj (e.symm (-1)))

omit [Finite K] in
theorem evenPart_apply (f : K → k) : evenPart e f = 2⁻¹ * (f 1 + f (e.symm (-1))) := rfl

omit [Finite K] in
theorem oddPart_apply (f : K → k) : oddPart e f = 2⁻¹ * (f 1 - f (e.symm (-1))) := rfl

omit [Finite K] in
theorem orderTwoSign_mul_self (g : K) : orderTwoSign k e g * orderTwoSign k e g = 1 := by
  rcases eq_one_or e g with rfl | rfl
  · simp
  · rw [orderTwoSign_neg_one]; norm_num

/-- The sign character is its own inverse. -/
def signSquare : characterLine (orderTwoSign k e) ⊗ characterLine (orderTwoSign k e) ≅
    𝟙_ (FDRep k K) where
  hom := repHom (W := 𝟙_ (FDRep k K)) (LinearMap.mul' k k) fun g v => by
    refine LinearMap.congr_fun (?_ : LinearMap.mul' k k ∘ₗ TensorProduct.map
      ((characterLine (orderTwoSign k e)).ρ g) ((characterLine (orderTwoSign k e)).ρ g) =
        LinearMap.mul' k k) v
    refine TensorProduct.ext' fun (x y : k) => ?_
    change orderTwoSign k e g * x * (orderTwoSign k e g * y) = x * y
    rw [mul_mul_mul_comm, orderTwoSign_mul_self, one_mul]
  inv := repHom (V := 𝟙_ (FDRep k K)) ((TensorProduct.mk k k k).flip 1) fun g v => by
    change (v ⊗ₜ 1 : k ⊗[k] k) =
      (orderTwoSign k e g * v) ⊗ₜ[k] (orderTwoSign k e g * (1 : k))
    rw [← smul_eq_mul, ← smul_eq_mul, TensorProduct.smul_tmul_smul, orderTwoSign_mul_self,
      one_smul]
  hom_inv_id := repHom_ext_tmul fun (x y : k) => by
    change ((x * y) ⊗ₜ[k] (1 : k) : k ⊗[k] k) = x ⊗ₜ y
    rw [mul_comm, ← smul_eq_mul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  inv_hom_id := repHom_ext fun x => mul_one x

/-- The functions on a group of order two are the sum of the constants and the multiples of the
sign character. -/
def funUnitPlus (h2 : (2 : k) ≠ 0) :
    UnitPlus (characterLine (orderTwoSign k e)) (funRep k K) where
  fst := repHom (W := 𝟙_ (FDRep k K)) (evenPart e) fun g v => by
    change evenPart e (fun h => v (g⁻¹ * h)) = evenPart e v
    rw [evenPart_apply, evenPart_apply]
    rcases eq_one_or e g with rfl | rfl
    · simp
    · rw [inv_symm_neg_one, symm_neg_one_mul_self, mul_one, add_comm]
  snd := repHom (W := characterLine (orderTwoSign k e)) (oddPart e) fun g v => by
    change oddPart e (fun h => v (g⁻¹ * h)) = orderTwoSign k e g * oddPart e v
    rw [oddPart_apply, oddPart_apply]
    rcases eq_one_or e g with rfl | rfl
    · simp
    · rw [inv_symm_neg_one, symm_neg_one_mul_self, mul_one, orderTwoSign_neg_one]
      ring
  inr := characterLineHom (orderTwoSign k e) (funRep k K) (orderTwoSign k e) fun g => by
    funext h
    change orderTwoSign k e (g⁻¹ * h) = orderTwoSign k e g * orderTwoSign k e h
    rcases eq_one_or e g with rfl | rfl
    · simp
    · rw [inv_symm_neg_one, map_mul]
  square := signSquare e
  one_fst := repHom_ext fun x => by
    change evenPart e (algebraMap k (K → k) x) = x
    change 2⁻¹ * (x + x) = x
    rw [← two_mul, inv_mul_cancel_left₀ h2]
  one_snd := repHom_ext fun x => by
    change oddPart e (algebraMap k (K → k) x) = 0
    change 2⁻¹ * (x - x) = 0
    rw [sub_self, mul_zero]
  inr_fst := repHom_ext fun (x : k) => by
    change evenPart e (x • ⇑(orderTwoSign k e)) = 0
    rw [map_smul, evenPart_apply, orderTwoSign_neg_one, map_one, add_neg_cancel, mul_zero,
      smul_zero]
  inr_snd := repHom_ext fun (x : k) => by
    change oddPart e (x • ⇑(orderTwoSign k e)) = x
    rw [map_smul, oddPart_apply, orderTwoSign_neg_one, map_one, sub_neg_eq_add, one_add_one_eq_two,
      inv_mul_cancel₀ h2, smul_eq_mul, mul_one]
  total := repHom_ext fun f => by
    change algebraMap k (K → k) (evenPart e f) + oddPart e f • ⇑(orderTwoSign k e) = f
    funext g
    change 2⁻¹ * (f 1 + f (e.symm (-1))) + 2⁻¹ * (f 1 - f (e.symm (-1))) * orderTwoSign k e g = f g
    rcases eq_one_or e g with rfl | rfl
    · rw [map_one]
      linear_combination f 1 * inv_mul_cancel₀ h2
    · rw [orderTwoSign_neg_one]
      linear_combination f (e.symm (-1)) * inv_mul_cancel₀ h2
  mul_inr := repHom_ext_tmul fun (x y : k) => by
    funext g
    change x * orderTwoSign k e g * (y * orderTwoSign k e g) = x * y
    rw [mul_mul_mul_comm, orderTwoSign_mul_self, mul_one]

end TensorCat.GroupTheoretical
