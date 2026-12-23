/-
Existence and uniqueness of the bilinear form on the free algebra `'f` with Lusztig's four laws.
-/
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Canon.Lemmas.QuantumGroup.LusztigComul

/-!
# The bilinear form on `'f` with the four laws

For a Cartan datum `C` and any family of scalars `c i`, exactly one bilinear form on the free
algebra `'f` satisfies `(1, 1) = 1`, `(θ_i, θ_j) = δ_ij c i`, `(x, y y') = (r x, y ⊗ y')` and
`(x x', y) = (x ⊗ x', r y)`, where two tensors are paired factor by factor.

The form exists: it is `(x, y) ↦ (φ x, y)` for Lusztig's form `LusztigFree.form C` and the
algebra endomorphism `φ` with `φ θ_i = c i (1 - q_i²) θ_i`, which commutes with `r`.  It is
unique: the laws give `(1, y)`, then `(θ_i, y)`, then `(θ_i x, y)` by recursion on `x`.

## Main results

* `QuantumGroup.LusztigFree.comul_rescale`: `r (φ x) = (φ ⊗ φ) (r x)`.
* `QuantumGroup.LusztigFree.formOf_laws`: the form `(φ x, y)` satisfies the four laws.
* `QuantumGroup.LusztigFree.eq_of_form_laws`: two forms with the four laws are equal.
* `QuantumGroup.LusztigFree.existsUnique_form_laws`: exactly one form has the four laws.
-/

namespace QuantumGroup

namespace LusztigFree

open FreeAlgebra TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-! ### The pairing of tensors -/

/-- The tensor product of a bilinear form with itself pairs two tensors factor by factor:
`(x₁ ⊗ x₂, y₁ ⊗ y₂) = (x₁, y₁) (x₂, y₂)`. -/
theorem bilin_tmul_tmul
    (B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
    (x₁ x₂ y₁ y₂ : FreeAlgebra (RatFunc ℚ) I) :
    LinearMap.BilinForm.tmul B B (x₁ ⊗ₜ[RatFunc ℚ] x₂) (y₁ ⊗ₜ[RatFunc ℚ] y₂) =
      B x₁ y₁ * B x₂ y₂ := by
  rw [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- The pairing of `x ⊗ x'` with a tensor `t` is the sum of the products `(x, t₁) (x', t₂)` over
the terms `t₁ ⊗ t₂` of `t`. -/
theorem bilin_tmul_left
    (B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
    (x x' : FreeAlgebra (RatFunc ℚ) I)
    (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    LinearMap.BilinForm.tmul B B (x ⊗ₜ[RatFunc ℚ] x') t =
      LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) (TensorProduct.map (B x) (B x') t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y₁ y₂ => rw [bilin_tmul_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

/-! ### Rescaling the generators -/

/-- The algebra endomorphism of the free algebra that multiplies each generator `θ_i` by the
scalar `a i`. -/
noncomputable def rescale (a : I → RatFunc ℚ) :
    FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
  FreeAlgebra.lift (RatFunc ℚ) fun i => a i • ι (RatFunc ℚ) i

/-- The rescaling on a generator. -/
@[simp] theorem rescale_ι (a : I → RatFunc ℚ) (i : I) :
    rescale a (ι (RatFunc ℚ) i) = a i • ι (RatFunc ℚ) i := by
  simp [rescale]

/-- The rescaling commutes with `τ_i`. -/
theorem twist_rescale (a : I → RatFunc ℚ) (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    twist C i (rescale a x) = rescale a (twist C i x) := by
  have h : (twist C i).comp (rescale a) = (rescale a).comp (twist C i) := by
    ext j
    simp [smul_smul, mul_comm]
  exact congrArg (fun f => f x) h

/-- The rescaling commutes with the comultiplication: `r (φ x) = (φ ⊗ φ) (r x)`. -/
theorem comul_rescale (a : I → RatFunc ℚ) (x : FreeAlgebra (RatFunc ℚ) I) :
    comul C (rescale a x) =
      TensorProduct.map (rescale a).toLinearMap (rescale a).toLinearMap (comul C x) := by
  have h1 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.map (rescale a).toLinearMap (rescale a).toLinearMap
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id t) =
        a i • TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) LinearMap.id
          (TensorProduct.map (rescale a).toLinearMap (rescale a).toLinearMap t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, map_mul, rescale_ι, smul_mul_assoc, TensorProduct.smul_tmul']
    | add s t hs ht => simp only [map_add, hs, ht, smul_add]
  have h2 : ∀ (i : I) (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.map (rescale a).toLinearMap (rescale a).toLinearMap
          (TensorProduct.map (twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i)) t) =
        a i • TensorProduct.map (twist C i).toLinearMap
          (LinearMap.mulLeft (RatFunc ℚ) (ι (RatFunc ℚ) i))
          (TensorProduct.map (rescale a).toLinearMap (rescale a).toLinearMap t) := by
    intro i t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
        map_mul, rescale_ι, smul_mul_assoc, twist_rescale, TensorProduct.tmul_smul]
    | add s t hs ht => simp only [map_add, hs, ht, smul_add]
  induction x using induction_word with
  | hw w =>
    induction w with
    | nil => simp [word_nil]
    | cons i w ih =>
      rw [word_cons, map_mul (rescale a), rescale_ι, smul_mul_assoc, map_smul, comul_ι_mul, ih,
        comul_ι_mul, map_add, h1, h2, smul_add]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]

/-! ### Existence -/

open Classical in
/-- Lusztig's form on two generators: `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹`. -/
theorem form_ι_ι (i j : I) : form C (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
    if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0 := by
  have h := form_ι_mul C i 1 (ι (RatFunc ℚ) j)
  have hd := der_ι_mul C i j 1
  rw [mul_one] at h hd
  rw [der_one, mul_zero, smul_zero, add_zero] at hd
  rw [h, hd]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : ¬ j = i := fun e => hij e.symm
    simp [hij, hji]

/-- The bilinear form `(x, y) ↦ (φ x, y)` on the free algebra, for Lusztig's form and the
rescaling `φ` with `φ θ_i = c i (1 - q_i²) θ_i`: the form with the four laws and the values
`c i` on the generators. -/
noncomputable def formOf (c : I → RatFunc ℚ) :
    FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (form C).comp
    (rescale fun i => c i * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)).toLinearMap

/-- The form `formOf C c` through Lusztig's form. -/
theorem formOf_apply (c : I → RatFunc ℚ) (x y : FreeAlgebra (RatFunc ℚ) I) :
    formOf C c x y =
      form C (rescale (fun i => c i * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)) x) y :=
  rfl

open Classical in
/-- The form `formOf C c` satisfies the four laws, with the values `c i` on the generators. -/
theorem formOf_laws (c : I → RatFunc ℚ) :
    formOf C c 1 1 = 1 ∧
      (∀ i j, formOf C c (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) = if i = j then c i else 0) ∧
      (∀ x y y', formOf C c x (y * y') =
        LinearMap.BilinForm.tmul (formOf C c) (formOf C c) (comul C x)
          (y ⊗ₜ[RatFunc ℚ] y')) ∧
      ∀ x x' y, formOf C c (x * x') y =
        LinearMap.BilinForm.tmul (formOf C c) (formOf C c) (x ⊗ₜ[RatFunc ℚ] x')
          (comul C y) := by
  set a : I → RatFunc ℚ := fun i => c i * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) with ha
  have hA : ∀ (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
      (y y' : FreeAlgebra (RatFunc ℚ) I),
      LinearMap.BilinForm.tmul (formOf C c) (formOf C c) t (y ⊗ₜ[RatFunc ℚ] y') =
        form C (contract C y'
          (TensorProduct.map (rescale a).toLinearMap (rescale a).toLinearMap t)) y := by
    intro t y y'
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      rw [bilin_tmul_tmul, TensorProduct.map_tmul, contract_tmul, map_smul,
        LinearMap.smul_apply, smul_eq_mul, mul_comm]
      rfl
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have hB : ∀ (t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
      (x x' : FreeAlgebra (RatFunc ℚ) I),
      LinearMap.BilinForm.tmul (formOf C c) (formOf C c) (x ⊗ₜ[RatFunc ℚ] x') t =
        form C (contract C (rescale a x') t) (rescale a x) := by
    intro t x x'
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y₁ y₂ =>
      rw [bilin_tmul_tmul, contract_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul,
        form_symm C y₂, form_symm C y₁, mul_comm]
      rfl
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  refine ⟨?_, fun i j => ?_, fun x y y' => ?_, fun x x' y => ?_⟩
  · rw [formOf_apply, map_one (rescale _), form_one, map_one]
  · rw [formOf_apply, rescale_ι, map_smul, LinearMap.smul_apply, form_ι_ι, smul_eq_mul]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, mul_assoc, mul_inv_cancel₀ (one_sub_sq_ne_zero C i), mul_one]
    · rw [if_neg hij, if_neg hij, mul_zero]
  · rw [hA, ← comul_rescale, form_contract_comul]
    rfl
  · rw [hB, form_contract_comul, form_symm, ← map_mul]
    rfl

/-! ### Uniqueness -/

open Classical in
/-- A bilinear form with the four laws pairs `1` with `y` to the constant term of `y`, pairs
`θ_i` with `1` to `0`, and pairs `θ_i` with `θ_j y` to `δ_ij c i` times the constant term of
`y`. -/
theorem form_laws_generator (c : I → RatFunc ℚ)
    (B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
    (h1 : B 1 1 = 1)
    (h2 : ∀ i j, B (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) = if i = j then c i else 0)
    (h3 : ∀ x y y', B x (y * y') =
      LinearMap.BilinForm.tmul B B (comul C x) (y ⊗ₜ[RatFunc ℚ] y'))
    (h4 : ∀ x x' y, B (x * x') y =
      LinearMap.BilinForm.tmul B B (x ⊗ₜ[RatFunc ℚ] x') (comul C y)) :
    (∀ y, B 1 y = FreeAlgebra.algebraMapInv y) ∧ (∀ i, B (ι (RatFunc ℚ) i) 1 = 0) ∧
      ∀ i j y, B (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j * y) =
        (if i = j then c i else 0) * FreeAlgebra.algebraMapInv y := by
  have h1θ : ∀ j, B 1 (ι (RatFunc ℚ) j) = 0 := by
    intro j
    have h := h4 1 1 (ι (RatFunc ℚ) j)
    rw [mul_one, comul_ι, map_add, bilin_tmul_tmul, bilin_tmul_tmul, h1, mul_one, one_mul] at h
    exact left_eq_add.mp h
  have hθ1 : ∀ i, B (ι (RatFunc ℚ) i) 1 = 0 := by
    intro i
    have h := h3 (ι (RatFunc ℚ) i) 1 1
    rw [mul_one, comul_ι, map_add, LinearMap.add_apply, bilin_tmul_tmul, bilin_tmul_tmul, h1,
      mul_one, one_mul] at h
    exact left_eq_add.mp h
  have hone : ∀ y, B 1 y = FreeAlgebra.algebraMapInv y := by
    intro y
    induction y using induction_word with
    | hw w =>
      cases w with
      | nil => rw [word_nil, h1, map_one]
      | cons j w =>
        rw [word_cons, h3, comul_one, bilin_tmul_tmul, h1θ, zero_mul, algebraMapInv_ι_mul]
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul a x hx => simp only [map_smul, hx]
  refine ⟨hone, hθ1, fun i j y => ?_⟩
  rw [h3, comul_ι, map_add, LinearMap.add_apply, bilin_tmul_tmul, bilin_tmul_tmul, h2, hone,
    h1θ, zero_mul, add_zero]

open Classical in
/-- Two bilinear forms on `'f` that satisfy the four laws, with the same values `c i` on the
generators, are equal. -/
theorem eq_of_form_laws (c : I → RatFunc ℚ)
    (B B' : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
    (h1 : B 1 1 = 1)
    (h2 : ∀ i j, B (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) = if i = j then c i else 0)
    (h3 : ∀ x y y', B x (y * y') =
      LinearMap.BilinForm.tmul B B (comul C x) (y ⊗ₜ[RatFunc ℚ] y'))
    (h4 : ∀ x x' y, B (x * x') y =
      LinearMap.BilinForm.tmul B B (x ⊗ₜ[RatFunc ℚ] x') (comul C y))
    (h1' : B' 1 1 = 1)
    (h2' : ∀ i j, B' (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) = if i = j then c i else 0)
    (h3' : ∀ x y y', B' x (y * y') =
      LinearMap.BilinForm.tmul B' B' (comul C x) (y ⊗ₜ[RatFunc ℚ] y'))
    (h4' : ∀ x x' y, B' (x * x') y =
      LinearMap.BilinForm.tmul B' B' (x ⊗ₜ[RatFunc ℚ] x') (comul C y)) : B = B' := by
  obtain ⟨a1, a2, a3⟩ := form_laws_generator C c B h1 h2 h3 h4
  obtain ⟨b1, b2, b3⟩ := form_laws_generator C c B' h1' h2' h3' h4'
  have hι : ∀ i, B (ι (RatFunc ℚ) i) = B' (ι (RatFunc ℚ) i) := by
    intro i
    refine linearMap_ext_word fun w => ?_
    cases w with
    | nil => rw [word_nil, a2, b2]
    | cons j w => rw [word_cons, a3, b3]
  refine linearMap_ext_word fun w => ?_
  induction w with
  | nil => exact LinearMap.ext fun y => by rw [word_nil, a1, b1]
  | cons i w ih =>
    refine LinearMap.ext fun y => ?_
    rw [word_cons, h4, h4', bilin_tmul_left, bilin_tmul_left, hι, ih]

open Classical in
/-- **Existence and uniqueness of the form with the four laws.**  For a Cartan datum `C` and
scalars `c i`, exactly one bilinear form on the free algebra `'f` satisfies `(1, 1) = 1`,
`(θ_i, θ_j) = δ_ij c i`, `(x, y y') = (r x, y ⊗ y')` and `(x x', y) = (x ⊗ x', r y)`. -/
theorem existsUnique_form_laws (c : I → RatFunc ℚ) :
    ∃! B : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
        FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ,
      B 1 1 = 1 ∧
      (∀ i j, B (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) = if i = j then c i else 0) ∧
      (∀ x y y', B x (y * y') =
        LinearMap.BilinForm.tmul B B (comul C x) (y ⊗ₜ[RatFunc ℚ] y')) ∧
      ∀ x x' y, B (x * x') y =
        LinearMap.BilinForm.tmul B B (x ⊗ₜ[RatFunc ℚ] x') (comul C y) :=
  ⟨formOf C c, formOf_laws C c, fun B hB =>
    eq_of_form_laws C c B (formOf C c) hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 (formOf_laws C c).1
      (formOf_laws C c).2.1 (formOf_laws C c).2.2.1 (formOf_laws C c).2.2.2⟩

end LusztigFree

end QuantumGroup
