import Canon.Lemmas.Soergel.Bridge
import Canon.Lemmas.Soergel.Cartan.Model

/-!
# Tensoring with the Rouquier complex of a simple reflection

For a Cartan datum over a field of characteristic zero, the complexes `B_s → R(1)` and
`R(-1) → B_s` of a simple reflection `s = s_i` are cones of maps between the Soergel bimodule
`B_s` and a shift of the polynomial ring `R`.  This file identifies their tensor products with an
arbitrary complex `X` with the explicit models `CFp C i X` and `CFm C i X`:

* `Soergel.cartanKappaZero`, `Soergel.cartanKappaOne`: the coefficients of an element of
  `R ⊗_{R^s} R` in the basis `1 ⊗ 1`, `α ⊗ 1` of this right `R`-module;
* `Soergel.reflectionTensorEquiv`: `B_s ⊗ X` is the model `CBfun C i X` on `X × X`;
* `Soergel.cartanPositive_tensor`, `Soergel.cartanNegative_tensor`: the two identifications.
-/

open TensorProduct

noncomputable section

namespace Soergel

open MvPolynomial BimoduleComplex

variable (k : Type) [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))
  (i : Fin n)

/-- The polynomial ring of the Cartan realisation. -/
abbrev CartanRing (k : Type) [Field k] (n : ℕ) : Type := MvPolynomial (Fin n) k

/-- The polynomials fixed by the reflection `s_i`. -/
abbrev cartanFixed : Subalgebra k (CartanRing k n) := fixedPoly
    (rootReflection k (C.rootRealization k) i)

section Kappa


/-- The fixed part of a multiple of a variable. -/
theorem evenPart_X_mul (j : Fin n) (f : CartanRing k n) :
    evenPart k C i (X j * f) = (X j - halfCartan k C i j • X i) * evenPart k C i f +
      halfCartan k C i j • (X i * X i * oddPart k C i f) := by
  have e : X j * f = (X j - halfCartan k C i j • X i) * f + halfCartan k C i j • (X i * f) := by
    rw [sub_mul, smul_mul_assoc, sub_add_cancel]
  rw [e, map_add, evenPart_fixed_mul k C (X_sub_halfCartan_mem k C i j), map_smul,
    evenPart_X_mul_self]

/-- The coefficient of the root in a multiple of a variable. -/
theorem oddPart_X_mul (j : Fin n) (f : CartanRing k n) :
    oddPart k C i (X j * f) = (X j - halfCartan k C i j • X i) * oddPart k C i f +
      halfCartan k C i j • evenPart k C i f := by
  have e : X j * f = (X j - halfCartan k C i j • X i) * f + halfCartan k C i j • (X i * f) := by
    rw [sub_mul, smul_mul_assoc, sub_add_cancel]
  rw [e, map_add, oddPart_fixed_mul k C (X_sub_halfCartan_mem k C i j), map_smul,
    oddPart_X_mul_self]

/-- The fixed part, as a linear map over the fixed polynomials. -/
def evenPartₗ : (CartanRing k n) →ₗ[cartanFixed k C i] (CartanRing k n) where
  toFun := evenPart k C i
  map_add' := map_add _
  map_smul' s f := evenPart_fixed_mul k C s.2 f

/-- The coefficient of the root, as a linear map over the fixed polynomials. -/
def oddPartₗ : (CartanRing k n) →ₗ[cartanFixed k C i] (CartanRing k n) where
  toFun := oddPart k C i
  map_add' := map_add _
  map_smul' s f := oddPart_fixed_mul k C s.2 f

/-- The map `f ⊗ g ↦ D f * g` on `R ⊗ R` over the fixed polynomials, for a map `D` that is linear
over them. -/
def cartanKappa (D : (CartanRing k n) →ₗ[cartanFixed k C i] (CartanRing k n)) : (CartanRing k n)
    ⊗[cartanFixed k C i] (CartanRing k n) →ₗ[k] (CartanRing k n) :=
  (TensorProduct.lift ((LinearMap.mul (fixedPoly (rootReflection k (C.rootRealization k) i))
      (CartanRing k n)).comp
    D)).restrictScalars k

omit [CharZero k] in
/-- The value of `cartanKappa D` on a pure tensor. -/
theorem cartanKappa_tmul (D : (CartanRing k n) →ₗ[cartanFixed k C i] (CartanRing k n)) (f g :
    CartanRing k n) :
    cartanKappa k C i D (f ⊗ₜ[cartanFixed k C i] g) = D f * g := rfl

omit [CharZero k] in
/-- The map `cartanKappa D` is linear for the multiplication by the right factor. -/
theorem cartanKappa_one_tmul_mul (D : (CartanRing k n) →ₗ[cartanFixed k C i] (CartanRing k n)) (g :
    CartanRing k n) (t : (CartanRing k n) ⊗[cartanFixed k C i] (CartanRing k n)) :
    cartanKappa k C i D ((1 ⊗ₜ[cartanFixed k C i] g) * t) = g * cartanKappa k C i D t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, cartanKappa_tmul, cartanKappa_tmul]
    ring
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

/-- The coefficient of `1 ⊗ 1` in the basis `1 ⊗ 1`, `α ⊗ 1` of `R ⊗ R` over the right factor. -/
def cartanKappaZero : (CartanRing k n) ⊗[cartanFixed k C i] (CartanRing k n) →ₗ[k] (CartanRing k n)
    :=
  cartanKappa k C i (evenPartₗ k C i)

/-- The coefficient of `α ⊗ 1` in the basis `1 ⊗ 1`, `α ⊗ 1` of `R ⊗ R` over the right factor. -/
def cartanKappaOne : (CartanRing k n) ⊗[cartanFixed k C i] (CartanRing k n) →ₗ[k] (CartanRing k n)
    :=
  cartanKappa k C i (oddPartₗ k C i)

/-- The value of `cartanKappaZero` on a pure tensor. -/
theorem cartanKappaZero_tmul (f g : CartanRing k n) :
    cartanKappaZero k C i (f ⊗ₜ[cartanFixed k C i] g) = evenPart k C i f * g := rfl

/-- The value of `cartanKappaOne` on a pure tensor. -/
theorem cartanKappaOne_tmul (f g : CartanRing k n) :
    cartanKappaOne k C i (f ⊗ₜ[cartanFixed k C i] g) = oddPart k C i f * g := rfl

/-- The coefficient of `1 ⊗ 1` in a left multiple by a variable. -/
theorem cartanKappaZero_X_tmul_one_mul (p : Fin n) (t : (CartanRing k n) ⊗[cartanFixed k C i]
    (CartanRing k n)) :
    cartanKappaZero k C i ((X p ⊗ₜ[cartanFixed k C i] 1) * t) =
      X p * cartanKappaZero k C i t + halfCartan k C i p •
        (-(X i * cartanKappaZero k C i t) + X i * (X i * cartanKappaOne k C i t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, cartanKappaZero_tmul, cartanKappaOne_tmul,
      cartanKappaZero_tmul, evenPart_X_mul]
    simp only [smul_eq_C_mul]
    ring
  | add x y hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, map_add]
    simp only [smul_eq_C_mul]
    ring

/-- The coefficient of `α ⊗ 1` in a left multiple by a variable. -/
theorem cartanKappaOne_X_tmul_one_mul (p : Fin n) (t : (CartanRing k n) ⊗[cartanFixed k C i]
    (CartanRing k n)) :
    cartanKappaOne k C i ((X p ⊗ₜ[cartanFixed k C i] 1) * t) =
      X p * cartanKappaOne k C i t + halfCartan k C i p •
        (cartanKappaZero k C i t - X i * cartanKappaOne k C i t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, cartanKappaOne_tmul, cartanKappaOne_tmul,
      cartanKappaZero_tmul, oddPart_X_mul]
    simp only [smul_eq_C_mul]
    ring
  | add x y hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, map_add]
    simp only [smul_eq_C_mul]
    ring

omit [CharZero k] in
/-- A fixed polynomial can be moved across the tensor sign. -/
theorem tmul_fixed_mul {s : (MvPolynomial (Fin n) k)} (hs : s ∈ fixedPoly
    (rootReflection k (C.rootRealization k) i))
    (f g : CartanRing k n) :
    f ⊗ₜ[cartanFixed k C i] (s * g) = (s * f) ⊗ₜ[cartanFixed k C i] g :=
  (TensorProduct.smul_tmul (⟨s, hs⟩ : (fixedPoly (rootReflection k (C.rootRealization k) i))) f
      g).symm

/-- Every element of `R ⊗ R` over the fixed polynomials is a combination of `1 ⊗ 1` and `α ⊗ 1`
with coefficients in the right factor, given by `cartanKappaZero` and `cartanKappaOne`. -/
theorem eq_one_tmul_cartanKappaZero_add (t : (CartanRing k n) ⊗[cartanFixed k C i] (CartanRing k
    n)) :
    t = (1 ⊗ₜ[cartanFixed k C i] cartanKappaZero k C i t) +
      (X i ⊗ₜ[cartanFixed k C i] 1) * (1 ⊗ₜ[cartanFixed k C i] cartanKappaOne k C i t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [cartanKappaZero_tmul, cartanKappaOne_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, tmul_fixed_mul k C i (evenPart_mem k C i f),
      tmul_fixed_mul k C i (oddPart_mem k C i f), ← TensorProduct.add_tmul, mul_one,
      mul_comm (oddPart k C i f), evenPart_add_X_mul_oddPart]
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, mul_add]
    conv_lhs => rw [hx, hy]
    abel

/-- The coefficient of `1 ⊗ 1` in `1 ⊗ 1` is one. -/
theorem cartanKappaZero_one : cartanKappaZero k C i (1 ⊗ₜ[cartanFixed k C i] 1) = 1 := by
  rw [cartanKappaZero_tmul, evenPart_one, mul_one]

/-- The coefficient of `α ⊗ 1` in `1 ⊗ 1` is zero. -/
theorem cartanKappaOne_one : cartanKappaOne k C i (1 ⊗ₜ[cartanFixed k C i] 1) = 0 := by
  rw [cartanKappaOne_tmul, oddPart_one, zero_mul]

/-- The coefficient of `1 ⊗ 1` in `α ⊗ 1` is zero. -/
theorem cartanKappaZero_root : cartanKappaZero k C i (X i ⊗ₜ[cartanFixed k C i] 1) = 0 := by
  rw [cartanKappaZero_tmul, evenPart_X, halfCartan_self, one_smul, sub_self, zero_mul]

/-- The coefficient of `α ⊗ 1` in `α ⊗ 1` is one. -/
theorem cartanKappaOne_root : cartanKappaOne k C i (X i ⊗ₜ[cartanFixed k C i] 1) = 1 := by
  rw [cartanKappaOne_tmul, oddPart_X, halfCartan_self, map_one, one_mul]

/-- The multiplication in terms of the two coefficients. -/
theorem reflectionMul_eq_cartanKappa (t : (CartanRing k n) ⊗[cartanFixed k C i] (CartanRing k n)) :
    reflectionMul k (C.rootRealization k) i t = cartanKappaZero k C i t + X i * cartanKappaOne k C i
        t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [cartanKappaZero_tmul, cartanKappaOne_tmul, ← mul_assoc, ← add_mul,
      evenPart_add_X_mul_oddPart]
    change Algebra.TensorProduct.lmul' (fixedPoly (rootReflection k (C.rootRealization k) i))
        (f ⊗ₜ g) = f * g
    rw [Algebra.TensorProduct.lmul'_apply_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    ring

/-- On multiples of `α ⊗ 1 + 1 ⊗ α` the left and the right multiplication by a polynomial
agree. -/
theorem tmul_one_mul_rootUnitElement (r : CartanRing k n) :
    (r ⊗ₜ[cartanFixed k C i] (1 : CartanRing k n)) * rootUnitElement k (C.rootRealization k) i =
      ((1 : CartanRing k n) ⊗ₜ[cartanFixed k C i] r) * rootUnitElement k (C.rootRealization k) i :=
          by
  induction r using MvPolynomial.induction_on with
  | C a =>
    have hC : (MvPolynomial.C a : (CartanRing k n)) ∈ fixedPoly
        (rootReflection k (C.rootRealization k) i) :=
      Subalgebra.algebraMap_mem _ a
    rw [fixed_tmul_one k (C.rootRealization k) hC]
  | add p q hp hq => rw [TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, add_mul, hp, hq]
  | mul_X p j hp =>
    have e1 : (p * X j) ⊗ₜ[cartanFixed k C i] (1 : (CartanRing k n)) = (p ⊗ₜ[cartanFixed k C i] 1)
        * (X j ⊗ₜ[cartanFixed k C i] 1) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have e2 : (1 : (CartanRing k n)) ⊗ₜ[cartanFixed k C i] (p * X j) = (1 ⊗ₜ[cartanFixed k C i] X
        j) * (1 ⊗ₜ[cartanFixed k C i] p) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm]
    rw [e1, e2, mul_assoc, X_tmul_one_mul_rootUnitElement, ← mul_assoc,
      mul_comm (p ⊗ₜ[cartanFixed k C i] 1), mul_assoc, hp, mul_assoc]

/-- The coefficient of `1 ⊗ 1` in the image of a polynomial `r` under the map
`1 ↦ α ⊗ 1 + 1 ⊗ α` is `α r`. -/
theorem cartanKappaZero_reflectionUnit (r : CartanRing k n) :
    cartanKappaZero k C i (reflectionUnit k (C.rootRealization k) i r) = X i * r := by
  change cartanKappaZero k C i ((r ⊗ₜ[cartanFixed k C i] 1) * rootUnitElement k
      (C.rootRealization k) i) = _
  rw [tmul_one_mul_rootUnitElement, cartanKappaZero, cartanKappa_one_tmul_mul, ← cartanKappaZero,
    rootUnitElement_rootRealization, map_add, cartanKappaZero_root, cartanKappaZero_tmul,
        evenPart_one]
  ring

/-- The coefficient of `α ⊗ 1` in the image of a polynomial `r` under the map
`1 ↦ α ⊗ 1 + 1 ⊗ α` is `r`. -/
theorem cartanKappaOne_reflectionUnit (r : CartanRing k n) :
    cartanKappaOne k C i (reflectionUnit k (C.rootRealization k) i r) = r := by
  change cartanKappaOne k C i ((r ⊗ₜ[cartanFixed k C i] 1) * rootUnitElement k (C.rootRealization k)
      i) = _
  rw [tmul_one_mul_rootUnitElement, cartanKappaOne, cartanKappa_one_tmul_mul, ← cartanKappaOne,
    rootUnitElement_rootRealization, map_add, cartanKappaOne_root, cartanKappaOne_tmul, oddPart_one]
  ring

end Kappa

section ReflectionTensor

/-- An element of `R ⊗ R` over the fixed polynomials, as an element of the bimodule `B_s`. -/
def ofReflectionTensor :
    (MvPolynomial (Fin n) k ⊗[fixedPoly (rootReflection k (C.rootRealization k) i)] MvPolynomial
        (Fin n) k) ≃ₗ[k]
      (reflectionBimodule k (C.rootRealization k) i).carrier :=
  LinearEquiv.refl k _


omit [CharZero k] in
/-- The left action of a variable on `B_s` is the multiplication by `x_p ⊗ 1`. -/
theorem reflectionBimodule_xl (p : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[cartanFixed k C i] MvPolynomial (Fin n) k) :
    (reflectionBimodule k (C.rootRealization k) i).xl p (ofReflectionTensor k C i t) =
      ofReflectionTensor k C i ((MvPolynomial.X p ⊗ₜ[cartanFixed k C i] 1) * t) := rfl

omit [CharZero k] in
/-- The right action of a variable on `B_s` is the multiplication by `1 ⊗ x_p`. -/
theorem reflectionBimodule_xr (p : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[cartanFixed k C i] MvPolynomial (Fin n) k) :
    (reflectionBimodule k (C.rootRealization k) i).xr p (ofReflectionTensor k C i t) =
      ofReflectionTensor k C i ((1 ⊗ₜ[cartanFixed k C i] MvPolynomial.X p) * t) := rfl

omit [CharZero k] in
/-- The differential of `B_s` is zero. -/
theorem reflectionBimodule_d_apply (t : (reflectionBimodule k (C.rootRealization k) i).carrier) :
    (reflectionBimodule k (C.rootRealization k) i).d t = 0 := rfl

omit [CharZero k] in
/-- The sign operator of `B_s` is the identity, because `B_s` lies in homological degree zero. -/
theorem reflectionBimodule_sign_apply (t : (reflectionBimodule k (C.rootRealization k) i).carrier) :
    (reflectionBimodule k (C.rootRealization k) i).sign t = t := by
  have key : (reflectionBimodule k (C.rootRealization k) i).sign = LinearMap.id := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ =>
        (reflectionBimodule k (C.rootRealization k) i).piece p.1 p.2)
      (reflectionBimodule k (C.rootRealization k) i).isInternal ?_
    rintro ⟨a, b⟩ m hm
    rw [(reflectionBimodule k (C.rootRealization k) i).sign_of_mem hm, LinearMap.id_apply]
    by_cases hb : b = 0
    · subst hb
      simp
    · have hpiece : (reflectionBimodule k (C.rootRealization k) i).piece a b = ⊥ := if_neg hb
      rw [hpiece, Submodule.mem_bot] at hm
      rw [hm, smul_zero]
  rw [key, LinearMap.id_apply]

omit [CharZero k] in
/-- The element `1 ⊗ 1` of `B_s` has bidegree `(-1, 0)`. -/
theorem ofReflectionTensor_one_mem_piece :
    ofReflectionTensor k C i ((1 : MvPolynomial (Fin n) k) ⊗ₜ[cartanFixed k C i] 1) ∈
      (reflectionBimodule k (C.rootRealization k) i).piece (-1) 0 := by
  change _ ∈ (if (0 : ℤ) = 0 then fixedTensorPiece (rootReflection k (C.rootRealization k) i)
      (-1 + 1) else ⊥)
  rw [if_pos rfl]
  refine Submodule.subset_span ⟨0, 1, 1, one_mem_polyPiece k n, ?_, rfl⟩
  rw [show (-1 : ℤ) + 1 - 0 = 0 by norm_num]
  exact one_mem_polyPiece k n

omit [CharZero k] in
/-- The element `α ⊗ 1` of `B_s` has bidegree `(1, 0)`. -/
theorem ofReflectionTensor_root_mem_piece :
    ofReflectionTensor k C i ((MvPolynomial.X i : MvPolynomial (Fin n) k) ⊗ₜ[cartanFixed k C i] 1) ∈
      (reflectionBimodule k (C.rootRealization k) i).piece 1 0 := by
  change _ ∈ (if (0 : ℤ) = 0 then fixedTensorPiece (rootReflection k (C.rootRealization k) i)
      (1 + 1) else ⊥)
  rw [if_pos rfl]
  refine Submodule.subset_span ⟨2, _, 1, X_mem_polyPiece k n i, ?_, rfl⟩
  rw [show (1 : ℤ) + 1 - 2 = 0 by norm_num]
  exact one_mem_polyPiece k n

omit [CharZero k] in
/-- The right action of a polynomial on `B_s` is the multiplication by `1 ⊗ g`. -/
theorem ract_reflectionBimodule (g : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[cartanFixed k C i] MvPolynomial (Fin n) k) :
    ract (reflectionBimodule k (C.rootRealization k) i) g (ofReflectionTensor k C i t) =
      ofReflectionTensor k C i ((1 ⊗ₜ[cartanFixed k C i] g) * t) := by
  induction g using MvPolynomial.induction_on generalizing t with
  | C a =>
    rw [ract_C, ← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul,
      TensorProduct.tmul_smul, smul_mul_assoc, ← Algebra.TensorProduct.one_def, one_mul,
      map_smul]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, TensorProduct.tmul_add, add_mul, map_add]
  | mul_X p j hp =>
    rw [ract_mul_X, reflectionBimodule_xr, hp, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

variable (X : BimoduleComplex k n)

/-- The map `(x₀, x₁) ↦ (1 ⊗ 1) ⊗ x₀ + (α ⊗ 1) ⊗ x₁` from the model to `B_s ⊗ X`. -/
def reflectionTensorHom :
    (CBfun C i X).carrier →ₗ[k] ((reflectionBimodule k (C.rootRealization k) i).tensor X).carrier :=
  tmulₗ (reflectionBimodule k (C.rootRealization k) i) X
      (ofReflectionTensor k C i (1 ⊗ₜ[cartanFixed k C i] 1)) ∘ₗ
      CBfun.fst +
    tmulₗ (reflectionBimodule k (C.rootRealization k) i) X
        (ofReflectionTensor k C i (MvPolynomial.X i ⊗ₜ[cartanFixed k C i] 1)) ∘ₗ CBfun.snd

omit [CharZero k] in
/-- The map from the model to `B_s ⊗ X` in terms of pure tensors. -/
theorem reflectionTensorHom_apply (u : (CBfun C i X).carrier) :
    reflectionTensorHom k C i X u =
      tmul (reflectionBimodule k (C.rootRealization k) i) X
          (ofReflectionTensor k C i (1 ⊗ₜ[cartanFixed k C i] 1))
          (CBfun.fst u) +
        tmul (reflectionBimodule k (C.rootRealization k) i) X
            (ofReflectionTensor k C i (MvPolynomial.X i
            ⊗ₜ[cartanFixed k C i] 1))
          (CBfun.snd u) := rfl

/-- The map `t ⊗ x ↦ (κ₀(t) x, κ₁(t) x)` from `B_s ⊗ X` to the model. -/
def reflectionTensorInv :
    ((reflectionBimodule k (C.rootRealization k) i).tensor X).carrier →ₗ[k] (CBfun C i X).carrier :=
  tensorLift (reflectionBimodule k (C.rootRealization k) i) X
    (LinearMap.llcomp k X.carrier X.carrier (CBfun C i X).carrier CBfun.inl ∘ₗ
        (lact X).toLinearMap ∘ₗ cartanKappaZero k C i ∘ₗ
          (ofReflectionTensor k C i).symm.toLinearMap +
      LinearMap.llcomp k X.carrier X.carrier (CBfun C i X).carrier CBfun.inr ∘ₗ
        (lact X).toLinearMap ∘ₗ cartanKappaOne k C i ∘ₗ
          (ofReflectionTensor k C i).symm.toLinearMap)
    (fun p t x => by
      obtain ⟨t, rfl⟩ := (ofReflectionTensor k C i).surjective t
      simp only [LinearMap.add_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, reflectionBimodule_xr, LinearEquiv.symm_apply_apply,
        AlgHom.toLinearMap_apply, LinearMap.llcomp_apply]
      rw [cartanKappaZero, cartanKappaOne, cartanKappa_one_tmul_mul, cartanKappa_one_tmul_mul,
        mul_comm, lact_mul_X, mul_comm, lact_mul_X])

/-- The map from `B_s ⊗ X` to the model on pure tensors. -/
theorem reflectionTensorInv_tmul (t : MvPolynomial (Fin n) k ⊗[cartanFixed k C i] MvPolynomial (Fin
    n) k)
    (x : X.carrier) :
    reflectionTensorInv k C i X
        (tmul (reflectionBimodule k (C.rootRealization k) i) X (ofReflectionTensor k C i t) x) =
      CBfun.inl (lact X (cartanKappaZero k C i t) x) +
        CBfun.inr (lact X (cartanKappaOne k C i t) x) := rfl

/-- The isomorphism of the model `CBfun C i X` with `B_s ⊗ X`, on the underlying modules. -/
def reflectionTensorEquiv :
    (CBfun C i X).carrier ≃ₗ[k] ((reflectionBimodule k (C.rootRealization k) i).tensor X).carrier :=
  LinearEquiv.ofLinearMap (reflectionTensorHom k C i X) (reflectionTensorInv k C i X)
    (tensor_ext (reflectionBimodule k (C.rootRealization k) i) X fun t x => by
      obtain ⟨t, rfl⟩ := (ofReflectionTensor k C i).surjective t
      simp only [LinearMap.coe_comp, Function.comp_apply, reflectionTensorInv_tmul,
        reflectionTensorHom_apply, map_add, CBfun.fst_inl, CBfun.fst_inr, CBfun.snd_inl,
        CBfun.snd_inr, BimoduleComplex.tmul_zero, add_zero, zero_add, LinearMap.id_coe, id_eq]
      rw [← ract_tmul, ← ract_tmul, ract_reflectionBimodule, ract_reflectionBimodule,
        ← BimoduleComplex.add_tmul, ← map_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, mul_comm (1 ⊗ₜ[cartanFixed k C i] cartanKappaOne k C i t),
        ← eq_one_tmul_cartanKappaZero_add k C i t])
    (by
      ext u
      simp only [LinearMap.coe_comp, Function.comp_apply, reflectionTensorHom_apply, map_add,
        reflectionTensorInv_tmul, cartanKappaZero_one, cartanKappaOne_one, cartanKappaZero_root,
        cartanKappaOne_root, map_one, map_zero, Module.End.one_apply, LinearMap.zero_apply,
        LinearMap.id_coe, id_eq]
      refine CBfun.ext ?_ ?_
      · simp only [map_add, CBfun.fst_inl, CBfun.fst_inr, map_zero, add_zero]
      · simp only [map_add, CBfun.snd_inl, CBfun.snd_inr, add_zero, zero_add])

/-- The isomorphism from the model to `B_s ⊗ X` in terms of pure tensors. -/
theorem reflectionTensorEquiv_apply (u : (CBfun C i X).carrier) :
    reflectionTensorEquiv k C i X u =
      tmul (reflectionBimodule k (C.rootRealization k) i) X
          (ofReflectionTensor k C i (1 ⊗ₜ[cartanFixed k C i] 1))
          (CBfun.fst u) +
        tmul (reflectionBimodule k (C.rootRealization k) i) X
            (ofReflectionTensor k C i (MvPolynomial.X i
            ⊗ₜ[cartanFixed k C i] 1))
          (CBfun.snd u) := rfl

/-- The inverse isomorphism from `B_s ⊗ X` to the model on pure tensors. -/
theorem reflectionTensorEquiv_symm_tmul
    (t : MvPolynomial (Fin n) k ⊗[cartanFixed k C i] MvPolynomial (Fin n) k) (x : X.carrier) :
    (reflectionTensorEquiv k C i X).symm
        (tmul (reflectionBimodule k (C.rootRealization k) i) X (ofReflectionTensor k C i t) x) =
      CBfun.inl (lact X (cartanKappaZero k C i t) x) +
        CBfun.inr (lact X (cartanKappaOne k C i t) x) := rfl

/-- The inverse isomorphism from `B_s ⊗ X` to the model commutes with the left actions of the
variables. -/
theorem reflectionTensorEquiv_symm_xl (p : Fin n)
    (w : ((reflectionBimodule k (C.rootRealization k) i).tensor X).carrier) :
    (reflectionTensorEquiv k C i X).symm (((reflectionBimodule k (C.rootRealization k) i).tensor
        X).xl p w) =
      (CBfun C i X).xl p ((reflectionTensorEquiv k C i X).symm w) := by
  have key : (reflectionTensorEquiv k C i X).symm.toLinearMap ∘ₗ
        ((reflectionBimodule k (C.rootRealization k) i).tensor X).xl p =
      (CBfun C i X).xl p ∘ₗ (reflectionTensorEquiv k C i X).symm.toLinearMap :=
    tensor_ext (reflectionBimodule k (C.rootRealization k) i) X fun t x => by
      obtain ⟨t, rfl⟩ := (ofReflectionTensor k C i).surjective t
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, tensor_xl_tmul,
        reflectionBimodule_xl, reflectionTensorEquiv_symm_tmul]
      refine CBfun.ext ?_ ?_
      · rw [CBfun.fst_xl]
        simp only [map_add, CBfun.fst_inl, CBfun.fst_inr, CBfun.snd_inl, CBfun.snd_inr, add_zero,
          zero_add, cartanKappaZero_X_tmul_one_mul, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, map_neg, LinearMap.neg_apply,
          lact_X_mul]
      · rw [CBfun.snd_xl]
        simp only [map_add, CBfun.fst_inl, CBfun.fst_inr, CBfun.snd_inl, CBfun.snd_inr, add_zero,
          zero_add, cartanKappaOne_X_tmul_one_mul, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, map_sub, LinearMap.sub_apply, lact_X_mul]
  exact LinearMap.congr_fun key w

/-- The isomorphism of the model with `B_s ⊗ X` is a bimodule map preserving both degrees. -/
theorem reflectionTensorEquiv_isBimodHom :
    IsBimodHom (CBfun C i X) ((reflectionBimodule k (C.rootRealization k) i).tensor X) 0 0
      (reflectionTensorEquiv k C i X).toLinearMap where
  xl p u := by
    apply (reflectionTensorEquiv k C i X).symm.injective
    rw [reflectionTensorEquiv_symm_xl]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  xr p u := by
    simp only [LinearEquiv.coe_coe, reflectionTensorEquiv_apply, map_add, tensor_xr_tmul,
      CBfun.fst_xr, CBfun.snd_xr]
  mem a b u hu := by
    rw [add_zero, add_zero]
    obtain ⟨h1, h2⟩ := (CBfun.mem_piece_iff a b u).1 hu
    have e1 := tmul_mem_piece (reflectionBimodule k (C.rootRealization k) i) X
      (ofReflectionTensor_one_mem_piece k C i) h1
    have e2 := tmul_mem_piece (reflectionBimodule k (C.rootRealization k) i) X
      (ofReflectionTensor_root_mem_piece k C i) h2
    rw [show (-1 : ℤ) + (a + 1) = a by ring, zero_add] at e1
    rw [show (1 : ℤ) + (a - 1) = a by ring, zero_add] at e2
    exact add_mem e1 e2

/-- The isomorphism of the model with `B_s ⊗ X` commutes with the differentials. -/
theorem reflectionTensorEquiv_d (u : (CBfun C i X).carrier) :
    reflectionTensorEquiv k C i X ((CBfun C i X).d u) =
      ((reflectionBimodule k (C.rootRealization k) i).tensor X).d (reflectionTensorEquiv k C i X u)
          := by
  simp only [reflectionTensorEquiv_apply, map_add, tensor_d_tmul, reflectionBimodule_d_apply,
    BimoduleComplex.zero_tmul, zero_add, reflectionBimodule_sign_apply, CBfun.fst_d, CBfun.snd_d]

/-- Tensoring the complex `B_s → R(1)` with a complex `X` gives the explicit model
`CFp C i X`. -/
theorem cartanPositive_tensor :
    HtpyEquiv ((cartanPositive k (C.rootRealization k) i).tensor X) (CFp C i X) := by
  unfold cartanPositive CFp
  refine HtpyEquiv.cone_tensor_twist _ _ _ (cfpMap C i X)
    (reflectionTensorEquiv k C i X).symm (shiftRegularTensorEquiv X (-1) 1)
    (IsBimodHom.symm _ (reflectionTensorEquiv_isBimodHom k C i X))
    (shiftRegularTensorEquiv_isBimodHom X (-1) 1) ?_ (shiftRegularTensorEquiv_d X (-1) 1) ?_
  · intro m
    apply (reflectionTensorEquiv k C i X).injective
    rw [LinearEquiv.apply_symm_apply, reflectionTensorEquiv_d, LinearEquiv.apply_symm_apply]
  · intro t x
    obtain ⟨t, rfl⟩ := (ofReflectionTensor k C i).surjective t
    have h : tmul ((regular k n).shift (-1) 1) X
          (reflectionMul k (C.rootRealization k) i (ofReflectionTensor k C i t)) x =
        tmul ((regular k n).shift (-1) 1) X
          ((unshift (regular k n) (-1) 1).symm (ofPoly (reflectionMul k (C.rootRealization k) i t)))
              x := rfl
    refine Eq.trans ?_ (congrArg (shiftRegularTensorEquiv X (-1) 1) h.symm)
    rw [reflectionTensorEquiv_symm_tmul, shiftRegularTensorEquiv_tmul,
      reflectionMul_eq_cartanKappa]
    simp only [cfpMap, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add,
      CBfun.fst_inl, CBfun.fst_inr, CBfun.snd_inl, CBfun.snd_inr, map_zero, add_zero, zero_add,
      lact_X_mul]
    rfl

/-- Tensoring the complex `R(-1) → B_s` with a complex `X` gives the explicit model
`CFm C i X`. -/
theorem cartanNegative_tensor :
    HtpyEquiv ((cartanNegative k (C.rootRealization k) i).tensor X) (CFm C i X) := by
  unfold cartanNegative CFm
  refine HtpyEquiv.cone_tensor_twist _ _ _ (cfmMap C i X)
    (shiftRegularTensorEquiv X 1 (-1)) (reflectionTensorEquiv k C i X).symm
    (shiftRegularTensorEquiv_isBimodHom X 1 (-1))
    (IsBimodHom.symm _ (reflectionTensorEquiv_isBimodHom k C i X))
    (shiftRegularTensorEquiv_d X 1 (-1)) ?_ ?_
  · intro m
    apply (reflectionTensorEquiv k C i X).injective
    rw [LinearEquiv.apply_symm_apply, reflectionTensorEquiv_d, LinearEquiv.apply_symm_apply]
  · intro r x
    obtain ⟨r, rfl⟩ := (unshift (regular k n) 1 (-1)).symm.surjective r
    obtain ⟨r, rfl⟩ := (ofPoly (k := k) (n := n)).surjective r
    have h : tmul (reflectionBimodule k (C.rootRealization k) i) X
          (reflectionUnit k (C.rootRealization k) i ((unshift (regular k n) 1 (-1)).symm
              (ofPoly r))) x =
        tmul (reflectionBimodule k (C.rootRealization k) i) X
          (ofReflectionTensor k C i (reflectionUnit k (C.rootRealization k) i r)) x := rfl
    refine Eq.trans ?_ (congrArg (reflectionTensorEquiv k C i X).symm h.symm)
    rw [reflectionTensorEquiv_symm_tmul, shiftRegularTensorEquiv_tmul,
      cartanKappaZero_reflectionUnit, cartanKappaOne_reflectionUnit, lact_X_mul]
    rfl

end ReflectionTensor

end Soergel
