/-
The braid operators of the h-adic quantized enveloping algebra of finite type are automorphisms.
-/
import Canon.Lemmas.QuantumGroup.UhBraid.Transfer
import Canon.Lemmas.QuantumGroup.UhMirror
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidInverse

/-!
# The braid operators `T_i` of `U_h(𝔤)` are automorphisms

Let `k` be a field of characteristic zero, `C` a Cartan datum of finite type and `t` a power
series with nonzero constant coefficient.  The braid operator `T_i = UhB.braidHom k C t hC ht i`
of `U_h(𝔤) = UhB k C t` is bijective, and its inverse is its conjugate `σ T_i σ` by the
anti-involution `σ` of `U_h(𝔤)` that fixes the `E_j` and the `F_j` and sends `H_j` to `-H_j`.

The identity `T_i σ T_i σ = id` is checked on the generators.  On the `H_j` it is a computation
with the Cartan matrix.  On the `E_j` and the `F_j` it is transferred from the quantum group
`U_q(𝔤)` over the field of fractions `L` of `k⟦X⟧`, where it is `Uq.braidHom_sigma_braidE` and
`Uq.braidHom_sigma_braidF`: the comparison map `UhB.ofUq : U_q(𝔤) → L ⊗ U_h(𝔤)` intertwines the
braid operators (`UhB.fracMap_braidHom_ofUq`) and the anti-involutions (`UhB.ofUq_sigma`), and
`U_h(𝔤)` embeds into `L ⊗ U_h(𝔤)`.

## Main definitions

* `QuantumGroup.UhB.sigma k C t`: the anti-involution `σ` of `U_h(𝔤)`.
* `QuantumGroup.UhB.braidHomInv k C t hC ht i`: the conjugate `σ T_i σ`.
* `QuantumGroup.UhB.braidEquiv k C t hC ht i`: the braid operator `T_i` as an automorphism of
  the `k⟦X⟧`-algebra `U_h(𝔤)`.

## Main statements

* `QuantumGroup.UhB.sigma_mul`, `QuantumGroup.UhB.sigma_sigma`: `σ` reverses products and is an
  involution.
* `QuantumGroup.UhB.ofUq_sigma`: the comparison map intertwines the anti-involutions.
* `QuantumGroup.UhB.braidHom_comp_braidHomInv`, `QuantumGroup.UhB.braidHomInv_comp_braidHom`:
  `σ T_i σ` is a two-sided inverse of `T_i`.
* `QuantumGroup.UhB.bijective_braidHom`: `T_i` is bijective.
* `QuantumGroup.UhB.braidEquiv_symm_E_self`, …, `QuantumGroup.UhB.braidEquiv_symm_F_of_ne`: the
  values of `T_i⁻¹` on the generators.
-/

open PowerSeries TensorProduct

namespace QuantumGroup

namespace UhB

section Sigma

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The anti-involution `σ` of `U_h(𝔤)`: the `k⟦X⟧`-linear endomorphism that reverses products,
fixes the `E_i` and the `F_i` and sends `H_i` to `-H_i`, hence `K_i` to `K_i⁻¹`. -/
noncomputable def sigma : UhB k C t →ₗ[k⟦X⟧] UhB k C t :=
  (MulOpposite.opLinearEquiv k⟦X⟧).symm.toLinearMap ∘ₗ (tauHom k C t).toLinearMap

variable {k C t}

/-- `σ` is the unopposite of the algebra map `UhB.tauHom` into the opposite algebra. -/
theorem sigma_apply (x : UhB k C t) : sigma k C t x = MulOpposite.unop (tauHom k C t x) :=
  rfl

/-- `σ` fixes the unit. -/
@[simp]
theorem sigma_one : sigma k C t 1 = 1 := by
  rw [sigma_apply, map_one, MulOpposite.unop_one]

/-- `σ` reverses products. -/
theorem sigma_mul (x y : UhB k C t) : sigma k C t (x * y) = sigma k C t y * sigma k C t x := by
  rw [sigma_apply, map_mul, MulOpposite.unop_mul, ← sigma_apply, ← sigma_apply]

/-- `σ` commutes with powers. -/
theorem sigma_pow (x : UhB k C t) (n : ℕ) : sigma k C t (x ^ n) = sigma k C t x ^ n := by
  rw [sigma_apply, map_pow, MulOpposite.unop_pow, ← sigma_apply]

/-- `σ` commutes with divided powers. -/
theorem sigma_dividedPower (v : (k⟦X⟧)ˣ) (x : UhB k C t) (n : ℕ) :
    sigma k C t (dividedPowerB v x n) = dividedPowerB v (sigma k C t x) n := by
  rw [dividedPowerB, dividedPowerB, map_smul, sigma_pow]

/-- `σ` fixes `E_i`. -/
@[simp]
theorem sigma_E (i : I) : sigma k C t (E k C t i) = E k C t i := by
  rw [sigma_apply, tauHom_E, MulOpposite.unop_op]

/-- `σ` fixes `F_i`. -/
@[simp]
theorem sigma_F (i : I) : sigma k C t (F k C t i) = F k C t i := by
  rw [sigma_apply, tauHom_F, MulOpposite.unop_op]

/-- `σ` sends `H_i` to `-H_i`. -/
@[simp]
theorem sigma_H (i : I) : sigma k C t (H k C t i) = -H k C t i := by
  rw [sigma_apply, tauHom_H, MulOpposite.unop_op]

/-- `σ` sends `K_i` to `K_i⁻¹`. -/
theorem sigma_K (i : I) :
    sigma k C t (K k C t i : UhB k C t) = (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [sigma_apply, tauHom_K, MulOpposite.unop_op]

/-- `σ` sends `K_i⁻¹` to `K_i`. -/
theorem sigma_K_inv (i : I) :
    sigma k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = (K k C t i : UhB k C t) := by
  have h : sigma k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = 1 := by
    have h1 := sigma_mul (K k C t i : UhB k C t) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
    rw [Units.mul_inv, sigma_one, sigma_K] at h1
    exact h1.symm
  rw [← mul_one (sigma k C t _), ← Units.inv_mul (K k C t i), ← mul_assoc, h, one_mul]

/-- **`σ` is an involution** of `U_h(𝔤)`. -/
@[simp]
theorem sigma_sigma (x : UhB k C t) : sigma k C t (sigma k C t x) = x := by
  let ψ : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
    AlgHom.ofLinearMap (sigma k C t ∘ₗ sigma k C t) (by simp) (fun x y => by simp [sigma_mul])
  have hψ : ψ = AlgHom.id k⟦X⟧ (UhB k C t) :=
    hom_ext (fun i => by change sigma k C t (sigma k C t (E k C t i)) = E k C t i; simp)
      (fun i => by change sigma k C t (sigma k C t (F k C t i)) = F k C t i; simp)
      (fun i => by change sigma k C t (sigma k C t (H k C t i)) = H k C t i; simp)
  exact AlgHom.congr_fun hψ x

end Sigma

section Comparison

variable {I : Type*} (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The extension of scalars of the anti-involution `σ` of `U_h(𝔤)` to the field of fractions
of `k⟦X⟧`. -/
noncomputable def fracSigma :
    FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t →ₗ[FractionRing k⟦X⟧]
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t :=
  (sigma k C t).baseChange (FractionRing k⟦X⟧)

variable {k C t}

/-- The extension of scalars of `σ` sends `c ⊗ a` to `c ⊗ σ a`. -/
theorem fracSigma_tmul (c : FractionRing k⟦X⟧) (a : UhB k C t) :
    fracSigma k C t (c ⊗ₜ[k⟦X⟧] a) = c ⊗ₜ[k⟦X⟧] sigma k C t a :=
  rfl

/-- The extension of scalars of `σ` sends `1 ⊗ a` to `1 ⊗ σ a`. -/
theorem fracSigma_fracMk (a : UhB k C t) :
    fracSigma k C t (Hadic.fracMk k (UhB k C t) a) =
      Hadic.fracMk k (UhB k C t) (sigma k C t a) :=
  rfl

/-- The extension of scalars of `σ` fixes the unit. -/
theorem fracSigma_one : fracSigma k C t 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, fracSigma_tmul, sigma_one]

/-- The extension of scalars of `σ` reverses products. -/
theorem fracSigma_mul (x y : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) :
    fracSigma k C t (x * y) = fracSigma k C t y * fracSigma k C t x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, mul_add]
  | tmul c a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, add_mul]
    | tmul c' b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, fracSigma_tmul, fracSigma_tmul, fracSigma_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, sigma_mul, mul_comm]

/-- **The comparison map intertwines the anti-involutions** `σ` of `U_q(𝔤)` over the field of
fractions of `k⟦X⟧` and of `U_h(𝔤)`. -/
theorem ofUq_sigma (ht : constantCoeff t ≠ 0)
    (x : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)) :
    ofUq k C t ht (Uq.sigma (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) x) =
      fracSigma k C t (ofUq k C t ht x) := by
  let φ₁ : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) →ₐ[FractionRing k⟦X⟧]
      (FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t)ᵐᵒᵖ :=
    (AlgHom.op (ofUq k C t ht)).comp
      (Uq.sigmaHom (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
  let φ₂ : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) →ₐ[FractionRing k⟦X⟧]
      (FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t)ᵐᵒᵖ :=
    (AlgHom.ofLinearMap
      ((MulOpposite.opLinearEquiv (FractionRing k⟦X⟧)).toLinearMap ∘ₗ fracSigma k C t)
      (by simp [fracSigma_one]) (fun x y => by simp [fracSigma_mul])).comp (ofUq k C t ht)
  have e₁ : ∀ y, φ₁ y = MulOpposite.op (ofUq k C t ht (Uq.sigma _ _ _ y)) := fun y => rfl
  have e₂ : ∀ y, φ₂ y = MulOpposite.op (fracSigma k C t (ofUq k C t ht y)) := fun y => rfl
  have key : φ₁ = φ₂ := by
    refine Uq.hom_ext_rootLattice (fun j => ?_) (fun j => ?_) (fun j => ?_)
    · rw [e₁, e₂, Uq.sigma_E, ofUq_E, fracSigma_fracMk, sigma_E]
    · rw [e₁, e₂, Uq.sigma_F, ofUq_F, fracSigma_fracMk, sigma_F]
    · rw [e₁, e₂, Uq.sigma_K, ← Finsupp.single_neg, ofUq_K_single_neg, ofUq_K_single,
        fracSigma_fracMk, sigma_K]
  have h := DFunLike.congr_fun key x
  rw [e₁, e₂] at h
  exact MulOpposite.op_injective h

end Comparison

section Inverse

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] (k : Type v) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

variable {k C t} in
/-- `T_i σ T_i σ` fixes `E_j` in `U_h(𝔤)`. -/
theorem braidHom_sigma_braidE (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    braidHom k C t hC ht i (sigma k C t (braidE k C t i j)) = E k C t j := by
  apply fracMk_injective hC ht
  rw [← Hadic.fracMap_fracMk, ← fracSigma_fracMk, ← ofUq_braidE ht, ← ofUq_sigma,
    fracMap_braidHom_ofUq, ← ofUq_E ht]
  congr 1
  by_cases hj : j = i
  · subst hj
    exact Uq.braidHom_sigma_braidE_self hC (qFrac_pow_ne_one k t ht) j
  · exact Uq.braidHom_sigma_braidE hC (qFrac_pow_ne_one k t ht) (Ne.symm hj)

variable {k C t} in
/-- `T_i σ T_i σ` fixes `F_j` in `U_h(𝔤)`. -/
theorem braidHom_sigma_braidF (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    braidHom k C t hC ht i (sigma k C t (braidF k C t i j)) = F k C t j := by
  apply fracMk_injective hC ht
  rw [← Hadic.fracMap_fracMk, ← fracSigma_fracMk, ← ofUq_braidF ht, ← ofUq_sigma,
    fracMap_braidHom_ofUq, ← ofUq_F ht]
  congr 1
  by_cases hj : j = i
  · subst hj
    exact Uq.braidHom_sigma_braidF_self hC (qFrac_pow_ne_one k t ht) j
  · exact Uq.braidHom_sigma_braidF hC (qFrac_pow_ne_one k t ht) (Ne.symm hj)

/-- The conjugate `σ T_i σ` of the braid operator `T_i` of `U_h(𝔤)` by the anti-involution `σ`:
a `k⟦X⟧`-algebra endomorphism, the inverse of `T_i`. -/
noncomputable def braidHomInv (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
  AlgHom.ofLinearMap
    (sigma k C t ∘ₗ (braidHom k C t hC ht i).toLinearMap ∘ₗ sigma k C t)
    (by simp) (fun x y => by simp [sigma_mul])

variable {k C t}

/-- The conjugate of `T_i` by `σ`, on elements. -/
theorem braidHomInv_apply (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I)
    (x : UhB k C t) :
    braidHomInv k C t hC ht i x = sigma k C t (braidHom k C t hC ht i (sigma k C t x)) :=
  rfl

/-- **`T_i ∘ σ T_i σ` is the identity** of `U_h(𝔤)`. -/
theorem braidHom_comp_braidHomInv (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    (braidHom k C t hC ht i).comp (braidHomInv k C t hC ht i) =
      AlgHom.id k⟦X⟧ (UhB k C t) := by
  refine hom_ext (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · rw [AlgHom.comp_apply, braidHomInv_apply, sigma_E, braidHom_E, braidHom_sigma_braidE,
      AlgHom.id_apply]
  · rw [AlgHom.comp_apply, braidHomInv_apply, sigma_F, braidHom_F, braidHom_sigma_braidF,
      AlgHom.id_apply]
  · rw [AlgHom.comp_apply, braidHomInv_apply, sigma_H, map_neg, braidHom_H, map_neg, map_sub,
      map_zsmul, sigma_H, sigma_H, map_neg, map_sub, map_zsmul, map_neg, map_neg, braidHom_H,
      braidHom_H, C.cartan_diag, AlgHom.id_apply]
    module

/-- **`σ T_i σ ∘ T_i` is the identity** of `U_h(𝔤)`. -/
theorem braidHomInv_comp_braidHom (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    (braidHomInv k C t hC ht i).comp (braidHom k C t hC ht i) =
      AlgHom.id k⟦X⟧ (UhB k C t) := by
  refine AlgHom.ext fun x => ?_
  have h := AlgHom.congr_fun (braidHom_comp_braidHomInv hC ht i) (sigma k C t x)
  rw [AlgHom.comp_apply, braidHomInv_apply, sigma_sigma, AlgHom.id_apply] at h
  rw [AlgHom.comp_apply, braidHomInv_apply, h, sigma_sigma, AlgHom.id_apply]

variable (k C t) in
/-- **Lusztig's braid automorphism `T_i`** (his `T''_{i,1}`) of the `h`-adic quantized
enveloping algebra `U_h(𝔤)` of a Cartan datum of finite type over a field of characteristic
zero, for a parameter with nonzero constant coefficient: the braid operator `UhB.braidHom` as an
automorphism of the `k⟦X⟧`-algebra `U_h(𝔤)`, with inverse `σ T_i σ`. -/
noncomputable def braidEquiv (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    UhB k C t ≃ₐ[k⟦X⟧] UhB k C t :=
  AlgEquiv.ofAlgHom (braidHom k C t hC ht i) (braidHomInv k C t hC ht i)
    (braidHom_comp_braidHomInv hC ht i) (braidHomInv_comp_braidHom hC ht i)

/-- The braid automorphism is the braid operator. -/
@[simp]
theorem braidEquiv_apply (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I)
    (x : UhB k C t) : braidEquiv k C t hC ht i x = braidHom k C t hC ht i x :=
  rfl

/-- **The inverse of the braid automorphism**: `T_i⁻¹ = σ T_i σ` on `U_h(𝔤)`. -/
theorem braidEquiv_symm_apply (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I)
    (x : UhB k C t) :
    (braidEquiv k C t hC ht i).symm x =
      sigma k C t (braidHom k C t hC ht i (sigma k C t x)) :=
  rfl

/-- **The braid operator `T_i` of `U_h(𝔤)` is bijective.** -/
theorem bijective_braidHom (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    Function.Bijective (braidHom k C t hC ht i) :=
  (braidEquiv k C t hC ht i).bijective

/-- `T_i⁻¹ (E_i) = -K_i⁻¹ F_i` in `U_h(𝔤)`. -/
theorem braidEquiv_symm_E_self (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    (braidEquiv k C t hC ht i).symm (E k C t i) =
      -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * F k C t i) := by
  rw [braidEquiv_symm_apply, sigma_E, braidHom_E_self, map_neg, sigma_mul, sigma_K, sigma_F]

/-- `T_i⁻¹ (F_i) = -E_i K_i` in `U_h(𝔤)`. -/
theorem braidEquiv_symm_F_self (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    (braidEquiv k C t hC ht i).symm (F k C t i) = -(E k C t i * (K k C t i : UhB k C t)) := by
  rw [braidEquiv_symm_apply, sigma_F, braidHom_F_self, map_neg, sigma_mul, sigma_E, sigma_K_inv]

/-- `T_i⁻¹ (H_j) = H_j - a_ji H_i` in `U_h(𝔤)`: on the Cartan generators `T_i` is the
reflection, an involution. -/
theorem braidEquiv_symm_H (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    (braidEquiv k C t hC ht i).symm (H k C t j) = H k C t j - C.cartan j i • H k C t i := by
  rw [braidEquiv_symm_apply, sigma_H, map_neg, braidHom_H, map_neg, map_sub, map_zsmul, sigma_H,
    sigma_H]
  module

/-- `T_i⁻¹ (K_j) = K_j K_i^(-a_ij)` in `U_h(𝔤)`, on the units `K_j`. -/
theorem map_braidEquiv_symm_K (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i j : I) :
    Units.map ((braidEquiv k C t hC ht i).symm : UhB k C t →* UhB k C t) (K k C t j) =
      K k C t j * K k C t i ^ (-C.cartan i j) := by
  rw [← expUnit_braidH]
  refine Units.ext ?_
  have h : ((braidEquiv k C t hC ht i).symm : UhB k C t →ₐ[k⟦X⟧] UhB k C t) (H k C t j) =
      braidH k C t i j := braidEquiv_symm_H hC ht i j
  rw [Units.coe_map, MonoidHom.coe_coe, K_val, ← AlgEquiv.coe_toAlgHom, map_cartan, expUnit_val, h]

/-- `T_i⁻¹ (E_j) = ∑_{s=0}^{r} (-1)^s q_i^(-s) E_i^(s) E_j E_i^(r-s)` in `U_h(𝔤)`, for `j ≠ i`
and `r = -a_ij` (the value of Lusztig's `T'_{i,-1}`). -/
theorem braidEquiv_symm_E_of_ne (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hj : j ≠ i) :
    (braidEquiv k C t hC ht i).symm (E k C t j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k⟦X⟧) ^ s * (((q k t ^ C.d i) ^ (-(s : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (dividedPowerB (q k t ^ C.d i) (E k C t i) s * E k C t j *
            dividedPowerB (q k t ^ C.d i) (E k C t i) ((-C.cartan i j).toNat - s)) := by
  rw [braidEquiv_symm_apply, sigma_E, braidHom_E_of_ne hC ht hj, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, sigma_mul, sigma_mul, sigma_dividedPower, sigma_dividedPower, sigma_E, sigma_E,
    mul_assoc]

/-- `T_i⁻¹ (F_j) = ∑_{s=0}^{r} (-1)^s q_i^s F_i^(r-s) F_j F_i^(s)` in `U_h(𝔤)`, for `j ≠ i` and
`r = -a_ij` (the value of Lusztig's `T'_{i,-1}`). -/
theorem braidEquiv_symm_F_of_ne (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {i j : I}
    (hj : j ≠ i) :
    (braidEquiv k C t hC ht i).symm (F k C t j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k⟦X⟧) ^ s * (((q k t ^ C.d i) ^ (s : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (dividedPowerB (q k t ^ C.d i) (F k C t i) ((-C.cartan i j).toNat - s) * F k C t j *
            dividedPowerB (q k t ^ C.d i) (F k C t i) s) := by
  rw [braidEquiv_symm_apply, sigma_F, braidHom_F_of_ne hC ht hj, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, sigma_mul, sigma_mul, sigma_dividedPower, sigma_dividedPower, sigma_F, sigma_F,
    mul_assoc]

end Inverse

end UhB

end QuantumGroup
