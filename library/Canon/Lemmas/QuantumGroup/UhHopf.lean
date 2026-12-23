/-
Values and first properties of the coproduct, the counit and the antipode of the h-adic
quantum group.
-/
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhCharacter
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.Bialgebra

/-!
# The Hopf structure maps of `U_h(𝔤)`

For the coproduct `Δ`, the counit `ε` and the antipode `S` of `QuantumGroup.UhB k C t` this file
proves

* the values on the generators and on the elements `K_i`, which are group-like;
* that `Δ` is coassociative, for the associativity map
  `Hadic.completedTensorAssoc : (A ⊗̂ A) ⊗̂ A → A ⊗̂ (A ⊗̂ A)` of the completed tensor product;
* that `ε` is the only algebra map to `k⟦X⟧`, the counit axioms
  `(ε ⊗̂ id) ∘ Δ = id = (id ⊗̂ ε) ∘ Δ`, and with them the bialgebra axioms
  `Hadic.IsBialgebra k Δ ε`;
* that `S` reverses products, its square on `E_i`, `ε ∘ S = ε`, and the antipode axioms
  `m ∘ (S ⊗̂ id) ∘ Δ = η ∘ ε = m ∘ (id ⊗̂ S) ∘ Δ`;
* that `Δ` and `S` are determined by their values on the generators;
* that `S` is bijective, with inverse the map that reverses products and sends `E_i`, `F_i`,
  `H_i` to `-E_i K_i⁻¹`, `-K_i F_i`, `-H_i`, and that `S²` is conjugation by every unit that
  conjugates the generators as `K_{2ρ}` does;
* that for `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` the coproduct is not cocommutative and the antipode
  is not an involution.

The antipode axioms are proved on the generators first and extended by
`QuantumGroup.UhB.linearMap_eq_zero_of_mul_right`: a linear map from `U_h(𝔤)` to a separated
module vanishes when it kills `1` and its kernel is stable under multiplication by the
generators.
-/

open scoped TensorProduct

open PowerSeries

namespace QuantumGroup

namespace UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

section Comul

/-- `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i`. -/
theorem comul_E (i : I) : comul k C t (E k C t i) =
    Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : UhB k C t) (E k C t i) :=
  lift_E _ _ _ _ i

/-- `Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`. -/
theorem comul_F (i : I) : comul k C t (F k C t i) =
    Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
      Hadic.tmul k 1 (F k C t i) :=
  lift_F _ _ _ _ i

/-- `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`. -/
theorem comul_H (i : I) : comul k C t (H k C t i) =
    Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i) :=
  lift_H _ _ _ _ i

/-- The coproduct of the exponential `e^{X s H_i}` is `e^{X s H_i} ⊗̂ e^{X s H_i}`. -/
theorem comul_cartanEval_exp (i : I) (s : k⟦X⟧) :
    comul k C t (cartanEval k (H k C t i) ((exp (Polynomial k)).subst (cartanArg k s))) =
      Hadic.tmul k (cartanEval k (H k C t i) ((exp (Polynomial k)).subst (cartanArg k s)))
        (cartanEval k (H k C t i) ((exp (Polynomial k)).subst (cartanArg k s))) := by
  have hc : Commute (Hadic.inl k (UhB k C t) (UhB k C t) (H k C t i))
      (Hadic.inr k (UhB k C t) (UhB k C t) (H k C t i)) := by
    rw [commute_iff_eq, Hadic.inl_mul_inr, Hadic.inr_mul_inl]
  rw [map_cartanEval, comul_H, ← Hadic.inl_apply, ← Hadic.inr_apply, cartanEval_add_exp s hc,
    ← map_cartanEval, ← map_cartanEval, Hadic.inl_mul_inr]

/-- The elements `K_i` are group-like: `Δ(K_i) = K_i ⊗̂ K_i`. -/
theorem comul_K (i : I) : comul k C t (K k C t i : UhB k C t) =
    Hadic.tmul k (K k C t i : UhB k C t) (K k C t i : UhB k C t) := by
  rw [K_eq_cartanEval, comul_cartanEval_exp]

/-- `Δ(K_i⁻¹) = K_i⁻¹ ⊗̂ K_i⁻¹`. -/
theorem comul_K_inv (i : I) : comul k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
    Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have h := comul_cartanEval_exp k C t i (-(C.d i • t))
  have e : cartanArg k (-(C.d i • t)) = -cartanArg k (C.d i • t) := by
    simp [cartanArg]
  rw [e] at h
  rw [K_inv_eq_cartanEval, h]

end Comul

section Counit

/-- `ε(E_i) = 0`. -/
theorem counit_E (i : I) : counit k C t (E k C t i) = 0 :=
  lift_E _ _ _ _ i

/-- `ε(F_i) = 0`. -/
theorem counit_F (i : I) : counit k C t (F k C t i) = 0 :=
  lift_F _ _ _ _ i

/-- `ε(H_i) = 0`. -/
theorem counit_H (i : I) : counit k C t (H k C t i) = 0 :=
  lift_H _ _ _ _ i

/-- `ε(K_i) = 1`. -/
theorem counit_K (i : I) : counit k C t (K k C t i : UhB k C t) = 1 := by
  have h := cartanEval_algebraMap_exp (B := k⟦X⟧) (C.d i • t) (0 : k)
  rw [map_zero, map_zero, zero_mul, exp_subst_zero, map_one] at h
  rw [K_eq_cartanEval, map_cartanEval, counit_H, h]

end Counit

section CounitUnique

/-- The counit is the only homomorphism of `k⟦X⟧`-algebras from `U_h(𝔤)` to `k⟦X⟧`. -/
theorem eq_counit (φ : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) : φ = counit k C t :=
  hom_ext (fun i => by rw [algHom_E_eq_zero, counit_E])
    (fun i => by rw [algHom_F_eq_zero, counit_F]) fun i => by rw [algHom_H_eq_zero, counit_H]

end CounitUnique

section CounitAxiom

/-- The algebra map `a ⊗̂ b ↦ ε(a) b` from the completed tensor square of `U_h(𝔤)` to
`U_h(𝔤)`: the counit on the first factor. -/
noncomputable def counitLeft : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧] UhB k C t :=
  Hadic.completionLift k
    ((Algebra.TensorProduct.lid k⟦X⟧ (UhB k C t)).toAlgHom.comp
      (Algebra.TensorProduct.map (counit k C t) (AlgHom.id k⟦X⟧ (UhB k C t))))

/-- The algebra map `a ⊗̂ b ↦ ε(b) a` from the completed tensor square of `U_h(𝔤)` to
`U_h(𝔤)`: the counit on the second factor. -/
noncomputable def counitRight : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧] UhB k C t :=
  Hadic.completionLift k
    ((Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ (UhB k C t)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ (UhB k C t)) (counit k C t)))

theorem counitLeft_tmul (a b : UhB k C t) :
    counitLeft k C t (Hadic.tmul k a b) = counit k C t a • b := by
  rw [counitLeft, Hadic.tmul, Hadic.completionLift_toCompletion]
  simp

theorem counitRight_tmul (a b : UhB k C t) :
    counitRight k C t (Hadic.tmul k a b) = counit k C t b • a := by
  rw [counitRight, Hadic.tmul, Hadic.completionLift_toCompletion]
  simp

/-- The counit axiom `(ε ⊗̂ id) ∘ Δ = id`. -/
theorem counitLeft_comp_comul :
    (counitLeft k C t).comp (comul k C t) = AlgHom.id k⟦X⟧ (UhB k C t) := by
  refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [AlgHom.comp_apply, comul_E, map_add, counitLeft_tmul, counitLeft_tmul, counit_E,
      counit_K, zero_smul, one_smul, zero_add]
    rfl
  · rw [AlgHom.comp_apply, comul_F, map_add, counitLeft_tmul, counitLeft_tmul, counit_F,
      map_one, zero_smul, one_smul, zero_add]
    rfl
  · rw [AlgHom.comp_apply, comul_H, map_add, counitLeft_tmul, counitLeft_tmul, counit_H,
      map_one, zero_smul, one_smul, zero_add]
    rfl

/-- `ε(K_i⁻¹) = 1`. -/
theorem counit_K_inv (i : I) : counit k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = 1 := by
  have h : counit k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
      counit k C t (K k C t i : UhB k C t) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rwa [counit_K, mul_one] at h

/-- The counit axiom `(id ⊗̂ ε) ∘ Δ = id`. -/
theorem counitRight_comp_comul :
    (counitRight k C t).comp (comul k C t) = AlgHom.id k⟦X⟧ (UhB k C t) := by
  refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [AlgHom.comp_apply, comul_E, map_add, counitRight_tmul, counitRight_tmul, counit_E,
      map_one, zero_smul, one_smul, add_zero]
    rfl
  · rw [AlgHom.comp_apply, comul_F, map_add, counitRight_tmul, counitRight_tmul, counit_F,
      counit_K_inv, zero_smul, one_smul, add_zero]
    rfl
  · rw [AlgHom.comp_apply, comul_H, map_add, counitRight_tmul, counitRight_tmul, counit_H,
      map_one, zero_smul, one_smul, add_zero]
    rfl

end CounitAxiom

section Antipode

theorem antipode_apply (x : UhB k C t) :
    antipode k C t x = MulOpposite.unop (antipodeHom k C t x) :=
  rfl

/-- `S(1) = 1`. -/
theorem antipode_one : antipode k C t 1 = 1 := by
  rw [antipode_apply, map_one, MulOpposite.unop_one]

/-- The antipode reverses products. -/
theorem antipode_mul (x y : UhB k C t) :
    antipode k C t (x * y) = antipode k C t y * antipode k C t x := by
  rw [antipode_apply, map_mul, MulOpposite.unop_mul, ← antipode_apply, ← antipode_apply]

/-- `S(E_i) = -K_i⁻¹ E_i`. -/
theorem antipode_E (i : I) : antipode k C t (E k C t i) =
    -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) := by
  rw [antipode_apply, antipodeHom, lift_E]
  rfl

/-- `S(F_i) = -F_i K_i`. -/
theorem antipode_F (i : I) : antipode k C t (F k C t i) =
    -(F k C t i * (K k C t i : UhB k C t)) := by
  rw [antipode_apply, antipodeHom, lift_F]
  rfl

/-- `S(H_i) = -H_i`. -/
theorem antipode_H (i : I) : antipode k C t (H k C t i) = -H k C t i := by
  rw [antipode_apply, antipodeHom, lift_H]
  rfl

/-- `S(K_i) = K_i⁻¹`. -/
theorem antipode_K (i : I) : antipode k C t (K k C t i : UhB k C t) =
    (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have h : antipodeHom k C t (H k C t i) = MulOpposite.op (-H k C t i) := by
    rw [antipodeHom, lift_H]
    rfl
  rw [antipode_apply, K_eq_cartanEval, map_cartanEval, h, cartanEval_op, MulOpposite.unop_op,
    cartanEval_neg_exp, K_inv_eq_cartanEval]

/-- `S(K_i⁻¹) = K_i`. -/
theorem antipode_K_inv (i : I) : antipode k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
    (K k C t i : UhB k C t) := by
  have h : antipode k C t (K k C t i : UhB k C t) *
      antipode k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = 1 := by
    rw [← antipode_mul, Units.inv_mul, antipode_one]
  rw [antipode_K] at h
  calc antipode k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
      = (K k C t i : UhB k C t) * ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
          antipode k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
    _ = (K k C t i : UhB k C t) := by rw [h, mul_one]

/-- The square of the antipode on `E_i`: `S²(E_i) = K_i⁻¹ E_i K_i`. -/
theorem antipode_antipode_E (i : I) : antipode k C t (antipode k C t (E k C t i)) =
    (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i * (K k C t i : UhB k C t) := by
  rw [antipode_E, map_neg, antipode_mul, antipode_E, antipode_K_inv, neg_mul, neg_neg]

/-- The square of the antipode on `F_i`: `S²(F_i) = K_i⁻¹ F_i K_i`. -/
theorem antipode_antipode_F (i : I) : antipode k C t (antipode k C t (F k C t i)) =
    (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * F k C t i * (K k C t i : UhB k C t) := by
  rw [antipode_F, map_neg, antipode_mul, antipode_F, antipode_K, mul_neg, neg_neg, mul_assoc]

/-- The square of the antipode fixes `H_i`. -/
theorem antipode_antipode_H (i : I) :
    antipode k C t (antipode k C t (H k C t i)) = H k C t i := by
  rw [antipode_H, map_neg, antipode_H, neg_neg]

/-- The linear map `a ⊗̂ b ↦ S(a) b` from the completed tensor square of `U_h(𝔤)` to
`U_h(𝔤)`. -/
noncomputable def antipodeMulLeft :
    Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₗ[k⟦X⟧] UhB k C t :=
  Hadic.completionLinearLift k
    (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ TensorProduct.map (antipode k C t) LinearMap.id)

/-- The linear map `a ⊗̂ b ↦ a S(b)` from the completed tensor square of `U_h(𝔤)` to
`U_h(𝔤)`. -/
noncomputable def antipodeMulRight :
    Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₗ[k⟦X⟧] UhB k C t :=
  Hadic.completionLinearLift k
    (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ TensorProduct.map LinearMap.id (antipode k C t))

theorem antipodeMulLeft_tmul (a b : UhB k C t) :
    antipodeMulLeft k C t (Hadic.tmul k a b) = antipode k C t a * b := by
  rw [antipodeMulLeft, Hadic.tmul, Hadic.completionLinearLift_toCompletion]
  simp

theorem antipodeMulRight_tmul (a b : UhB k C t) :
    antipodeMulRight k C t (Hadic.tmul k a b) = a * antipode k C t b := by
  rw [antipodeMulRight, Hadic.tmul, Hadic.completionLinearLift_toCompletion]
  simp

/-- The antipode axiom `m ∘ (S ⊗̂ id) ∘ Δ = η ∘ ε` on the generators `E_i`. -/
theorem antipodeMulLeft_comul_E (i : I) :
    antipodeMulLeft k C t (comul k C t (E k C t i)) = 0 := by
  rw [comul_E, map_add, antipodeMulLeft_tmul, antipodeMulLeft_tmul, antipode_E, antipode_K,
    mul_one, neg_add_cancel]

/-- The antipode axiom `m ∘ (S ⊗̂ id) ∘ Δ = η ∘ ε` on the generators `F_i`. -/
theorem antipodeMulLeft_comul_F (i : I) :
    antipodeMulLeft k C t (comul k C t (F k C t i)) = 0 := by
  rw [comul_F, map_add, antipodeMulLeft_tmul, antipodeMulLeft_tmul, antipode_F, antipode_one,
    one_mul, neg_mul, mul_assoc, Units.mul_inv, mul_one, neg_add_cancel]

/-- The antipode axiom `m ∘ (S ⊗̂ id) ∘ Δ = η ∘ ε` on the generators `H_i`. -/
theorem antipodeMulLeft_comul_H (i : I) :
    antipodeMulLeft k C t (comul k C t (H k C t i)) = 0 := by
  rw [comul_H, map_add, antipodeMulLeft_tmul, antipodeMulLeft_tmul, antipode_H, antipode_one,
    one_mul, mul_one, neg_add_cancel]

/-- The antipode axiom `m ∘ (id ⊗̂ S) ∘ Δ = η ∘ ε` on the generators `E_i`. -/
theorem antipodeMulRight_comul_E (i : I) :
    antipodeMulRight k C t (comul k C t (E k C t i)) = 0 := by
  rw [comul_E, map_add, antipodeMulRight_tmul, antipodeMulRight_tmul, antipode_E, antipode_one,
    mul_one, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]

/-- The antipode axiom `m ∘ (id ⊗̂ S) ∘ Δ = η ∘ ε` on the generators `F_i`. -/
theorem antipodeMulRight_comul_F (i : I) :
    antipodeMulRight k C t (comul k C t (F k C t i)) = 0 := by
  rw [comul_F, map_add, antipodeMulRight_tmul, antipodeMulRight_tmul, antipode_F, antipode_K_inv,
    one_mul, add_neg_cancel]

/-- The antipode axiom `m ∘ (id ⊗̂ S) ∘ Δ = η ∘ ε` on the generators `H_i`. -/
theorem antipodeMulRight_comul_H (i : I) :
    antipodeMulRight k C t (comul k C t (H k C t i)) = 0 := by
  rw [comul_H, map_add, antipodeMulRight_tmul, antipodeMulRight_tmul, antipode_H, antipode_one,
    one_mul, mul_one, add_neg_cancel]

end Antipode

section Coassoc

/-- The coproduct is coassociative: `(Δ ⊗̂ id) ∘ Δ` and `(id ⊗̂ Δ) ∘ Δ` agree under the
associativity map of the completed tensor product. -/
theorem comul_isCoassociative : Hadic.IsCoassociative k (UhB k C t) (comul k C t) := by
  refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · simp only [AlgHom.comp_apply, comul_E, map_add, Hadic.completedTensorMap_tmul,
      AlgHom.id_apply, comul_K, Hadic.add_tmul, Hadic.tmul_add, Hadic.completedTensorAssoc_tmul,
      map_one, ← Hadic.tmul_one_one, add_assoc]
  · simp only [AlgHom.comp_apply, comul_F, map_add, Hadic.completedTensorMap_tmul,
      AlgHom.id_apply, comul_K_inv, Hadic.add_tmul, Hadic.tmul_add,
      Hadic.completedTensorAssoc_tmul, map_one, ← Hadic.tmul_one_one, add_assoc]
  · simp only [AlgHom.comp_apply, comul_H, map_add, Hadic.completedTensorMap_tmul,
      AlgHom.id_apply, Hadic.add_tmul, Hadic.tmul_add, Hadic.completedTensorAssoc_tmul,
      map_one, ← Hadic.tmul_one_one, add_assoc]

/-- The coproduct and the counit of `U_h(𝔤)` satisfy the bialgebra axioms. -/
theorem isBialgebra : Hadic.IsBialgebra k (comul k C t) (counit k C t) :=
  Hadic.IsBialgebra.of_counitMaps k (comul_isCoassociative k C t) (counitLeft k C t)
    (counitRight k C t) (counitLeft_tmul k C t) (counitRight_tmul k C t)
    (fun a => AlgHom.congr_fun (counitLeft_comp_comul k C t) a)
    fun a => AlgHom.congr_fun (counitRight_comp_comul k C t) a

end Coassoc

section Density

variable {k C t}
variable {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) M]

/-- A linear map from `U_h(𝔤)` to a separated module that vanishes on the classes of the
constant series vanishes. -/
theorem linearMap_eq_zero_of_mk_C (φ : UhB k C t →ₗ[k⟦X⟧] M)
    (h : ∀ a : FreeAlgebra k (I ⊕ I ⊕ I), φ (mk k C t (PowerSeries.C a)) = 0) : φ = 0 := by
  ext x
  obtain ⟨p, rfl⟩ := mk_surjective k C t x
  rw [LinearMap.zero_apply]
  refine (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨p', hp'⟩ := Hadic.exists_sub_trunc_eq p n
  refine ⟨φ (mk k C t p'), ?_⟩
  have e : mk k C t p = ∑ i ∈ Finset.range n, (X : k⟦X⟧) ^ i • mk k C t (PowerSeries.C (coeff i p)) +
      (X : k⟦X⟧) ^ n • mk k C t p' := by
    have := congrArg (mk k C t) (sub_eq_iff_eq_add'.1 hp')
    rw [this, map_add, map_sum, map_mul, map_pow, mk_X, smul_pow, one_pow, smul_one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, mk_X, smul_pow, one_pow, smul_one_mul]
  rw [e, map_add, map_sum, map_smul, Finset.sum_eq_zero, zero_add]
  intro i _
  rw [map_smul, h, smul_zero]

/-- A linear map `φ` from `U_h(𝔤)` to a separated module vanishes as soon as `φ 1 = 0` and
its kernel is stable under right multiplication by the generators. -/
theorem linearMap_eq_zero_of_mul_right (φ : UhB k C t →ₗ[k⟦X⟧] M) (h1 : φ 1 = 0)
    (hE : ∀ x i, φ x = 0 → φ (x * E k C t i) = 0)
    (hF : ∀ x i, φ x = 0 → φ (x * F k C t i) = 0)
    (hH : ∀ x i, φ x = 0 → φ (x * H k C t i) = 0) : φ = 0 := by
  have key : ∀ (a : FreeAlgebra k (I ⊕ I ⊕ I)) (x : UhB k C t), φ x = 0 →
      φ (x * mk k C t (PowerSeries.C a)) = 0 := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 c =>
      intro x hx
      have h1 : mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c)) =
          algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C c) := by
        change _ = mk k C t (preScalar k (PowerSeries.C c))
        rw [preScalar, PowerSeries.map_C]
      rw [h1, ← Algebra.commutes, ← Algebra.smul_def, map_smul, hx, smul_zero]
    | grade1 y =>
      intro x hx
      rcases y with i | i | i
      · exact hE x i hx
      · exact hF x i hx
      · exact hH x i hx
    | mul a b ha hb =>
      intro x hx
      have e : mk k C t (PowerSeries.C (a * b)) =
          mk k C t (PowerSeries.C a) * mk k C t (PowerSeries.C b) := by rw [map_mul, map_mul]
      rw [e, ← mul_assoc]
      exact hb _ (ha x hx)
    | add a b ha hb =>
      intro x hx
      rw [map_add, map_add, mul_add, map_add, ha x hx, hb x hx, add_zero]
  exact linearMap_eq_zero_of_mk_C φ fun a => by
    have := key a 1 h1
    rwa [one_mul] at this

/-- A linear map `φ` from `U_h(𝔤)` to a separated module vanishes as soon as `φ 1 = 0` and
its kernel is stable under left multiplication by the generators. -/
theorem linearMap_eq_zero_of_mul_left (φ : UhB k C t →ₗ[k⟦X⟧] M) (h1 : φ 1 = 0)
    (hE : ∀ x i, φ x = 0 → φ (E k C t i * x) = 0)
    (hF : ∀ x i, φ x = 0 → φ (F k C t i * x) = 0)
    (hH : ∀ x i, φ x = 0 → φ (H k C t i * x) = 0) : φ = 0 := by
  have key : ∀ (a : FreeAlgebra k (I ⊕ I ⊕ I)) (x : UhB k C t), φ x = 0 →
      φ (mk k C t (PowerSeries.C a) * x) = 0 := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 c =>
      intro x hx
      have h1 : mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c)) =
          algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C c) := by
        change _ = mk k C t (preScalar k (PowerSeries.C c))
        rw [preScalar, PowerSeries.map_C]
      rw [h1, ← Algebra.smul_def, map_smul, hx, smul_zero]
    | grade1 y =>
      intro x hx
      rcases y with i | i | i
      · exact hE x i hx
      · exact hF x i hx
      · exact hH x i hx
    | mul a b ha hb =>
      intro x hx
      have e : mk k C t (PowerSeries.C (a * b)) =
          mk k C t (PowerSeries.C a) * mk k C t (PowerSeries.C b) := by rw [map_mul, map_mul]
      rw [e, mul_assoc]
      exact ha _ (hb x hx)
    | add a b ha hb =>
      intro x hx
      rw [map_add, map_add, add_mul, map_add, ha x hx, hb x hx, add_zero]
  exact linearMap_eq_zero_of_mk_C φ fun a => by
    have := key a 1 h1
    rwa [mul_one] at this

end Density

section AntipodeAxiom

/-- `m(z (a ⊗̂ b)) = S(a) m(z) b` for the map `m : a ⊗̂ b ↦ S(a) b`. -/
theorem antipodeMulLeft_mul_tmul (z : Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (a b : UhB k C t) : antipodeMulLeft k C t (z * Hadic.tmul k a b) =
      antipode k C t a * antipodeMulLeft k C t z * b := by
  have h : antipodeMulLeft k C t ∘ₗ LinearMap.mulRight k⟦X⟧ (Hadic.tmul k a b) =
      LinearMap.mulLeft k⟦X⟧ (antipode k C t a) ∘ₗ LinearMap.mulRight k⟦X⟧ b ∘ₗ
        antipodeMulLeft k C t :=
    Hadic.completedTensor_linearMap_ext k fun p q => by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        Hadic.tmul_mul_tmul, antipodeMulLeft_tmul, antipode_mul, mul_assoc]
  have e := LinearMap.congr_fun h z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at e
  rw [e, mul_assoc]

/-- If `m(z)` is the scalar `r`, then `m(z w) = r • m(w)` for the map `m : a ⊗̂ b ↦ S(a) b`. -/
theorem antipodeMulLeft_mul {z : Hadic.completedTensor k (UhB k C t) (UhB k C t)} {r : k⟦X⟧}
    (hz : antipodeMulLeft k C t z = algebraMap k⟦X⟧ (UhB k C t) r)
    (w : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    antipodeMulLeft k C t (z * w) = r • antipodeMulLeft k C t w := by
  have h : antipodeMulLeft k C t ∘ₗ LinearMap.mulLeft k⟦X⟧ z = r • antipodeMulLeft k C t :=
    Hadic.completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, antipodeMulLeft_mul_tmul, hz,
        LinearMap.smul_apply, antipodeMulLeft_tmul, ← Algebra.commutes, ← Algebra.smul_def,
        smul_mul_assoc]
  exact LinearMap.congr_fun h w

/-- The antipode axiom `m ∘ (S ⊗̂ id) ∘ Δ = η ∘ ε`. -/
theorem antipodeMulLeft_comul (x : UhB k C t) :
    antipodeMulLeft k C t (comul k C t x) = algebraMap k⟦X⟧ (UhB k C t) (counit k C t x) := by
  have key : antipodeMulLeft k C t ∘ₗ (comul k C t).toLinearMap -
      Algebra.linearMap k⟦X⟧ (UhB k C t) ∘ₗ (counit k C t).toLinearMap = 0 := by
    refine linearMap_eq_zero_of_mul_right _ ?_ (fun x i hx => ?_) (fun x i hx => ?_)
      fun x i hx => ?_
    · rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one (comul k C t),
        map_one (counit k C t), ← Hadic.tmul_one_one, antipodeMulLeft_tmul, antipode_one,
        mul_one, Algebra.linearMap_apply, map_one, sub_self]
    all_goals
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply,
        sub_eq_zero] at hx
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply,
        map_mul (comul k C t), map_mul (counit k C t), antipodeMulLeft_mul k C t hx]
    · rw [antipodeMulLeft_comul_E, counit_E, smul_zero, mul_zero, map_zero, sub_self]
    · rw [antipodeMulLeft_comul_F, counit_F, smul_zero, mul_zero, map_zero, sub_self]
    · rw [antipodeMulLeft_comul_H, counit_H, smul_zero, mul_zero, map_zero, sub_self]
  have := LinearMap.congr_fun key x
  rwa [LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at this

/-- `m((a ⊗̂ b) w) = a m(w) S(b)` for the map `m : a ⊗̂ b ↦ a S(b)`. -/
theorem antipodeMulRight_tmul_mul (a b : UhB k C t)
    (w : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    antipodeMulRight k C t (Hadic.tmul k a b * w) =
      a * antipodeMulRight k C t w * antipode k C t b := by
  have h : antipodeMulRight k C t ∘ₗ LinearMap.mulLeft k⟦X⟧ (Hadic.tmul k a b) =
      LinearMap.mulLeft k⟦X⟧ a ∘ₗ LinearMap.mulRight k⟦X⟧ (antipode k C t b) ∘ₗ
        antipodeMulRight k C t :=
    Hadic.completedTensor_linearMap_ext k fun p q => by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        Hadic.tmul_mul_tmul, antipodeMulRight_tmul, antipode_mul, mul_assoc]
  have e := LinearMap.congr_fun h w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply] at e
  rw [e, mul_assoc]

/-- If `m(w)` is the scalar `r`, then `m(z w) = r • m(z)` for the map `m : a ⊗̂ b ↦ a S(b)`. -/
theorem antipodeMulRight_mul {w : Hadic.completedTensor k (UhB k C t) (UhB k C t)} {r : k⟦X⟧}
    (hw : antipodeMulRight k C t w = algebraMap k⟦X⟧ (UhB k C t) r)
    (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    antipodeMulRight k C t (z * w) = r • antipodeMulRight k C t z := by
  have h : antipodeMulRight k C t ∘ₗ LinearMap.mulRight k⟦X⟧ w = r • antipodeMulRight k C t :=
    Hadic.completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, LinearMap.mulRight_apply, antipodeMulRight_tmul_mul, hw,
        LinearMap.smul_apply, antipodeMulRight_tmul, ← Algebra.commutes, ← Algebra.smul_def,
        smul_mul_assoc]
  exact LinearMap.congr_fun h z

/-- The antipode axiom `m ∘ (id ⊗̂ S) ∘ Δ = η ∘ ε`. -/
theorem antipodeMulRight_comul (x : UhB k C t) :
    antipodeMulRight k C t (comul k C t x) = algebraMap k⟦X⟧ (UhB k C t) (counit k C t x) := by
  have key : antipodeMulRight k C t ∘ₗ (comul k C t).toLinearMap -
      Algebra.linearMap k⟦X⟧ (UhB k C t) ∘ₗ (counit k C t).toLinearMap = 0 := by
    refine linearMap_eq_zero_of_mul_left _ ?_ (fun x i hx => ?_) (fun x i hx => ?_)
      fun x i hx => ?_
    · rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one (comul k C t),
        map_one (counit k C t), ← Hadic.tmul_one_one, antipodeMulRight_tmul, antipode_one,
        mul_one, Algebra.linearMap_apply, map_one, sub_self]
    all_goals
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply,
        sub_eq_zero] at hx
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply,
        map_mul (comul k C t), map_mul (counit k C t), antipodeMulRight_mul k C t hx]
    · rw [antipodeMulRight_comul_E, counit_E, smul_zero, zero_mul, map_zero, sub_self]
    · rw [antipodeMulRight_comul_F, counit_F, smul_zero, zero_mul, map_zero, sub_self]
    · rw [antipodeMulRight_comul_H, counit_H, smul_zero, zero_mul, map_zero, sub_self]
  have := LinearMap.congr_fun key x
  rwa [LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at this

end AntipodeAxiom

section Unique

/-- The coproduct is the only algebra map with its values on the generators. -/
theorem eq_comul (φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (hE : ∀ i, φ (E k C t i) =
      Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : UhB k C t) (E k C t i))
    (hF : ∀ i, φ (F k C t i) =
      Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
        Hadic.tmul k 1 (F k C t i))
    (hH : ∀ i, φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) :
    φ = comul k C t :=
  hom_ext (fun i => by rw [hE, comul_E]) (fun i => by rw [hF, comul_F])
    fun i => by rw [hH, comul_H]

/-- The antipode is the only linear map that sends `1` to `1`, reverses products and has its
values on the generators. -/
theorem eq_antipode (S : UhB k C t →ₗ[k⟦X⟧] UhB k C t) (h1 : S 1 = 1)
    (hmul : ∀ x y, S (x * y) = S y * S x)
    (hE : ∀ i, S (E k C t i) = -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i))
    (hF : ∀ i, S (F k C t i) = -(F k C t i * (K k C t i : UhB k C t)))
    (hH : ∀ i, S (H k C t i) = -H k C t i) : S = antipode k C t := by
  let φ : UhB k C t →ₐ[k⟦X⟧] (UhB k C t)ᵐᵒᵖ :=
    AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv k⟦X⟧).toLinearMap ∘ₗ S)
      (by simp [h1]) (fun x y => by simp [hmul])
  have hφ : φ = antipodeHom k C t := by
    refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
    · change MulOpposite.op (S (E k C t i)) = _
      rw [hE, ← antipode_E, antipode_apply, MulOpposite.op_unop]
    · change MulOpposite.op (S (F k C t i)) = _
      rw [hF, ← antipode_F, antipode_apply, MulOpposite.op_unop]
    · change MulOpposite.op (S (H k C t i)) = _
      rw [hH, ← antipode_H, antipode_apply, MulOpposite.op_unop]
  ext x
  have := congrArg MulOpposite.unop (AlgHom.congr_fun hφ x)
  rw [← antipode_apply] at this
  exact this

/-- `ε ∘ S = ε`. -/
theorem counit_antipode (x : UhB k C t) : counit k C t (antipode k C t x) = counit k C t x := by
  let φ : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧ :=
    AlgHom.ofLinearMap ((counit k C t).toLinearMap ∘ₗ antipode k C t)
      (by simp [antipode_one]) (fun x y => by simp [antipode_mul, mul_comm])
  exact AlgHom.congr_fun (eq_counit k C t φ) x

end Unique

section AntipodeInverse

/-- The elements `-E_i K_i⁻¹`, `-K_i F_i`, `-H_i` satisfy the defining relations of `U_h(𝔤)` in
the opposite algebra. -/
theorem antipodeInv_relations :
    ∀ r ∈ relators k t C,
      preEval k
        (fun i => MulOpposite.op (-(E k C t i * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))))
        (fun i => MulOpposite.op (-((K k C t i : UhB k C t) * F k C t i)))
        (fun i => MulOpposite.op (-H k C t i)) r = 0 :=
  preEval_eq_zero_of_antipode (fun i => (q k t ^ C.d i) ^ C.cartan i i) _ _ _
    (fun i => by
      rw [K_inv_mul_E, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one, one_smul])
    (fun i => by rw [K_mul_F, zpow_neg]) (fun _ => rfl)

/-- The inverse of the antipode of `U_h(𝔤)`: the `k⟦X⟧`-linear map that reverses products and
sends `E_i`, `F_i`, `H_i` to `-E_i K_i⁻¹`, `-K_i F_i`, `-H_i`. -/
noncomputable def antipodeInv : UhB k C t →ₗ[k⟦X⟧] UhB k C t :=
  (MulOpposite.opLinearEquiv k⟦X⟧).symm.toLinearMap ∘ₗ
    (lift k C t _ _ _ (antipodeInv_relations k C t)).toLinearMap

theorem antipodeInv_apply (x : UhB k C t) :
    antipodeInv k C t x =
      MulOpposite.unop (lift k C t _ _ _ (antipodeInv_relations k C t) x) :=
  rfl

theorem antipodeInv_one : antipodeInv k C t 1 = 1 := by
  rw [antipodeInv_apply, map_one, MulOpposite.unop_one]

theorem antipodeInv_mul (x y : UhB k C t) :
    antipodeInv k C t (x * y) = antipodeInv k C t y * antipodeInv k C t x := by
  rw [antipodeInv_apply, map_mul, MulOpposite.unop_mul, ← antipodeInv_apply,
    ← antipodeInv_apply]

theorem antipodeInv_E (i : I) : antipodeInv k C t (E k C t i) =
    -(E k C t i * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
  rw [antipodeInv_apply, lift_E]
  rfl

theorem antipodeInv_F (i : I) : antipodeInv k C t (F k C t i) =
    -((K k C t i : UhB k C t) * F k C t i) := by
  rw [antipodeInv_apply, lift_F]
  rfl

theorem antipodeInv_H (i : I) : antipodeInv k C t (H k C t i) = -H k C t i := by
  rw [antipodeInv_apply, lift_H]
  rfl

theorem antipodeInv_K (i : I) : antipodeInv k C t (K k C t i : UhB k C t) =
    (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have h : lift k C t _ _ _ (antipodeInv_relations k C t) (H k C t i) =
      MulOpposite.op (-H k C t i) := by
    rw [lift_H]
  rw [antipodeInv_apply, K_eq_cartanEval, map_cartanEval, h, cartanEval_op, MulOpposite.unop_op,
    cartanEval_neg_exp, K_inv_eq_cartanEval]

theorem antipodeInv_K_inv (i : I) :
    antipodeInv k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = (K k C t i : UhB k C t) := by
  have h : antipodeInv k C t (K k C t i : UhB k C t) *
      antipodeInv k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = 1 := by
    rw [← antipodeInv_mul, Units.inv_mul, antipodeInv_one]
  rw [antipodeInv_K] at h
  calc antipodeInv k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
      = (K k C t i : UhB k C t) * ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
          antipodeInv k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
    _ = (K k C t i : UhB k C t) := by rw [h, mul_one]

/-- `S⁻¹ ∘ S = id`. -/
theorem antipodeInv_antipode (x : UhB k C t) : antipodeInv k C t (antipode k C t x) = x := by
  let φ : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
    AlgHom.ofLinearMap (antipodeInv k C t ∘ₗ antipode k C t)
      (by simp [antipode_one, antipodeInv_one])
      (fun x y => by simp [antipode_mul, antipodeInv_mul])
  have hφ : φ = AlgHom.id k⟦X⟧ (UhB k C t) := by
    refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
    · change antipodeInv k C t (antipode k C t (E k C t i)) = E k C t i
      rw [antipode_E, map_neg, antipodeInv_mul, antipodeInv_E, antipodeInv_K_inv, neg_mul,
        neg_neg, mul_assoc, Units.inv_mul, mul_one]
    · change antipodeInv k C t (antipode k C t (F k C t i)) = F k C t i
      rw [antipode_F, map_neg, antipodeInv_mul, antipodeInv_F, antipodeInv_K, mul_neg,
        neg_neg, ← mul_assoc, Units.inv_mul, one_mul]
    · change antipodeInv k C t (antipode k C t (H k C t i)) = H k C t i
      rw [antipode_H, map_neg, antipodeInv_H, neg_neg]
  exact AlgHom.congr_fun hφ x

/-- `S ∘ S⁻¹ = id`. -/
theorem antipode_antipodeInv (x : UhB k C t) : antipode k C t (antipodeInv k C t x) = x := by
  let φ : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
    AlgHom.ofLinearMap (antipode k C t ∘ₗ antipodeInv k C t)
      (by simp [antipode_one, antipodeInv_one])
      (fun x y => by simp [antipode_mul, antipodeInv_mul])
  have hφ : φ = AlgHom.id k⟦X⟧ (UhB k C t) := by
    refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
    · change antipode k C t (antipodeInv k C t (E k C t i)) = E k C t i
      rw [antipodeInv_E, map_neg, antipode_mul, antipode_E, antipode_K_inv, mul_neg,
        neg_neg, ← mul_assoc, Units.mul_inv, one_mul]
    · change antipode k C t (antipodeInv k C t (F k C t i)) = F k C t i
      rw [antipodeInv_F, map_neg, antipode_mul, antipode_F, antipode_K, neg_mul,
        neg_neg, mul_assoc, Units.mul_inv, mul_one]
    · change antipode k C t (antipodeInv k C t (H k C t i)) = H k C t i
      rw [antipodeInv_H, map_neg, antipode_H, neg_neg]
  exact AlgHom.congr_fun hφ x

/-- The antipode is bijective. -/
theorem antipode_bijective : Function.Bijective (antipode k C t) :=
  ⟨Function.LeftInverse.injective (antipodeInv_antipode k C t),
    Function.RightInverse.surjective (antipode_antipodeInv k C t)⟩

/-- The square of the antipode is conjugation by every invertible element `g` that satisfies
`g E_i = q_i² E_i g`, `g F_i = q_i⁻² F_i g` and commutes with the `H_i`. -/
theorem antipode_antipode_eq_conj (g : (UhB k C t)ˣ)
    (hE : ∀ i, (g : UhB k C t) * E k C t i =
      (((q k t ^ C.d i) ^ (2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • (E k C t i * g))
    (hF : ∀ i, (g : UhB k C t) * F k C t i =
      (((q k t ^ C.d i) ^ (-2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t i * g))
    (hH : ∀ i, (g : UhB k C t) * H k C t i = H k C t i * g) (x : UhB k C t) :
    antipode k C t (antipode k C t x) = ((g⁻¹ : (UhB k C t)ˣ) : UhB k C t) * x * g := by
  let φ : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
    AlgHom.ofLinearMap (antipode k C t ∘ₗ antipode k C t)
      (by simp [antipode_one])
      (fun x y => by simp [antipode_mul])
  let ψ : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
    AlgHom.ofLinearMap (LinearMap.mulLeft k⟦X⟧ ((g⁻¹ : (UhB k C t)ˣ) : UhB k C t) ∘ₗ
        LinearMap.mulRight k⟦X⟧ (g : UhB k C t))
      (by simp)
      (fun x y => by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, mul_assoc]
        rw [Units.mul_inv_cancel_left])
  have hφψ : φ = ψ := by
    refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
    · change antipode k C t (antipode k C t (E k C t i)) =
        ((g⁻¹ : (UhB k C t)ˣ) : UhB k C t) * (E k C t i * g)
      have h1 : E k C t i * (g : UhB k C t) =
          (((q k t ^ C.d i) ^ (-2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • ((g : UhB k C t) * E k C t i) := by
        rw [hE, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, one_smul]
      rw [antipode_antipode_E, K_inv_mul_E, C.cartan_diag, smul_mul_assoc, mul_assoc,
        Units.inv_mul, mul_one, h1, mul_smul_comm, Units.inv_mul_cancel_left]
    · change antipode k C t (antipode k C t (F k C t i)) =
        ((g⁻¹ : (UhB k C t)ˣ) : UhB k C t) * (F k C t i * g)
      have h1 : F k C t i * (g : UhB k C t) =
          (((q k t ^ C.d i) ^ (2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • ((g : UhB k C t) * F k C t i) := by
        rw [hF, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, one_smul]
      rw [antipode_antipode_F, K_inv_mul_F, C.cartan_diag, smul_mul_assoc, mul_assoc,
        Units.inv_mul, mul_one, h1, mul_smul_comm, Units.inv_mul_cancel_left]
    · change antipode k C t (antipode k C t (H k C t i)) =
        ((g⁻¹ : (UhB k C t)ˣ) : UhB k C t) * (H k C t i * g)
      rw [antipode_antipode_H, ← hH, ← mul_assoc, Units.inv_mul, one_mul]
  have := AlgHom.congr_fun hφψ x
  change antipode k C t (antipode k C t x) = ((g⁻¹ : (UhB k C t)ˣ) : UhB k C t) * (x * g) at this
  rw [this, mul_assoc]

end AntipodeInverse

section RankOne

/-- In `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` the elements `E` and `K⁻¹ E K` differ. -/
theorem K_inv_mul_E_mul_K_ne :
    (((K ℚ (CartanDatum.typeA 1) 1 0)⁻¹ : (UhB ℚ (CartanDatum.typeA 1) 1)ˣ) :
        UhB ℚ (CartanDatum.typeA 1) 1) * E ℚ (CartanDatum.typeA 1) 1 0 *
      (K ℚ (CartanDatum.typeA 1) 1 0 : UhB ℚ (CartanDatum.typeA 1) 1) ≠
      E ℚ (CartanDatum.typeA 1) 1 0 := by
  intro h0
  have h1 := congrArg (rankOneRep ℚ (CartanDatum.typeA 1) 1) h0
  rw [map_mul, map_mul, rankOneRep_E,
    map_K_of_map_H ℚ (CartanDatum.typeA 1) 1 _ 0 (rankOneRep_H ℚ (CartanDatum.typeA 1) 1 0),
    map_K_inv_of_map_H ℚ (CartanDatum.typeA 1) 1 _ 0 (rankOneRep_H ℚ (CartanDatum.typeA 1) 1 0)]
    at h1
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one, ← q_neg_eq] at h1
  have h2 := congrArg (coeff 1) (congrFun (congrFun h1 0) 1)
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, q_coeff_zero, q_coeff_one] at h2

/-- The antipode of `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` is not an involution. -/
theorem antipode_antipode_E_ne :
    antipode ℚ (CartanDatum.typeA 1) 1
        (antipode ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0)) ≠
      E ℚ (CartanDatum.typeA 1) 1 0 := by
  rw [antipode_antipode_E]
  exact K_inv_mul_E_mul_K_ne

/-- The coproduct of `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` is not cocommutative. -/
theorem completedTensorComm_comul_E_ne :
    Hadic.completedTensorComm ℚ _ _
        (comul ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0)) ≠
      comul ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0) := by
  intro h
  have h1 := congrArg (antipodeMulLeft ℚ (CartanDatum.typeA 1) 1) h
  rw [antipodeMulLeft_comul_E, comul_E, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, map_add, antipodeMulLeft_tmul, antipodeMulLeft_tmul,
    antipode_one, one_mul, antipode_E, neg_mul, add_neg_eq_zero] at h1
  exact K_inv_mul_E_mul_K_ne h1.symm

end RankOne

end UhB

end QuantumGroup
