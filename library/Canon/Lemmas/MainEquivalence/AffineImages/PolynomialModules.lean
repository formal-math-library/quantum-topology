import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Canon.Lemmas.MainEquivalence.AffineImages.PolynomialOperators
import Canon.Lemmas.MainEquivalence.AffineImages.WeylExtension

/-!
# Inverse images of injective modules to a line

Let `J` be an injective module over the differential operators of a smooth algebra `R`.  Its inverse
image to the line `R[X]`, the polynomials with coefficients in `J`, has injective dimension at most
one over the differential operators of `R[X]`.

## Main results

* `DerivedGeometry.hasInjectiveDimensionLT_two_inverseImage`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct Polynomial DerivedGeometry.SmoothCrystals

namespace DerivedGeometry

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

section Functional

variable {S : Type u} [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- Additive maps on the inverse image are determined by pure tensors. -/
theorem inverseImage_addHom_ext {M : ModuleCat.{u} (differentialOperators k R)} {N : Type*}
    [AddCommGroup N] {f g : (inverseImage k R S).obj M →+ N}
    (h : ∀ (s : S) (m : M), f (show (inverseImage k R S).obj M from s ⊗ₜ[R] m) =
      g (show (inverseImage k R S).obj M from s ⊗ₜ[R] m)) : f = g := by
  have key (y : S ⊗[R] M) : f (show (inverseImage k R S).obj M from y) =
      g (show (inverseImage k R S).obj M from y) := by
    induction y using TensorProduct.induction_on with
    | zero => exact (map_zero f).trans (map_zero g).symm
    | add y z hy hz => exact (map_add f _ _).trans ((congrArg₂ _ hy hz).trans (map_add g _ _).symm)
    | tmul s m => exact h s m
  exact AddMonoidHom.ext fun x => key (toTensor M x)

/-- The value of a linear functional of `S` on the inverse image of a module. -/
def inverseImageValue (ℓ : S →ₗ[R] R) (M : ModuleCat.{u} (differentialOperators k R)) :
    (inverseImage k R S).obj M →+ M :=
  ((TensorProduct.lid R M).toLinearMap ∘ₗ ℓ.rTensor M).toAddMonoidHom.comp (toTensor M)

/-- The value of a functional on the translate of a pure tensor by an operator. -/
theorem inverseImageValue_smul_tmul (ℓ : S →ₗ[R] R)
    (M : ModuleCat.{u} (differentialOperators k R)) {θ : differentialOperators k S} {s : S}
    {T : differentialOperators k R} (hT : ∀ r, T.1 r = ℓ (θ.1 (r • s))) (m : M) :
    inverseImageValue ℓ M (θ • (show (inverseImage k R S).obj M from s ⊗ₜ[R] m)) = T • m := by
  have key (y : S ⊗[R] operators k R R) : ∃ T : differentialOperators k R,
      (∀ r, T.1 r = ℓ (contract k R S y r)) ∧
        TensorProduct.lid R M (ℓ.rTensor M (LinearMap.lTensor S (actionMap M (mulOperator_smul M) m)
          y)) = T • m := by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, fun r => by simp, by simp⟩
    | add y z hy hz =>
      obtain ⟨T, hT, hT'⟩ := hy
      obtain ⟨U, hU, hU'⟩ := hz
      refine ⟨T + U, fun r => ?_, ?_⟩
      · rw [map_add, LinearMap.add_apply, map_add, ← hT, ← hU]
        rfl
      · rw [map_add, map_add, map_add, hT', hU', add_smul]
    | tmul s Q =>
      refine ⟨mulOperator (ℓ s) * toDifferentialOperator k R Q, fun r => ?_, ?_⟩
      · rw [contractOn_tmul, map_smul, smul_eq_mul, mul_comm]
        rfl
      · rw [mul_smul, mulOperator_smul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul]
        rfl
  obtain ⟨T', hT', h⟩ := key (postcompose k R S θ (s ⊗ₜ[R] oneOperator k R))
  have e : T' = T := Subtype.ext (LinearMap.ext fun r => by
    rw [hT', hT, contract_postcompose, contractOn_tmul]
    rfl)
  exact h.trans (congrArg (· • m) e)

end Functional

/-- The coefficients of an element of the inverse image to the line. -/
abbrev coefficientValue (n : ℕ) (M : ModuleCat.{u} (differentialOperators k R)) :
    (inverseImage k R R[X]).obj M →+ M :=
  inverseImageValue (lcoeff R n) M

variable (M : ModuleCat.{u} (differentialOperators k R))

/-- Elements of the inverse image to the line are sequences that are zero from some point on. -/
theorem exists_finsupp_coefficientValue :
    ∃ E : (inverseImage k R R[X]).obj M ≃ (ℕ →₀ M), ∀ x n, E x n = coefficientValue n M x := by
  refine ⟨(TensorProduct.equivFinsuppOfBasisLeft (N := M) (basisMonomials R)).toEquiv,
    fun x n => ?_⟩
  refine (TensorProduct.equivFinsuppOfBasisLeft_apply (N := M) (basisMonomials R) (toTensor M x)
    n).trans ?_
  have h : (basisMonomials R).coord n = lcoeff R n := rfl
  rw [h]
  rfl

/-- Operators on the coefficients act on the coefficients. -/
theorem coefficientValue_coefficientOperator (P : differentialOperators k R) (n : ℕ)
    (x : (inverseImage k R R[X]).obj M) :
    coefficientValue n M (coefficientOperator k R P • x) = P • coefficientValue n M x := by
  refine DFunLike.congr_fun (f := (coefficientValue n M).comp (DistribSMul.toAddMonoidHom _
    (coefficientOperator k R P))) (g := (DistribSMul.toAddMonoidHom M P).comp
      (coefficientValue n M)) (inverseImage_addHom_ext fun s m => ?_) x
  refine (inverseImageValue_smul_tmul (lcoeff R n) M (T := P * mulOperator (s.coeff n))
    (fun r => ?_) m).trans (mul_smul _ _ _)
  simp [mul_comm]

/-- Multiples of the variable have no constant coefficient. -/
theorem coefficientValue_zero_mulOperator_X (x : (inverseImage k R R[X]).obj M) :
    coefficientValue 0 M ((mulOperator X : differentialOperators k R[X]) • x) = 0 := by
  refine DFunLike.congr_fun (f := (coefficientValue 0 M).comp (DistribSMul.toAddMonoidHom _
    (mulOperator X : differentialOperators k R[X]))) (g := 0)
      (inverseImage_addHom_ext fun s m => ?_) x
  refine (inverseImageValue_smul_tmul (lcoeff R 0) M (T := 0) (fun r => ?_) m).trans (zero_smul _ m)
  simp

/-- The derivative shifts the coefficients. -/
theorem coefficientValue_derivativeOperator (n : ℕ) (x : (inverseImage k R R[X]).obj M) :
    coefficientValue n M (derivativeOperator k R • x) = (n + 1) • coefficientValue (n + 1) M x := by
  refine DFunLike.congr_fun (f := (coefficientValue n M).comp (DistribSMul.toAddMonoidHom _
    (derivativeOperator k R))) (g := (n + 1) • coefficientValue (n + 1) M)
      (inverseImage_addHom_ext fun s m => ?_) x
  refine (inverseImageValue_smul_tmul (lcoeff R n) M (T := (n + 1) • mulOperator (s.coeff (n + 1)))
    (fun r => ?_) m).trans (smul_assoc _ _ _)
  simp only [derivativeOperator_apply, lcoeff_apply, coeff_derivative, coeff_smul, smul_eq_mul]
  change (n + 1) • (s.coeff (n + 1) * r) = _
  rw [nsmul_eq_mul, Nat.cast_succ]
  ring

/-- Iterated derivatives shift the coefficients. -/
theorem coefficientValue_derivativeOperator_pow (n m : ℕ) (x : (inverseImage k R R[X]).obj M) :
    m.factorial • coefficientValue m M (derivativeOperator k R ^ n • x) =
      (m + n).factorial • coefficientValue (m + n) M x := by
  induction n generalizing x with
  | zero => rw [pow_zero, one_smul, add_zero]
  | succ n ih =>
    rw [pow_succ, mul_smul, ih, coefficientValue_derivativeOperator, smul_smul, mul_comm,
      ← Nat.factorial_succ]
    rfl

/-- **Inverse images of injective modules to a line** have injective dimension at most one. -/
theorem hasInjectiveDimensionLT_two_inverseImage [CharZero k] [Algebra.Smooth k R]
    [IsNoetherianRing (differentialOperators k R)] [Injective M] :
    HasInjectiveDimensionLT ((inverseImage k R R[X]).obj M) 2 := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  let : Algebra ℚ (differentialOperators k R) := Algebra.compHom _ (algebraMap ℚ k)
  have : IsAddTorsionFree (differentialOperators k R) :=
    IsAddTorsionFree.of_module_rat (differentialOperators k R)
  let : Module ℚ M := Module.compHom M (algebraMap ℚ (differentialOperators k R))
  have hM : IsAddTorsionFree M := IsAddTorsionFree.of_module_rat M
  obtain ⟨E, hE⟩ := exists_finsupp_coefficientValue M
  have hz {x : (inverseImage k R R[X]).obj M} (hx : ∀ n, coefficientValue n M x = 0) : x = 0 :=
    E.injective (Finsupp.ext fun n => by rw [hE, hE, hx, map_zero])
  have hd (n : ℕ) (x : (inverseImage k R R[X]).obj M) :
      coefficientValue 0 M (derivativeOperator k R ^ n • x) =
        n.factorial • coefficientValue n M x := by
    have h := coefficientValue_derivativeOperator_pow M n 0 x
    rwa [Nat.factorial_zero, one_smul, zero_add] at h
  have hJ : Module.Baer (differentialOperators k R) M :=
    Module.Baer.of_injective ((Module.injective_iff_injective_object _ M).2 inferInstance)
  refine @ModuleCat.hasInjectiveDimensionLT_two_of_weyl _ _ (differentialOperators k R).toRing
    (differentialOperators k R[X]).toRing (coefficientOperator k R).toRingHom
    (derivativeOperator k R) (mulOperator X) (fun P => (commute_derivativeOperator P).symm)
    (fun P => (commute_mulOperator_X P).symm) derivativeOperator_mul M _ _ _ _
    coefficientOperator_injective mem_of_coefficientOperator_mem hJ ((inverseImage k R R[X]).obj M)
    (coefficientValue 0 M) (fun P x => coefficientValue_coefficientOperator M P 0 x)
    (fun x => ?_) (fun x hx => hz fun n => ?_) fun n j hj => ?_
  · have hn (m : ℕ) (hm : (E x).support.sup id < m) : E x m = 0 :=
      Finsupp.notMem_support_iff.1 fun h => (Finset.le_sup (f := id) h).not_gt hm
    refine ⟨(E x).support.sup id + 1, hz fun m => ?_⟩
    have h := coefficientValue_derivativeOperator_pow M ((E x).support.sup id + 1) m x
    rw [← hE x, hn _ (by omega), smul_zero] at h
    exact hM.nsmul_right_injective m.factorial_ne_zero (h.trans (nsmul_zero _).symm)
  · exact hM.nsmul_right_injective n.factorial_ne_zero
      (((hd n x).symm.trans (hx n)).trans (nsmul_zero _).symm)
  · let g : ℕ →₀ M := Finsupp.onFinset (Finset.range n) (fun m => (m.factorial : ℚ)⁻¹ • j m)
      fun m hm => Finset.mem_range.2 (not_le.1 fun h => hm (by rw [hj m h, smul_zero]))
    refine ⟨E.symm g, fun m => ?_⟩
    rw [hd, ← hE, E.apply_symm_apply, Finsupp.onFinset_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero), one_smul]

end DerivedGeometry
