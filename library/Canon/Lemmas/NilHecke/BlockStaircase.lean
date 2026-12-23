import Mathlib.LinearAlgebra.Contraction
import Canon.Lemmas.NilHecke.Staircase
import Canon.Lemmas.NilHecke.OperatorDegree

/-!
# Endomorphisms of staircase spans inside nilHecke algebras

The endomorphisms of the span `U` of the staircase monomials map into the presented nilHecke
algebra (`NilHeckeAlgebra.exists_staircase_algHom`), compatibly with the derivation `x ↦ x²` and
with degrees, and matrix units in two algebras give matrix units in their tensor product
(`PComplex.exists_endTensor_algHom`).
-/

noncomputable section

open MvPolynomial TensorProduct

/-- For finite free modules, two algebra maps out of the endomorphisms of the factors give one out
of the endomorphisms of the tensor product; it intertwines derivations if they do. -/
theorem PComplex.exists_endTensor_algHom {R M N A B : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] [AddCommGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R N] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (Φ : Module.End R M →ₐ[R] A) (Φ' : Module.End R N →ₐ[R] B) :
    ∃ Ψ : Module.End R (M ⊗[R] N) →ₐ[R] A ⊗[R] B,
      (∀ φ ψ, Ψ (TensorProduct.map φ ψ) = Φ φ ⊗ₜ Φ' ψ) ∧
      ∀ (e : Module.End R M) (e' : Module.End R N) (DA : A →ₗ[R] A) (DB : B →ₗ[R] B),
        (∀ φ, DA (Φ φ) = Φ (e * φ - φ * e)) → (∀ ψ, DB (Φ' ψ) = Φ' (e' * ψ - ψ * e')) →
        ∀ χ, (TensorProduct.map DA LinearMap.id + TensorProduct.map LinearMap.id DB :
            Module.End R (A ⊗[R] B)) (Ψ χ) =
          Ψ ((TensorProduct.map e LinearMap.id + TensorProduct.map LinearMap.id e' :
              Module.End R (M ⊗[R] N)) * χ -
            χ * (TensorProduct.map e LinearMap.id + TensorProduct.map LinearMap.id e' :
              Module.End R (M ⊗[R] N))) := by
  let E := AlgEquiv.ofBijective (Module.endTensorEndAlgHom (R := R) (S := R) (A := R)
    (M := M) (N := N)) (by
      convert (homTensorHomEquiv R M N M N).bijective using 1
      refine funext fun t => ?_
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        rw [Module.endTensorEndAlgHom_apply, homTensorHomEquiv_apply]
        exact TensorProduct.ext' fun _ _ => rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb])
  obtain ⟨Ψ, hΨE⟩ : ∃ Ψ : Module.End R (M ⊗[R] N) →ₐ[R] A ⊗[R] B,
      ∀ t, Ψ (E t) = Algebra.TensorProduct.map Φ Φ' t :=
    ⟨(Algebra.TensorProduct.map Φ Φ').comp E.symm.toAlgHom, fun t => by simp⟩
  have hE (φ : Module.End R M) (ψ : Module.End R N) : E (φ ⊗ₜ ψ) = TensorProduct.map φ ψ :=
    TensorProduct.ext' fun _ _ => rfl
  have hΨ (φ : Module.End R M) (ψ : Module.End R N) :
      Ψ (TensorProduct.map φ ψ) = Φ φ ⊗ₜ Φ' ψ := by
    rw [← hE, hΨE, Algebra.TensorProduct.map_tmul]
  refine ⟨Ψ, hΨ, fun e e' DA DB hA hB χ => ?_⟩
  obtain ⟨t, rfl⟩ := E.surjective χ
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ ψ =>
    simp only [hE, add_mul, mul_add, ← TensorProduct.map_mul, ← Module.End.one_eq_id, one_mul,
      mul_one, map_sub, map_add, hΨ, LinearMap.add_apply, TensorProduct.map_tmul, hA, hB,
      Module.End.one_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  | add s t hs ht =>
    simp only [map_add, mul_add, add_mul, map_sub] at hs ht ⊢
    rw [hs, ht]
    abel

namespace NilHeckeAlgebra

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
  {D : Derivation R (MvPolynomial (Fin (n + 1)) R) (MvPolynomial (Fin (n + 1)) R)}
  (hD : ∀ i, D (MvPolynomial.X i) = MvPolynomial.X i ^ 2)
  {DA : NilHeckeAlgebra R n →ₗ[R] NilHeckeAlgebra R n}
  (hA : ∀ a b, DA (a * b) = DA a * b + a * DA b) (hAx : ∀ i, DA (x R i) = x R i ^ 2)
  (hAu : ∀ j, DA (u R j) = -(x R j.castSucc * u R j) - u R j * x R j.succ)

include hD hA hAx hAu in
/-- The derivation is the commutator with the staircase differential on polynomials. -/
theorem commutator_staircaseDifferential_polynomialRep (a : NilHeckeAlgebra R n) :
    staircaseDifferential D * polynomialRep R n a - polynomialRep R n a * staircaseDifferential D =
      polynomialRep R n (DA a) := by
  refine Algebra.map_derivation_eq_of_adjoin_eq_top (adjoin_range_x_union_range_u R n) hA
    (DB := LinearMap.mulLeft R (staircaseDifferential D) -
      LinearMap.mulRight R (staircaseDifferential D))
    (fun a b => commutator_mul_leibniz _ a b) (polynomialRep R n) ?_ a
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · refine LinearMap.ext fun P => ?_
    simp only [hAx, pow_two, map_mul, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Module.End.mul_apply, staircaseDifferential, LinearMap.add_apply,
      Derivation.coeFn_coe, polynomialRep_x_apply]
    rw [← mul_assoc (MvPolynomial.X i), ← pow_two]
    exact twisted_commutator_X hD _ P i
  · let g : MvPolynomial (Fin (n + 1)) R :=
      ∑ k : Fin (n + 1), ((k : ℕ) - n : R) • MvPolynomial.X k
    have hg : g - rename (Equiv.swap j.castSucc j.succ) g =
        -(MvPolynomial.X j.castSucc - MvPolynomial.X j.succ) := by
      classical
      simp only [g, map_sum, map_smul, rename_X]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_add j.castSucc j.succ (Fin.castSucc_lt_succ).ne]
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.val_castSucc, Fin.val_succ,
          Nat.cast_succ]
        module
      · intro c _ hc
        rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2, sub_self]
      · simp
      · simp
    refine LinearMap.ext fun P => ?_
    have h := twisted_commutator_dividedDifference hD (Fin.castSucc_lt_succ).ne hg
      (f := divDiff R j) (sub_mul_divDiff R j) P
    simpa only [hAu, map_sub, map_neg, map_mul, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Module.End.mul_apply,
      staircaseDifferential, LinearMap.add_apply, Derivation.coeFn_coe, polynomialRep_u_eq_divDiff,
      polynomialRep_x_apply] using h

include hA hAx hAu in
/-- The endomorphisms of the span of the staircase monomials map into the nilHecke algebra,
compatibly with the derivation and with degrees. -/
theorem exists_staircase_algHom :
    ∃ Φ : Module.End R (restrictSupport R (staircase n)) →ₐ[R] NilHeckeAlgebra R n,
      (∀ φ, polynomialRep R n (Φ φ) = staircaseExtension R n φ) ∧ Function.Injective Φ ∧
      (∀ φ, DA (Φ φ) =
        Φ ((staircaseDifferential D).restrict (fun _ => staircaseDifferential_mem hD) * φ -
          φ * (staircaseDifferential D).restrict (fun _ => staircaseDifferential_mem hD))) ∧
      ∀ (d : ℤ) φ, (∀ (m : Fin (n + 1) →₀ ℕ) (hm : m ∈ staircase n),
        IsWeightedHomogeneous (fun _ : Fin (n + 1) => (2 : ℤ))
          (φ ⟨monomial m 1, (monomial_mem_restrictSupport (R := R)).mpr (Or.inl hm)⟩ :
            MvPolynomial (Fin (n + 1)) R)
          (Finsupp.weight (fun _ : Fin (n + 1) => (2 : ℤ)) m + d)) →
        Φ φ ∈ (NilAffineHecke.gradedPart R n d).map
          (RingQuot.mkAlgHom R (Rel R n)).toLinearMap := by
  let e := AlgEquiv.ofInjective (polynomialRep R n) (polynomialRep_injective R n)
  let Φ := e.symm.toAlgHom.comp ((staircaseExtension R n).codRestrict (polynomialRep R n).range
    fun φ => by rw [MvPolynomial.range_polynomialRep]; exact staircaseExtension_mem n φ)
  have hΦ : ∀ φ, polynomialRep R n (Φ φ) = staircaseExtension R n φ := fun φ =>
    congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨Φ, hΦ, fun φ ψ h => staircaseExtension_injective n (by rw [← hΦ, ← hΦ, h]),
    fun φ => polynomialRep_injective R n ?_, fun d φ hφ => (mem_gradedPart_iff R n d _).mpr ?_⟩
  · rw [← commutator_staircaseDifferential_polynomialRep hD hA hAx hAu, hΦ, hΦ,
      commutator_staircaseExtension hD]
  · intro e' P hP
    rw [hΦ]
    exact staircaseExtension_isWeightedHomogeneous n 2 d φ hφ hP

end NilHeckeAlgebra
