import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Inverse images over Laurent polynomials

The elements of the inverse image of a module over operators along `R → R[T;T⁻¹]` are Laurent
polynomials with coefficients in the module. The exponential of `T ψ`, for a function `ψ` of `R`,
adds `ψ` to the derivative with respect to `T`; the elements that this operator kills have
coefficients killed by powers of `ψ`.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.laurentCoefficients`: the coefficients.
* `DerivedGeometry.SmoothCrystals.exists_smul_eq_zero_of_horizontal`: horizontal elements.
-/

noncomputable section

universe u

open LaurentPolynomial TensorProduct

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  (M : ModuleCat.{u} (differentialOperators k R))

/-- **The coefficients** of the elements of an inverse image over Laurent polynomials. -/
def laurentCoefficients : R[T;T⁻¹] ⊗[R] M ≃ₗ[R] (ℤ →₀ M) :=
  (TensorProduct.congr (AddMonoidAlgebra.coeffLinearEquiv R) (LinearEquiv.refl R M)).trans
    (TensorProduct.finsuppScalarLeft R M ℤ)

variable {M}

omit [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
theorem laurentCoefficients_tmul (i : ℤ) (r : R) (v : M) :
    laurentCoefficients M (AddMonoidAlgebra.single i r ⊗ₜ[R] v) = Finsupp.single i (r • v) := by
  refine (TensorProduct.finsuppScalarLeft_apply_tmul _ _).trans ?_
  exact Finsupp.sum_single_index (by simp)

/-- Functions that do not involve the variable act on the coefficients. -/
theorem laurentCoefficients_mulOperator_smul (r : R) (y : inverseImageObj R[T;T⁻¹] M) :
    laurentCoefficients M (toTensor M
        ((mulOperator (algebraMap R R[T;T⁻¹] r) : differentialOperators k R[T;T⁻¹]) • y)) =
      r • laurentCoefficients M (toTensor M y) := by
  rw [toTensor_smul, inducedAction_mulOperator, algebraMap_smul, map_smul]

/-- The derivative with respect to the variable on coefficients. -/
theorem laurentCoefficients_smul {P : differentialOperators k R[T;T⁻¹]}
    (hP : ∀ (i : ℤ) (r : R), (P : Module.End k R[T;T⁻¹]) (.single i r) = .single (i - 1) (i • r))
    (y : inverseImageObj R[T;T⁻¹] M) (m : ℤ) :
    laurentCoefficients M (toTensor M (P • y)) m =
      (m + 1) • laurentCoefficients M (toTensor M y) (m + 1) := by
  rw [toTensor_smul]
  induction toTensor M y using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finsupp.zero_apply, smul_zero]
  | add y y' hy hy' => simp only [map_add, Finsupp.add_apply, smul_add, hy, hy']
  | tmul f v =>
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp only [zero_tmul, map_zero, Finsupp.zero_apply, smul_zero]
    | add f f' hf hf' => simp only [add_tmul, map_add, Finsupp.add_apply, smul_add, hf, hf']
    | single i r =>
      have h : postcompose k R R[T;T⁻¹] P
          ((AddMonoidAlgebra.single i r : R[T;T⁻¹]) ⊗ₜ[R] oneOperator k R) =
            (AddMonoidAlgebra.single (i - 1) (i • r) : R[T;T⁻¹]) ⊗ₜ[R] oneOperator k R :=
        transfer_ext fun s => by
          rw [contract_postcompose]
          change (P : Module.End k R[T;T⁻¹]) (s • .single i r) = s • .single (i - 1) (i • r)
          rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, hP, smul_comm]
      rw [inducedAction_tmul, h, LinearMap.lTensor_tmul, laurentCoefficients_tmul,
        laurentCoefficients_tmul, actionMap_apply,
        show toDifferentialOperator k R (oneOperator k R) = 1 from rfl, one_smul]
      by_cases hm : i = m + 1
      · subst hm
        rw [add_sub_cancel_right, Finsupp.single_eq_same, Finsupp.single_eq_same, smul_assoc]
      · rw [Finsupp.single_eq_of_ne' hm, smul_zero, Finsupp.single_eq_of_ne' fun h => hm (by omega)]

section Killed

variable {S : Submonoid R}

/-- An element is killed by a function of `S` if its coefficients are. -/
theorem exists_smul_eq_zero_of_coefficients (y : inverseImageObj R[T;T⁻¹] M)
    (h : ∀ m, ∃ s ∈ S, s • laurentCoefficients M (toTensor M y) m = 0) :
    ∃ s ∈ S,
      (mulOperator (algebraMap R R[T;T⁻¹] s) : differentialOperators k R[T;T⁻¹]) • y = 0 := by
  classical
  choose s hs hsy using h
  let F := (laurentCoefficients M (toTensor M y)).support
  refine ⟨∏ m ∈ F, s m, prod_mem fun m _ => hs m, ?_⟩
  have key : laurentCoefficients M (toTensor M ((mulOperator (algebraMap R R[T;T⁻¹]
      (∏ m ∈ F, s m)) : differentialOperators k R[T;T⁻¹]) • y)) = 0 := by
    rw [laurentCoefficients_mulOperator_smul]
    ext m
    rw [Finsupp.smul_apply, Finsupp.zero_apply]
    by_cases hm : m ∈ F
    · rw [← Finset.prod_erase_mul _ _ hm, mul_smul, hsy, smul_zero]
    · rw [Finsupp.notMem_support_iff.1 hm, smul_zero]
  exact (laurentCoefficients M).map_eq_zero_iff.1 key

/-- **Horizontal elements of the exponential** of `T ψ` have coefficients killed by powers of `ψ`:
so they are killed by functions of `S` if the elements killed by `ψ` are. -/
theorem exists_smul_eq_zero_of_horizontal {P : differentialOperators k R[T;T⁻¹]}
    (hP : ∀ (i : ℤ) (r : R), (P : Module.End k R[T;T⁻¹]) (.single i r) = .single (i - 1) (i • r))
    {ψ : R} (h : ∀ v : M, ψ • v = 0 → ∃ s ∈ S, s • v = 0) {y : inverseImageObj R[T;T⁻¹] M}
    (hy : (P + mulOperator (algebraMap R R[T;T⁻¹] ψ) : differentialOperators k R[T;T⁻¹]) • y = 0) :
    ∃ s ∈ S,
      (mulOperator (algebraMap R R[T;T⁻¹] s) : differentialOperators k R[T;T⁻¹]) • y = 0 := by
  let c := laurentCoefficients M (toTensor M y)
  have hc (m : ℤ) : (m + 1) • c (m + 1) + ψ • c m = 0 := by
    rw [add_smul] at hy
    have h := congrArg (fun x => laurentCoefficients M x m)
      ((map_add (toTensor M) _ _).symm.trans ((congrArg (toTensor M) hy).trans (map_zero _)))
    simp only [map_add, Finsupp.add_apply] at h
    rw [laurentCoefficients_smul hP, laurentCoefficients_mulOperator_smul, map_zero] at h
    exact h
  have hψ {v : M} (hv : ∃ s ∈ S, s • ψ • v = 0) : ∃ s ∈ S, s • v = 0 := by
    obtain ⟨s, hs, hsv⟩ := hv
    obtain ⟨t, ht, htv⟩ := h (s • v) (by rw [smul_comm, hsv])
    exact ⟨t * s, mul_mem ht hs, by rw [mul_smul, htv]⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ m, N < m → c m = 0 := by
    obtain ⟨N, hN⟩ := (Set.finite_coe_iff.1 (inferInstance : Finite c.support)).bddAbove
    exact ⟨N, fun m hm => Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt hm⟩
  have key (n : ℕ) : ∃ s ∈ S, s • c (N + 1 - n) = 0 := by
    induction n with
    | zero => exact ⟨1, one_mem S, by rw [hN _ (by simp), smul_zero]⟩
    | succ n ih =>
      obtain ⟨s, hs, hsc⟩ := ih
      refine hψ ⟨s, hs, ?_⟩
      have := hc (N + 1 - (n + 1 : ℕ))
      rw [show N + 1 - ((n + 1 : ℕ) : ℤ) + 1 = N + 1 - n by push_cast; ring] at this
      rw [← neg_eq_of_add_eq_zero_right this, smul_neg, smul_comm, hsc, smul_zero, neg_zero]
  refine exists_smul_eq_zero_of_coefficients y fun m => ?_
  rcases le_or_gt m (N + 1) with hm | hm
  · have := key (N + 1 - m).toNat
    rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at this
  · exact ⟨1, one_mem S, by rw [hN m (by omega), smul_zero]⟩

end Killed

end DerivedGeometry.SmoothCrystals

end
