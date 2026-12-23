import Canon.Other.Proofs.HopfAlgebra.AdInvariant
import Canon.Other.Proofs.HopfAlgebra.Ribbon
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Ribbon
import Mathlib.Tactic.Ring

/-!
# The universal quantum trace is cyclic up to the square of the antipode

In the coinvariants of the adjoint action `x y = y S²(x)`, and these relations give back all of
them; so a functional is ad-invariant exactly when `χ (x y) = χ (y S²(x))`. After multiplication by
the inverse of the balanced element the universal quantum trace is cyclic.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra Coalgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

theorem adjointValue_eq_sum (h x : H) :
    adjointValue (k := k) h x =
      ∑ i ∈ (ℛ k h).index, (ℛ k h).left i * x * antipode k ((ℛ k h).right i) := by
  conv_lhs => rw [adjointValue, ← (ℛ k h).eq]
  simp

/-- `x a` is the sum of `x' ▷ (a S²(x''))`. -/
theorem mul_eq_sum_adjointValue (a x : H) :
    ∑ i ∈ (ℛ k x).index,
        adjointValue (k := k) ((ℛ k x).left i) (a * antipode k (antipode k ((ℛ k x).right i))) =
      x * a := by
  let f : H ⊗[k] (H ⊗[k] H) →ₗ[k] H := LinearMap.mul' k H ∘ₗ
    TensorProduct.map (LinearMap.mulRight k a)
      (antipode k ∘ₗ LinearMap.mul' k H ∘ₗ (antipode k).lTensor H)
  have h1 : ∀ p q : H, adjointValue (k := k) p (a * antipode k (antipode k q)) =
      f (TensorProduct.assoc k H H H (comul p ⊗ₜ[k] q)) := fun p q => by
    rw [adjointValue]
    generalize comul (R := k) p = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [f, antipode_mul_antidistrib, mul_assoc]
    | add b c hb hc => simp only [map_add, TensorProduct.add_tmul, hb, hc]
  simp only [h1, ← map_sum]
  rw [show (∑ i ∈ (ℛ k x).index, comul (R := k) ((ℛ k x).left i) ⊗ₜ[k] (ℛ k x).right i) =
      (comul (R := k)).rTensor H (comul x) by rw [← (ℛ k x).eq]; simp,
    Coalgebra.coassoc_apply, ← (ℛ k x).eq]
  simp only [map_sum, LinearMap.lTensor_tmul, f, LinearMap.comp_apply, TensorProduct.map_tmul,
    mul_antipode_lTensor_comul_apply, LinearMap.mulRight_apply, LinearMap.mul'_apply]
  simp only [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, mul_smul_comm, mul_one]
  calc ∑ i ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).right i) • ((ℛ k x).left i * a)
      = (∑ i ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).right i) • (ℛ k x).left i) * a := by
        simp [Finset.sum_mul]
    _ = x * a := by
      congr 1
      have h := congr(TensorProduct.rid k H $(Coalgebra.sum_tmul_counit_eq (ℛ k x)))
      simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h

/-- In the coinvariants `x a = a S²(x)`. -/
theorem universalQuantumTrace_mul_comm (x a : H) :
    universalQuantumTrace k H (x * a) =
      universalQuantumTrace k H (a * antipode k (antipode k x)) := by
  classical
  have key : ∀ p y : H, universalQuantumTrace k H (adjointValue (k := k) p y) =
      counit (R := k) p • universalQuantumTrace k H y := fun p y => by
    rw [← sub_eq_zero, ← map_smul, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨(p, y), rfl⟩)
  rw [← mul_eq_sum_adjointValue (k := k) a x, map_sum]
  simp only [key, ← map_smul, ← map_sum, ← mul_smul_comm, ← Finset.mul_sum,
    Coalgebra.sum_counit_smul (ℛ k x)]

theorem IsAdInvariant.onCoinvariants_apply {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ) (x : H) :
    hχ.onCoinvariants (universalQuantumTrace k H x) = χ x := rfl

/-- An ad-invariant functional has `χ (x a) = χ (a S²(x))`. -/
theorem IsAdInvariant.mul_comm {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ) (x a : H) :
    χ (x * a) = χ (a * antipode k (antipode k x)) :=
  congrArg hχ.onCoinvariants (universalQuantumTrace_mul_comm x a)

/-- A functional with `χ (x a) = χ (a S²(x))` is ad-invariant. -/
theorem isAdInvariant_of_mul_comm {χ : H →ₗ[k] k}
    (hχ : ∀ x a, χ (x * a) = χ (a * antipode k (antipode k x))) : IsAdInvariant χ := fun h x => by
  classical
  rw [adjointValue_eq_sum h x, map_sum]
  simp only [mul_assoc, hχ ((ℛ k h).left _), ← antipode_mul_antidistrib, ← map_sum,
      ← Finset.mul_sum,
    sum_antipode_mul_eq_algebraMap_counit (ℛ k h)]
  simp [Algebra.algebraMap_eq_smul_one, antipode_one]

/-- A character is ad-invariant. -/
theorem isAdInvariant_algHom (χ : H →ₐ[k] k) : IsAdInvariant χ.toLinearMap := fun h x => by
  classical
  have e := congr(χ $(sum_mul_antipode_eq_algebraMap_counit (ℛ k h)))
  rw [adjointValue_eq_sum h x]
  simp only [map_sum, map_mul, AlgHom.toLinearMap_apply, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply] at e ⊢
  rw [← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Multiplied by the inverse of a pivotal element, here given as `S(g)`, the universal quantum
trace is cyclic. -/
theorem universalQuantumTrace_cyclic {g : H} (hg : IsPivotalElement k g) (a b : H) :
    universalQuantumTrace k H (antipode k g * (a * b)) =
      universalQuantumTrace k H (antipode k g * (b * a)) := by
  have hgS : g * antipode k g = 1 := hg.isGroupLikeElem.mul_antipode_cancel
  have hSg : antipode k g * g = 1 := hg.isGroupLikeElem.antipode_mul_cancel
  have h2 : antipode k (antipode k (antipode k g * a * g)) = a := by
    calc _ = antipode k (antipode k (antipode k g * a * g)) * g * antipode k g := by
          rw [mul_assoc _ g (antipode k g), hgS, mul_one]
      _ = g * antipode k g * a * (g * antipode k g) := by
          rw [← hg.mul_eq]; simp only [mul_assoc]
      _ = a := by rw [hgS, one_mul, mul_one]
  have h1 : antipode k g * (a * b) = antipode k g * a * g * (antipode k g * b) := by
    rw [mul_assoc (antipode k g * a) g, ← mul_assoc g, hgS, one_mul, mul_assoc]
  rw [h1, universalQuantumTrace_mul_comm, h2, mul_assoc]

/-- In a commutative Hopf algebra the adjoint action is the counit. -/
theorem adjointValue_eq_counit_smul {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    (h x : H) : adjointValue (k := k) h x = counit (R := k) h • x := by
  have e : LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k x) (antipode k) =
      LinearMap.mulRight k x ∘ₗ LinearMap.mul' k H ∘ₗ (antipode k).lTensor H := by
    ext a b
    simp [mul_comm, mul_assoc]
  rw [adjointValue, ← LinearMap.comp_apply, e]
  simp [mul_antipode_lTensor_comul_apply, Algebra.smul_def]

/-- On a commutative Hopf algebra every functional is ad-invariant. -/
theorem isAdInvariant_of_commRing {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    (χ : H →ₗ[k] k) : IsAdInvariant χ := fun h x => by
  rw [adjointValue_eq_counit_smul, map_smul, smul_eq_mul]

end Canon

end
