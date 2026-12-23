/-
The inverse of the second L-operator of a module of type one.
-/
import Canon.Lemmas.QuantumGroup.LOperatorTensor
import Canon.Lemmas.QuantumGroup.LOperatorExtreme

/-!
# The inverse of the second L-operator

The inverse `(π ⊗ 1) R₂₁⁻¹` of the second L-operator behaves like the first one `(π ⊗ 1) R`: the
coproduct in the second leg is the product of the two copies in the same order, and it exchanges
the coproduct with its opposite.

## Main results

* `QuantumGroup.Uq.comul_inverse_lMinusOp`: the coproduct.
* `QuantumGroup.Uq.inverse_lMinusOp_mul_comul`: the exchange.
* `QuantumGroup.Uq.legEval_inverse_lMinusOp`: the value at a lowest weight vector.
-/

open scoped TensorProduct

noncomputable section

namespace QuantumGroup.Uq

/-- The inverse of a unit whose image under a homomorphism is a product. -/
theorem map_inv_of_map_eq_mul {k A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A]
    [Algebra k B] (f g g' : A →ₐ[k] B) (u : Aˣ) (h : f u = g u * g' u) :
    f ↑u⁻¹ = g' ↑u⁻¹ * g ↑u⁻¹ :=
  left_inv_eq_right_inv (by rw [← map_mul, u.inv_mul, map_one]) (by
    rw [h, mul_assoc, ← mul_assoc (g' u), ← map_mul, u.mul_inv, map_one, one_mul, ← map_mul,
      u.mul_inv, map_one])

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ} {χ : Λ → Λ → kˣ} {W : Type*} [AddCommGroup W]
  [Module k W] {π : Uq k q R →ₐ[k] Module.End k W} [Fintype I] [DecidableEq I] [DecidableEq Λ]
  [FiniteDimensional k W] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hχ : IsTorusForm q R χ) (hπ : IsTypeOne χ π)
include hC hq

/-- The coproduct in the second leg of the inverse. -/
theorem comul_inverse_lMinusOp :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W))
        (Bialgebra.comulAlgHom k (Uq k q R)) (Ring.inverse (lMinusOp hχ hπ)) =
      legOneThree k W (Uq k q R) (Ring.inverse (lMinusOp hχ hπ)) *
        legOneTwo k W (Uq k q R) (Ring.inverse (lMinusOp hχ hπ)) := by
  obtain ⟨u, hu⟩ := isUnit_lMinusOp hC hq hχ hπ
  have h := comul_lMinusOp hC hq hχ hπ
  rw [← hu] at h ⊢
  rw [Ring.inverse_unit]
  exact map_inv_of_map_eq_mul _ _ _ u h

/-- The inverse exchanges the coproduct with its opposite. -/
theorem inverse_lMinusOp_mul_comul (x : Uq k q R) :
    Ring.inverse (lMinusOp hχ hπ) *
        Algebra.TensorProduct.map π (AlgHom.id k (Uq k q R)) (Coalgebra.comul x) =
      Algebra.TensorProduct.map π (AlgHom.id k (Uq k q R))
          (TensorProduct.comm k (Uq k q R) (Uq k q R) (Coalgebra.comul x)) *
        Ring.inverse (lMinusOp hχ hπ) := by
  obtain ⟨u, hu⟩ := isUnit_lMinusOp hC hq hχ hπ
  have h := lMinusOp_mul_comul hC hq hχ hπ x
  rw [← hu] at h ⊢
  rw [Ring.inverse_unit]
  exact SemiconjBy.units_inv_symm_left h

/-- The inverse of `L⁻` sends a weight vector that every `F_i` kills to `v ⊗ K_(-x)`. -/
theorem legEval_inverse_lMinusOp {x : Λ} {v : W} (hv : v ∈ torusWeightSpace χ π x)
    (hF : ∀ i, π (F k q R i) v = 0) :
    legEval k W (Uq k q R) (Ring.inverse (lMinusOp hχ hπ)) (v ⊗ₜ 1) = v ⊗ₜ[k] K k q R (-x) := by
  have h := rTensor_applyₗ_lMinusOp hC hq hχ hπ hv hF
  rw [rTensor_applyₗ_eq_legEval] at h
  have h' : legEval k W (Uq k q R) (lMinusOp hχ hπ) (v ⊗ₜ K k q R (-x)) = v ⊗ₜ 1 := by
    rw [legEval_apply_tmul, h, LinearMap.lTensor_tmul, LinearMap.mulRight_apply, K_mul_K,
      add_neg_cancel, K_zero]
  rw [← h', ← Module.End.mul_apply, ← map_mul,
    Ring.inverse_mul_cancel _ (isUnit_lMinusOp hC hq hχ hπ), map_one, Module.End.one_apply]

end QuantumGroup.Uq
