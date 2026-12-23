/-
The generators of the quantum group on tensor products of the modules `V(lam)`, and the spaces.
-/
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.TorusRep

/-!
# `E_i` and `F_i` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` and on the tensor product of the spaces

Let `W` be a weight lattice and `lam = (λ₁, …, λ_ℓ)` dominant weights.  The operators
`QuantumGroup.IntegrableModule.piTensorE W lam hlam i` and `piTensorF W lam hlam i` of the
tensor product of the modules `V(λ_m)` are formed with the quantum group whose torus is the dual
of the weight lattice.  The space of `V(λ_m)` is the quotient of the negative part by the left
ideal of the `θ_i ^ (n m i + 1)`, `n m i = ⟨h_i, λ_m⟩`, and the lemmas on tensor products of these
spaces are proved for the operators `QuantumGroup.IntegrableModule.Carrier.piTensorE C n i` and
`Carrier.piTensorF C n i`, formed with the quantum group of the root lattice datum.  They are the
same operators, and the integral forms agree.

## Main results

* `piTensorE_eq_sum_lsmul`, `piTensorF_eq_sum_lsmul`: the operators as sums of tensor products of
  the actions of `K_i = q ^ (d_i h_i)`, `E_i`, `F_i` and `K_i⁻¹` on the factors.
* `piTensorE_eq`, `piTensorF_eq`, `piTensorIntegralForm_eq`: the comparison.
-/

namespace QuantumGroup

namespace IntegrableModule

open scoped TensorProduct

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The operator `E_i` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is the sum over the factors `m` of the tensor
products of the actions of `K_i = q ^ (d_i h_i)` on the factors before `m`, of `E_i` on the
factor `m` and of `1` on the factors after it. -/
theorem piTensorE_eq_sum_lsmul (i : I) :
    piTensorE W lam hlam i = ∑ m : Fin l, PiTensorProduct.map fun m' =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m') (hlam m'))
        (if m' < m then
          Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
            (W.torusDatum.root i)
        else if m' = m then
          Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i
        else 1) := by
  unfold piTensorE Uq.iteratedComulE
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => piTensorHomMap₂_lsmul_uq_tprod W lam hlam _

/-- The operator `F_i` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is the sum over the factors `m` of the tensor
products of the actions of `1` on the factors before `m`, of `F_i` on the factor `m` and of
`K_i⁻¹ = q ^ (-d_i h_i)` on the factors after it. -/
theorem piTensorF_eq_sum_lsmul (i : I) :
    piTensorF W lam hlam i = ∑ m : Fin l, PiTensorProduct.map fun m' =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m') (hlam m'))
        (if m' < m then 1
        else if m' = m then
          Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i
        else
          Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
            (-W.torusDatum.root i)) := by
  unfold piTensorF Uq.iteratedComulF
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => piTensorHomMap₂_lsmul_uq_tprod W lam hlam _

/-- The operator `E_i` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is the operator `E_i` of the tensor product of
the spaces with `⟨h_i, λ_m⟩ = labels W (lam m) i`. -/
theorem piTensorE_eq (i : I) :
    piTensorE W lam hlam i = Carrier.piTensorE C (fun m => labels W (lam m)) i := by
  rw [piTensorE_eq_sum_lsmul, RootForm.piTensorE_eq_sum_ite]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext m'
  split_ifs
  · exact lsmul_uq_K_root W (lam m') (hlam m') i
  · exact lsmul_uq_E W (lam m') (hlam m') i
  · exact map_one _

/-- The operator `F_i` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is the operator `F_i` of the tensor product of
the spaces with `⟨h_i, λ_m⟩ = labels W (lam m) i`. -/
theorem piTensorF_eq (i : I) :
    piTensorF W lam hlam i = Carrier.piTensorF C (fun m => labels W (lam m)) i := by
  rw [piTensorF_eq_sum_lsmul, RootForm.piTensorF_eq_sum_ite]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext m'
  split_ifs
  · exact map_one _
  · exact lsmul_uq_F W (lam m') (hlam m') i
  · exact lsmul_uq_K_neg_root W (lam m') (hlam m') i

/-- The integral form of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is the integral form of the tensor product of the
spaces with `⟨h_i, λ_m⟩ = labels W (lam m) i`. -/
theorem piTensorIntegralForm_eq :
    piTensorIntegralForm W lam hlam =
      Carrier.piTensorIntegralForm C fun m => labels W (lam m) :=
  rfl

end IntegrableModule

end QuantumGroup
