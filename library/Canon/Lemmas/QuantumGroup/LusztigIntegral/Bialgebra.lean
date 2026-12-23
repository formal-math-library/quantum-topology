/-
Lusztig's integral form of `f` is a twisted bialgebra.
-/
import Canon.Lemmas.Algebra.GradedSubalgebra
import Canon.Lemmas.Algebra.TwistedBialgebraTransfer
import Canon.Lemmas.QuantumGroup.LusztigIntegral.Comul
import Canon.Lemmas.QuantumGroup.LusztigIntegral.WeightSpan
import Canon.Lemmas.QuantumGroup.LusztigTwisted

/-!
# The integral form of `f` as a twisted bialgebra

Lusztig's algebra `f` of a Cartan datum, graded by its weight spaces, with Lusztig's map `r` is
a twisted bialgebra over `ℚ(q)`.  Its integral form `A_f`, a subalgebra over
`A = ℤ[q, q⁻¹]`, is the sum of its parts in the weight spaces, `r` restricts to a
comultiplication of `A_f`, and the constant term takes `A_f` into `A`.  So `A_f` is a twisted
bialgebra over `A`, graded by the weights, for the unit `q` of `A` and the pairing of `ℕ[I]`.

## Main definitions and results

* `QuantumGroup.LusztigAlgebraB.integralGradedAlgebra C`: `A_f` as a graded algebra.
* `QuantumGroup.LusztigAlgebraB.algHom_mem_range_algebraMap_of_mem_integralForm`: an algebra
  homomorphism `f → ℚ(q)` that vanishes in nonzero weights takes `A_f` into `ℤ[q, q⁻¹]`.
* `QuantumGroup.LusztigAlgebraB.exists_gradedAlgebra_isTwistedBialgebra_integralForm`: `A_f` is
  a twisted bialgebra.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

attribute [local instance] gradedAlgebra

/-- The parts of Lusztig's integral form `A_f` in the weight spaces of `f` make it an
`ℕ[I]`-graded algebra over `ℤ[q, q⁻¹]`. -/
@[instance_reducible]
noncomputable def integralGradedAlgebra [DecidableEq I] :
    GradedAlgebra fun ν : I →₀ ℕ => Submodule.comap (integralForm C).val.toLinearMap
      ((weightSpace C ν).restrictScalars (laurentSubalgebra ℤ ℚ)) :=
  Subalgebra.gradedAlgebraOfISupEqTop (weightSpace C) (integralForm C)
    (iSup_comap_weightSpace_integralForm C)

/-- An algebra homomorphism `f → ℚ(q)` that vanishes in the nonzero weights takes the integral
form `A_f` into `ℤ[q, q⁻¹]`. -/
theorem algHom_mem_range_algebraMap_of_mem_integralForm
    (ε : LusztigAlgebraB C →ₐ[RatFunc ℚ] RatFunc ℚ)
    (hε : ∀ (ν : I →₀ ℕ) (x : LusztigAlgebraB C), ν ≠ 0 → x ∈ weightSpace C ν → ε x = 0)
    {x : LusztigAlgebraB C} (hx : x ∈ integralForm C) :
    ε x ∈ (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)).range := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, n, rfl⟩ := hx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [dividedPower_theta_zero, map_one]
      exact one_mem _
    · rw [hε (Finsupp.single i n) _ (fun h => hn.ne' (Finsupp.single_eq_zero.mp h))
        (dividedPower_theta_mem_weightSpace C _ i n)]
      exact zero_mem _
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) (LusztigAlgebraB C),
      AlgHom.commutes]
    exact ⟨r, rfl⟩
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | mul x y _ _ ihx ihy =>
    rw [map_mul]
    exact mul_mem ihx ihy

/-- **Lusztig's integral form is a twisted bialgebra.**  Let `qS` be the variable `q` as a unit
of `ℤ[q, q⁻¹]` and let `Δ'` be a map `A_f → A_f ⊗ A_f`, linear over `ℤ[q, q⁻¹]`, whose values
are sums of tensors `y ⊗ z` that also give the values of Lusztig's map `r` in `f ⊗ f`.  Then the
parts of `A_f` in the weight spaces make it a graded algebra, and with `Δ'` a twisted bialgebra
for the unit `q` and the pairing of `ℕ[I]`. -/
theorem exists_gradedAlgebra_isTwistedBialgebra_integralForm [DecidableEq I]
    {qS : (laurentSubalgebra ℤ ℚ)ˣ}
    (hq : ((qS : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = RatFunc.X)
    {Δ' : integralForm C →ₗ[laurentSubalgebra ℤ ℚ]
      integralForm C ⊗[laurentSubalgebra ℤ ℚ] integralForm C}
    (hΔ' : ∀ x : integralForm C, ∃ l : List (integralForm C × integralForm C),
      Δ' x = (l.map fun p => p.1 ⊗ₜ[laurentSubalgebra ℤ ℚ] p.2).sum ∧
      comul C (x : LusztigAlgebraB C) = (l.map fun p =>
        (p.1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (p.2 : LusztigAlgebraB C)).sum) :
    ∃ _ : GradedAlgebra fun ν : I →₀ ℕ => Submodule.comap (integralForm C).val.toLinearMap
        ((weightSpace C ν).restrictScalars (laurentSubalgebra ℤ ℚ)),
      IsTwistedBialgebra qS (weightPairing C)
        (fun ν : I →₀ ℕ => Submodule.comap (integralForm C).val.toLinearMap
          ((weightSpace C ν).restrictScalars (laurentSubalgebra ℤ ℚ))) Δ' := by
  let _ := integralGradedAlgebra C
  refine ⟨integralGradedAlgebra C, ?_⟩
  refine IsTwistedBialgebra.of_ringHom (σ := algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ))
    (φ := (integralForm C).val.toRingHom) (ℬ' := weightSpace C)
    (q' := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) Subtype.val_injective hq
    (weightPairing C) (fun r x => (algebraMap_smul (RatFunc ℚ) r (x : LusztigAlgebraB C)).symm)
    (fun ν x hx => hx) (fun l l' h => ?_) (fun l l' h => ?_) hΔ'
    (fun ε hε x => ?_) (isTwistedBialgebra C)
  · refine tensorVal_integralForm_injective C ?_
    rw [Subalgebra.tensorVal_list_sum, Subalgebra.tensorVal_list_sum]
    exact h
  · refine tensorVal₃_integralForm_injective C ?_
    rw [Subalgebra.tensorVal₃_list_sum, Subalgebra.tensorVal₃_list_sum]
    exact h
  · obtain ⟨a, ha⟩ := algHom_mem_range_algebraMap_of_mem_integralForm C ε hε x.2
    exact ⟨a, ha⟩

end LusztigAlgebraB

end QuantumGroup
