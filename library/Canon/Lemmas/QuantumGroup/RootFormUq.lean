/-
The integrable highest weight modules `V(λ)` as integrable modules over the quantum group.
-/
import Canon.Lemmas.Crystal.IntegrableUq
import Canon.Lemmas.QuantumGroup.BraidSum
import Canon.Lemmas.QuantumGroup.IntegrableModule

/-!
# The modules `V(λ)` over the quantum group

Let `V(λ) = IntegrableModule.RootForm C n` be the integrable highest weight module with
`⟨h_i, λ⟩ = n i`, a module over the quantum group `U` of the root lattice datum over `ℚ(q)`,
with highest weight vector `v_λ = vector C n`.  This file writes the facts about it that
statements on integrable modules ask for, in the terms of the action of `U`:

* `isInternal_uq_weightSpace`: `V(λ)` is the direct sum of its weight spaces;
* `E_smul_vector`, `K_root_smul_vector`: `E_i v_λ = 0` and `K_i v_λ = q_i ^ (n i) v_λ`;
* `F_smul_eq_theta_smul`, `dividedPower_F_smul_eq`: `F_i` and its divided powers act as `θ_i` and
  its divided powers.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- `V(λ)` is the sum of its weight spaces. -/
theorem iSup_uq_weightSpace_eq_top :
    ⨆ wt, QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) wt = ⊤ :=
  Uq.iSup_weightSpace_eq_top_of_isTypeOne (isTypeOne C n)

/-- `V(λ)` is the direct sum of its weight spaces. -/
theorem isInternal_uq_weightSpace [DecidableEq ((I →₀ ℤ) →+ ℤ)] :
    DirectSum.IsInternal (QuantumGroup.weightSpace
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
      (IntegrableModule.RootForm C n)) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (QuantumGroup.iSupIndep_weightSpace mk0_X_pow_ne_one) (iSup_uq_weightSpace_eq_top C n)

/-- `E_i v_λ = 0`. -/
theorem E_smul_vector (i : I) :
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) i • vector C n = 0 := by
  rw [← Uq.toEnd_apply, toEnd_E]
  exact opE_vector C n i

/-- `K_i v_λ = q_i ^ (n i) v_λ`. -/
theorem K_root_smul_vector (i : I) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • vector C n =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (n i : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • vector C n := by
  rw [← Uq.toEnd_apply, toEnd_K_root, ← X_pow_mul_eq_val_zpow]
  exact opK_vector C n i

/-- `F_i` acts on `V(λ)` as `θ_i`. -/
theorem F_smul_eq_theta_smul (i : I) (x : IntegrableModule.RootForm C n) :
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) i • x = LusztigAlgebraB.theta C i • x := by
  rw [← Uq.toEnd_apply, toEnd_F, opF_apply]

/-- The divided powers of `F_i` act on `V(λ)` as the divided powers of `θ_i`. -/
theorem dividedPower_F_smul_eq (i : I) (v : (RatFunc ℚ)ˣ) (m : ℕ)
    (x : IntegrableModule.RootForm C n) :
    dividedPowerB v (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) i) m • x = dividedPowerB v (LusztigAlgebraB.theta C i) m • x := by
  rw [dividedPowerB, dividedPowerB, smul_assoc, smul_assoc, ← Uq.toEnd_pow_apply, toEnd_F,
    opF_pow_apply]

end IntegrableModule.RootForm

end QuantumGroup
