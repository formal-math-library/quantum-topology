import Canon.Lemmas.Links3.Proofs.QuantumSl2.WeightModuleRMatrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Intertwining

/-!
# The commutator relation of quantum `sl₂`

The proofs impose the commutator relation of quantum `sl₂` on a weight module in the bracket
variable `A`, with its denominator cleared.  For `A ^ 4 ≠ 1` a module satisfies it exactly when it
is an official weight module `QuantumSl2.WeightModuleB` at `q = A ^ 2`, written in the generators
`E K⁻¹` and `K F`.  For `A ^ 4 = 1` every module satisfies the cleared relation; the official
relation, with quantum integers, still says something.
-/

namespace Published3.Links

open QuantumSl2 Canon.QHolonomicity

/-- The denominator `A ^ 2 - A ^ (-2)` vanishes exactly for `A ^ 4 = 1`. -/
theorem sq_sub_inv_sq_eq_zero {k : Type*} [Field k] (A : kˣ) :
    (A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2 = 0 ↔ A ^ 4 = 1 := by
  rw [sub_eq_zero, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, inv_pow,
    eq_inv_iff_mul_eq_one, ← pow_add]

section

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (A : kˣ) (M : WeightModule k ι)

omit [Fintype ι] in
/-- The right-hand side of the cleared relation is a multiple of the quantum integers of the
weights. -/
theorem weightPow_sub_weightPow : M.weightPow A 2 - M.weightPow A (-2) =
    ((A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) •
      Matrix.diagonal fun i => QuantumGroup.qInt (A ^ 2) (M.wt i) := by
  rw [WeightModule.weightPow, WeightModule.weightPow, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
  refine congrArg _ (funext fun i => ?_)
  have h := QuantumGroup.sub_inv_mul_qInt (A ^ 2) (M.wt i)
  rw [sq_zpow, sq_zpow, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
  rw [Pi.smul_apply, smul_eq_mul, h, neg_mul, mul_neg]

/-- **The commutator relation.** For `A ^ 4 ≠ 1` the relation of the proofs says that the commutator
of the two generators is the quantum integer of the weight, which is the official relation. -/
theorem hasCommutatorRelation_iff (hA : A ^ 4 ≠ 1) : M.HasCommutatorRelation A ↔
    M.raise * M.lower - M.lower * M.raise =
      Matrix.diagonal fun i => QuantumGroup.qInt (A ^ 2) (M.wt i) := by
  have hne : (A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2 ≠ 0 := fun h => hA ((sq_sub_inv_sq_eq_zero A).1 h)
  rw [WeightModule.HasCommutatorRelation, weightPow_sub_weightPow]
  exact smul_right_injective _ hne |>.eq_iff

/-- For `A ^ 4 = 1` the relation of the proofs holds for every module. -/
theorem hasCommutatorRelation_of_pow_four_eq_one (hA : A ^ 4 = 1) : M.HasCommutatorRelation A := by
  have h : (A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2 = 0 :=
    (sq_sub_inv_sq_eq_zero A).2 hA
  rw [WeightModule.HasCommutatorRelation, weightPow_sub_weightPow, h, zero_smul, zero_smul]

end

variable {k : Type*} [Field k] {A : kˣ}

/-- Every official weight module satisfies the relation of the proofs. -/
theorem hasCommutatorRelation_bracketModule (X : WeightModuleB (A ^ 2)) :
    (bracketModule X).HasCommutatorRelation A := by
  rw [WeightModule.HasCommutatorRelation, weightPow_sub_weightPow, bracketModule_comm]

/-- **Official weight modules.** For `A ^ 4 ≠ 1` a module satisfies the relation of the proofs
exactly when it is an official weight module at `q = A ^ 2`, up to the numbering of its basis. -/
theorem hasCommutatorRelation_iff_exists (hA : A ^ 4 ≠ 1) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : WeightModule k ι) : M.HasCommutatorRelation A ↔
      ∃ X : WeightModuleB (A ^ 2), ∃ e : X.ι ≃ ι, M = (bracketModule X).reindex e := by
  refine ⟨fun h => exists_bracketModule M ((hasCommutatorRelation_iff A M hA).1 h), ?_⟩
  rintro ⟨X, e, rfl⟩
  rw [hasCommutatorRelation_iff A _ hA]
  show (bracketModule X).raise.submatrix e.symm e.symm *
        (bracketModule X).lower.submatrix e.symm e.symm -
      (bracketModule X).lower.submatrix e.symm e.symm *
        (bracketModule X).raise.submatrix e.symm e.symm =
    Matrix.diagonal ((fun i => QuantumGroup.qInt (A ^ 2) (X.wt i)) ∘ e.symm)
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.submatrix_diagonal_equiv]
  exact congrArg (fun B : Matrix X.ι X.ι k => B.submatrix e.symm e.symm) (bracketModule_comm X)

end Published3.Links
