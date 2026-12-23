/-
Derivations of a free group as Fox derivations of its group ring.
-/
import Canon.Algebra.MonoidAlgebra.FoxDerivation
import Canon.Lemmas.Algebra.GroupRingCoeffSum
import Canon.Lemmas.StableMappingClass.Closing.Protected.Deriv

/-!
# Derivations of a free group

`StableMappingClass.Closing.freeDeriv v` is the derivation of a free group, with values in its
integral group ring, that has the value `v a` on the generator `a`.  The official Fox derivations
`MonoidAlgebra.foxDerivationSubmodule` are linear maps of the group ring.  On the group elements
they are exactly the maps `freeDeriv v`.

## Main results

* `Published3.Links.FoxDerivation.mem_foxDerivationSubmodule_iff`: a linear map is a Fox derivation
  when on the group elements it is the derivation with its values on the generators.
* `Published3.Links.FoxDerivation.existsUnique_mem_foxDerivationSubmodule`: every `freeDeriv v`
  comes from exactly one Fox derivation.
-/

open MonoidAlgebra StableMappingClass.Closing

namespace Published3.Links.FoxDerivation

variable {α : Type*}

/-- A linear map of the integral group ring of a free group is a Fox derivation exactly when on the
group elements it is the derivation with the same values on the generators. -/
theorem mem_foxDerivationSubmodule_iff
    (D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α)) :
    D ∈ foxDerivationSubmodule ℤ (FreeGroup α) ↔ ∀ w : FreeGroup α,
      D (single w 1) = freeDeriv (fun a => D (single (FreeGroup.of a) 1)) w := by
  constructor
  · intro hD
    have hmul : ∀ u w : FreeGroup α,
        D (single (u * w) 1) = D (single u 1) + single u 1 * D (single w 1) := fun u w => by
      have h := hD (single u 1) (single w 1)
      rwa [single_mul_single, one_mul, coeff_single, Finsupp.sum_single_index rfl, one_smul] at h
    have hone : D (single 1 1) = 0 := by
      have h := hmul 1 1
      rw [mul_one, ← one_def, one_mul] at h
      exact left_eq_add.1 h
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => rw [hone, freeDeriv_one]
    | of a => rw [freeDeriv_of]
    | inv_of a ih =>
      have h := hmul (FreeGroup.of a)⁻¹ (FreeGroup.of a)
      rw [inv_mul_cancel, hone] at h
      rw [freeDeriv_inv, ← ih]
      exact eq_neg_of_add_eq_zero_left h.symm
    | mul u w hu hw => rw [hmul, freeDeriv_mul, hu, hw]
  · intro h u v
    induction v using MonoidAlgebra.induction_on with
    | of b =>
      rw [sum_coeff_of, one_smul]
      induction u using MonoidAlgebra.induction_on with
      | of a =>
        rw [← map_mul, of_apply, of_apply, of_apply, h, h a, h b, freeDeriv_mul]
      | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]; abel
      | smul r x hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_add, smul_mul_assoc]
    | add x y hx hy =>
      rw [mul_add, map_add, map_add, hx, hy, sum_coeff_add, add_smul, mul_add]
      abel
    | smul r x hx =>
      rw [mul_smul_comm, map_smul, map_smul, hx, sum_coeff_smul, smul_add, mul_smul, mul_smul_comm]

/-- **Derivations of a free group.**  There is exactly one Fox derivation of the integral group ring
that agrees with `freeDeriv v` on the group. -/
theorem existsUnique_mem_foxDerivationSubmodule (v : α → MonoidAlgebra ℤ (FreeGroup α)) :
    ∃! D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α),
      D ∈ foxDerivationSubmodule ℤ (FreeGroup α) ∧
        ∀ w : FreeGroup α, D (single w 1) = freeDeriv v w := by
  have hD : ∀ w : FreeGroup α, (basis (FreeGroup α) ℤ).constr ℤ (freeDeriv v) (single w 1) =
      freeDeriv v w := fun w => by
    rw [← basis_apply, Module.Basis.constr_basis]
  refine ⟨_, ⟨(mem_foxDerivationSubmodule_iff _).2 fun w => ?_, hD⟩, fun D' h' => ?_⟩
  · simp only [hD, freeDeriv_of]
  · exact (basis (FreeGroup α) ℤ).ext fun w => by rw [basis_apply, h'.2, hD]

end Published3.Links.FoxDerivation
