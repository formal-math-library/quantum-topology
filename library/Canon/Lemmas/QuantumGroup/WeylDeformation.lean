import Canon.QuantumGroup.QuantumDeformation
import Canon.Lemmas.QuantumGroup.BaseChangeRep

/-!
# The Weyl modules of quantum `sl₂` as quantum deformations

The Weyl module of dimension `n + 1` of quantum `sl₂`, as the action
`QuantumGroup.irrepWeylRep` on `K ⊗ V(n)`, where `V(n)` is the module of dimension `n + 1` of the
Lie algebra `sl₂` with basis `e_0, …, e_n`.

* `QuantumGroup.irrepWeylRep_K_root_tmul`, `QuantumGroup.irrepWeylRep_E_tmul_succ`,
  `QuantumGroup.irrepWeylRep_E_tmul_zero`, `QuantumGroup.irrepWeylRep_F_tmul`,
  `QuantumGroup.irrepWeylRep_F_tmul_last`: the action of the generators on the vectors
  `1 ⊗ e_j`.
* `QuantumGroup.one_tmul_irrepBasisVector_ne_zero`: the vectors `1 ⊗ e_j` are not zero.
* `QuantumGroup.isQuantumDeformation_irrepWeylRep`: the Weyl module is a quantum deformation of
  `V(n)`.
* `QuantumGroup.iSup_weightSpace_irrep`: `V(n)` is the sum of its weight spaces.
-/

namespace QuantumGroup

open TensorProduct LieAlgebra LieAlgebra.Sl2Chevalley

variable {K : Type*} [Field K] [Algebra ℂ K] (d : ℕ) (hd : 0 < d) (n : ℕ) (q : Kˣ)
  (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)

/-- The identification of `K ⊗ V(n)` with `K ^ (n + 1)` sends `1 ⊗ e_j` to `e_j`. -/
theorem irrepBaseChange_one_tmul_irrepBasisVector (j : Fin (n + 1)) :
    irrepBaseChange (K := K) n ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j) = Pi.single j 1 := by
  funext l
  rw [irrepBaseChange_tmul, irrepBasisVector_apply, one_mul, Pi.single_apply]
  split_ifs <;> simp

/-- The vector `1 ⊗ e_j` of `K ⊗ V(n)` is not zero. -/
theorem one_tmul_irrepBasisVector_ne_zero (j : Fin (n + 1)) :
    (1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j ≠ 0 := by
  refine one_tmul_ne_zero fun h0 => ?_
  have h1 := congrFun h0 j
  rw [irrepBasisVector_apply, if_pos rfl] at h1
  exact one_ne_zero h1

/-- The first basis vector of `V(n)` is `e_0`. -/
theorem irrep_top_eq_irrepBasisVector : (Irrep.top : Irrep ℂ n) = irrepBasisVector ℂ n 0 :=
  rfl

/-- A multiple of a basis vector of `K ^ (n + 1)` corresponds to the same multiple of the vector
`1 ⊗ e_j` of `K ⊗ V(n)`. -/
theorem irrepBaseChange_symm_smul_single (c : K) (j : Fin (n + 1)) :
    (irrepBaseChange (K := K) n).symm (c • Pi.single j 1) =
      c • ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j) := by
  rw [map_smul, ← irrepBaseChange_one_tmul_irrepBasisVector, LinearEquiv.symm_apply_apply]

/-- In the Weyl module on `K ⊗ V(n)` the generator `K` multiplies `1 ⊗ e_j` by
`(q ^ d) ^ (n - 2 j)`. -/
theorem irrepWeylRep_K_root_tmul (j : Fin (n + 1)) :
    irrepWeylRep d hd n q hq
        (Uq.K K q _ ((RootDatum.rootLattice (CartanDatum.rankOne d hd)).root ()))
        ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j) =
      (((q ^ d) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : Kˣ) : K) •
        ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n j) := by
  obtain ⟨μ, hμ⟩ := (basis ℂ).exists_dual fun _ => (((n : ℤ) - 2 * ((j : ℕ) : ℤ) : ℤ) : ℂ)
  refine irrepWeylRep_K_root_tmul_of_mem_weightSpace d hd n q hq (hμ ()) ?_
  rw [(basis ℂ).mem_lieWeightSpace_iff]
  intro _
  rw [hμ]
  exact h_lie_irrepBasisVector ℂ n j

/-- In the Weyl module on `K ⊗ V(n)` the generator `E` kills `1 ⊗ e_0`. -/
theorem irrepWeylRep_E_tmul_zero :
    irrepWeylRep d hd n q hq (Uq.E K q _ ()) ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n 0) = 0 := by
  rw [irrepWeylRep, transportRep_apply, irrepBaseChange_one_tmul_irrepBasisVector,
    columnRep_apply, Sl2Weyl.rep_E, Matrix.mulVec_single_one]
  have h : (Sl2Weyl.E (q ^ (CartanDatum.rankOne d hd).d default) n).col 0 = 0 := by
    funext l
    simp [Matrix.col, Sl2Weyl.E_apply]
  rw [h, map_zero]

/-- In the Weyl module on `K ⊗ V(n)` the generator `E` sends `1 ⊗ e_(j + 1)` to
`[n - j] (1 ⊗ e_j)`, a quantum integer at `q ^ d`. -/
theorem irrepWeylRep_E_tmul_succ (j : ℕ) (hj : j + 1 < n + 1) :
    irrepWeylRep d hd n q hq (Uq.E K q _ ())
        ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n ⟨j + 1, hj⟩) =
      qInt (q ^ d) ((n - j : ℕ) : ℤ) •
        ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n ⟨j, Nat.lt_of_succ_lt hj⟩) := by
  rw [irrepWeylRep, transportRep_apply, irrepBaseChange_one_tmul_irrepBasisVector,
    columnRep_apply, Sl2Weyl.rep_E, Matrix.mulVec_single_one, ← irrepBaseChange_symm_smul_single]
  congr 1
  funext l
  by_cases h : l = ⟨j, Nat.lt_of_succ_lt hj⟩
  · subst h
    simp [Matrix.col, Sl2Weyl.E_apply]
    rfl
  · have h' : (l : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [Matrix.col, Sl2Weyl.E_apply, Pi.single_eq_of_ne h, h']

/-- In the Weyl module on `K ⊗ V(n)` the generator `F` sends `1 ⊗ e_j` to `[j + 1] (1 ⊗ e_(j + 1))`,
a quantum integer at `q ^ d`. -/
theorem irrepWeylRep_F_tmul (j : ℕ) (hj : j + 1 < n + 1) :
    irrepWeylRep d hd n q hq (Uq.F K q _ ())
        ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n ⟨j, Nat.lt_of_succ_lt hj⟩) =
      qInt (q ^ d) ((j + 1 : ℕ) : ℤ) • ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n ⟨j + 1, hj⟩) := by
  rw [irrepWeylRep, transportRep_apply, irrepBaseChange_one_tmul_irrepBasisVector,
    columnRep_apply, Sl2Weyl.rep_F, Matrix.mulVec_single_one, ← irrepBaseChange_symm_smul_single]
  congr 1
  funext l
  by_cases h : l = ⟨j + 1, hj⟩
  · subst h
    simp [Matrix.col, Sl2Weyl.F_apply]
    rfl
  · have h' : (l : ℕ) ≠ j + 1 := fun e => h (Fin.ext e)
    simp [Matrix.col, Sl2Weyl.F_apply, Pi.single_eq_of_ne h, h']

/-- In the Weyl module on `K ⊗ V(n)` the generator `F` kills `1 ⊗ e_n`. -/
theorem irrepWeylRep_F_tmul_last :
    irrepWeylRep d hd n q hq (Uq.F K q _ ())
      ((1 : K) ⊗ₜ[ℂ] irrepBasisVector ℂ n (Fin.last n)) = 0 := by
  rw [irrepWeylRep, transportRep_apply, irrepBaseChange_one_tmul_irrepBasisVector,
    columnRep_apply, Sl2Weyl.rep_F, Matrix.mulVec_single_one]
  have h : (Sl2Weyl.F (q ^ (CartanDatum.rankOne d hd).d default) n).col (Fin.last n) = 0 := by
    funext l
    have hl := l.isLt
    simp [Matrix.col, Sl2Weyl.F_apply]
    omega
  rw [h, map_zero]

/-- The Weyl module of dimension `n + 1` of quantum `sl₂` is a quantum deformation of the module
`V(n)` of `sl₂`, for every symmetrizer `d`. -/
theorem isQuantumDeformation_irrepWeylRep :
    IsQuantumDeformation (basis ℂ) (Irrep ℂ n) (CartanDatum.rankOne d hd) (fun _ _ => rfl) q hq
      (irrepWeylRep d hd n q hq) := by
  intro μ x hx w hw i
  exact (forall_mem_baseChange_iff (LieModule.weightSpace (Irrep ℂ n) μ).toSubmodule
    (irrepWeylRep d hd n q hq
      (Uq.K K q _ ((RootDatum.rootLattice (CartanDatum.rankOne d hd)).root i))) _).2
    (fun v hv => irrepWeylRep_K_root_tmul_of_mem_weightSpace d hd n q hq (hx ()) hv) w hw

/-- The module `V(n)` of `sl₂` is the sum of its weight spaces. -/
theorem iSup_weightSpace_irrep :
    ⨆ μ : Module.Dual ℂ (cartan ℂ), (LieModule.weightSpace (Irrep ℂ n) μ).toSubmodule = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [irrep_eq_sum ℂ n v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  obtain ⟨μ, hμ⟩ := (basis ℂ).exists_dual fun _ => (((n : ℤ) - 2 * ((j : ℕ) : ℤ) : ℤ) : ℂ)
  refine Submodule.mem_iSup_of_mem μ ?_
  rw [LieSubmodule.mem_toSubmodule, (basis ℂ).mem_lieWeightSpace_iff]
  intro _
  rw [hμ]
  exact h_lie_irrepBasisVector ℂ n j

end QuantumGroup
