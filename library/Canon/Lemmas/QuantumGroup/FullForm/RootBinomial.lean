/-
The binomial elements of the simple coroots on the weight spaces of Lusztig's quantum group.
-/
import Canon.Lemmas.QuantumGroup.FullForm.Shift
import Canon.Lemmas.QuantumGroup.FullForm.Weights
import Canon.Lemmas.QuantumGroup.IntegralFree.CartanPower

/-!
# Binomial elements of the simple coroots on weight spaces

In the quantum group of `G` the element `K_i` belongs to the coweight `d_i α_i^∨` and its binomial
elements `[K_i; c choose t]` are taken at `q ^ d_i`.  The weight spaces over Lusztig's quantum group
are defined by the `K_μ` and the binomial elements `[K_μ; 0 choose n]` at `q`.

* `QuantumGroup.LusztigUq.ofRestricted_kBinomial_apply`: on a vector of weight `x` the element
  `[K_i; c choose t]` acts as the Gaussian binomial coefficient `[⟨x, α_i^∨⟩ + c choose t]` at
  `q ^ d_i`.
-/

noncomputable section

namespace QuantumGroup.LusztigUq

open KBinomial Uq AddMonoidAlgebra

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- On a vector of weight `x` the element `[K_i; c choose t]` acts as the Gaussian binomial
coefficient `[⟨x, α_i^∨⟩ + c choose t]` at `q ^ d_i`. -/
theorem ofRestricted_kBinomial_apply {ρ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ V} {x : Λ}
    {v : V} (hv : v ∈ weightSpace G q ρ x) (i : I) (c : ℤ) (t : ℕ) :
    ρ (ofRestricted G.latticeDatum q (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t)) v =
      qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • v := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  obtain ⟨χ, hK, hb, hr⟩ := exists_value G q x
  let S : Submodule (genericLaurent ℚ) (AddMonoidAlgebra (RatFunc ℚ) (Λ →+ ℤ)) :=
    { carrier := {y | ∃ (z : fullFormOver (genericLaurent ℚ) (genericParameter ℚ) G.latticeDatum)
          (τ : torusForm (genericLaurent ℚ) (genericParameter ℚ) G.latticeDatum),
        z.1 = cartanHom (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum y ∧ τ.1 = y ∧
          ρ (ofFullForm G.latticeDatum q z) v = χ τ • v}
      zero_mem' := ⟨0, 0, by simp, rfl, by simp⟩
      add_mem' := by
        rintro _ _ ⟨z, τ, h1, rfl, h3⟩ ⟨z', τ', h1', rfl, h3'⟩
        refine ⟨z + z', τ + τ', ?_, rfl, ?_⟩
        · rw [map_add, ← h1, ← h1']
          rfl
        · rw [map_add, map_add, LinearMap.add_apply, h3, h3', map_add, add_smul]
      smul_mem' := by
        rintro a _ ⟨z, τ, h1, rfl, h3⟩
        refine ⟨a • z, a • τ, ?_, rfl, ?_⟩
        · rw [← algebraMap_smul (RatFunc ℚ) a τ.1, map_smul, ← h1, algebraMap_smul]
          rfl
        · rw [ofFullForm_smul, map_smul, LinearMap.smul_apply, h3, map_smul, smul_smul,
            Algebra.smul_def] }
  set μ := G.coroot i with hμ
  have hS : binomSpan (genericLaurent ℚ) (genericParameter ℚ)
      (single μ 1 : AddMonoidAlgebra (RatFunc ℚ) (Λ →+ ℤ)) (single (-μ) 1) ≤ S := by
    refine binomSpan_le (fun n => ?_) fun n => ?_
    · refine ⟨⟨_, kBinom_mem_fullFormOver μ n⟩, torusForm.binom _ _ _ μ 0 n, ?_, rfl, ?_⟩
      · rw [map_kBinom, cartanHom_single, cartanHom_single, one_smul, one_smul]
      · rw [hb, add_zero]
        exact (mem_weightSpace.1 hv μ).2 n
    · refine ⟨⟨_, lusztigFormOver_le_fullFormOver (K_mem_lusztigForm μ)⟩ *
        ⟨_, kBinom_mem_fullFormOver μ n⟩, torusForm.K _ _ _ μ * torusForm.binom _ _ _ μ 0 n, ?_,
        rfl, ?_⟩
      · rw [map_mul, map_kBinom, cartanHom_single, cartanHom_single, one_smul, one_smul]
        rfl
      · rw [map_mul, map_mul, Module.End.mul_apply, map_mul, hb, hK, add_zero, mul_comm, mul_smul]
        refine (congrArg (ρ (K G.latticeDatum q μ)) ((mem_weightSpace.1 hv μ).2 n)).trans ?_
        rw [map_smul, (mem_weightSpace.1 hv μ).1]
  have hroot (n : ℕ) : (single μ 1 : AddMonoidAlgebra (RatFunc ℚ) (Λ →+ ℤ)) ^ n =
      single ((n : ℤ) • μ) 1 := by
    rw [single_pow, one_pow, natCast_zsmul]
  have hroot' (n : ℕ) : (single (-μ) 1 : AddMonoidAlgebra (RatFunc ℚ) (Λ →+ ℤ)) ^ n =
      single (-((n : ℤ) • μ)) 1 := by
    rw [single_pow, one_pow, natCast_zsmul, smul_neg]
  obtain ⟨z, τ, h1, h2, h3⟩ := hS (kBinom_pow_mem_binomSpan
    (K := (single μ 1 : AddMonoidAlgebra (RatFunc ℚ) (Λ →+ ℤ))) (K' := single (-μ) 1)
    (fun _ hn => genericParameter_pow_ne_one ℚ hn) (val_mem_range_algebraMap_laurentSubalgebra ℚ ℚ)
    (val_inv_mem_range_algebraMap_laurentSubalgebra ℚ ℚ)
    (by rw [single_mul_single, add_neg_cancel, one_mul, one_def]) (G.cartan.d_pos i).ne' c t)
  rw [hroot, hroot'] at h1 h2
  have hτ : τ = torusForm.rootBinom _ _ _ i c t := Subtype.ext h2
  rw [hτ, hr] at h3
  rw [← h3]
  have hmem := Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) G.latticeDatum ℤ i
    (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (G.cartan.d_pos i).ne') c t
  refine congrArg (fun u => ρ u v) ?_
  refine (congrArg (ofRestricted G.latticeDatum q)
    (RestrictedUq.rationalEquiv_symm_tmul G.latticeDatum ℂ q 1 ⟨_, hmem⟩).symm).trans ?_
  refine (ofRestricted_rationalEquiv_symm 1
    ⟨_, Uq.lusztigForm_le_of_algebra ℤ ℚ G.latticeDatum hmem⟩).trans ?_
  refine congrArg (ofFullForm G.latticeDatum q) (Subtype.ext ?_)
  rw [h1, map_kBinom, cartanHom_single, cartanHom_single, one_smul, one_smul]
  rfl

end QuantumGroup.LusztigUq

end
