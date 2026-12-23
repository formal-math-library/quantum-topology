/-
Weight spaces of module algebras over Lusztig's quantum group.
-/
import Canon.Lemmas.QuantumGroup.FullForm.ModuleAlgebra
import Canon.Lemmas.QuantumGroup.FullForm.RootOfUnity
import Canon.Lemmas.QuantumGroup.RestrictedWeightIndependence
import Canon.QuantumGroup.ClassicalRep
import Canon.QuantumGroup.LusztigWeight

/-!
# Weight spaces for Lusztig's quantum group

* `QuantumGroup.LusztigUq.iSupIndep_weightSpace`: the weight spaces are independent, at every `q`.
* `QuantumGroup.LusztigUq.mul_mem_weightSpace`: the weights grade a module algebra.
* `QuantumGroup.ReductiveDatum.IsLusztigFrobenius.binom_apply`: quantum Frobenius multiplies the
  weights by the order of `q`.
-/

open scoped TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

namespace LusztigUq

/-- The weight spaces are independent, at every `q`. -/
theorem iSupIndep_weightSpace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : LusztigUq G.latticeDatum q →ₐ[ℂ] Module.End ℂ V) : iSupIndep (weightSpace G q ρ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S w hw hsum
  refine eq_zero_of_sum_eq_zero_of_separated
    (Sum.elim (fun μ : Λ →+ ℤ => ρ (K G.latticeDatum q μ))
      fun p : (Λ →+ ℤ) × ℕ => ρ (binom G.latticeDatum q p.1 p.2))
    (fun x => Sum.elim (fun μ : Λ →+ ℤ => ((q ^ μ x : ℂˣ) : ℂ))
      fun p : (Λ →+ ℤ) × ℕ => qBinomialInt q (p.1 x) p.2) ?_ S w ?_ hsum
  · intro x y hxy m hm
    obtain ⟨i, hi⟩ : ∃ i, (Module.Free.chooseBasis ℤ Λ).coord i x ≠
        (Module.Free.chooseBasis ℤ Λ).coord i y := by
      by_contra! h
      exact hxy ((Module.Free.chooseBasis ℤ Λ).ext_elem h)
    exact eq_zero_of_zpow_smul_eq_of_qBinomialInt_smul_eq q hi m
      (hm (Sum.inl ((Module.Free.chooseBasis ℤ Λ).coord i).toAddMonoidHom))
      fun t => hm (Sum.inr (((Module.Free.chooseBasis ℤ Λ).coord i).toAddMonoidHom, t))
  · rintro x hx (μ | ⟨μ, n⟩)
    · exact (mem_weightSpace.1 (hw x hx) μ).1
    · exact (mem_weightSpace.1 (hw x hx) μ).2 n

variable {A : Type*} [Ring A] [Algebra ℂ A]
  (M : Bialgebra.ModuleAlgebra ℂ (LusztigUq G.latticeDatum q) A)

/-- The unit of a module algebra has weight zero. -/
theorem one_mem_weightSpace : (1 : A) ∈ weightSpace G q M.act 0 :=
  mem_weightSpace.2 fun μ => ⟨by
    rw [M.act_one, counit_K, map_zero, zpow_zero, Units.val_one], fun n => by
    rw [M.act_one, counit_binom, map_zero, qBinomialInt_zero]⟩

variable {M}

/-- The weights of the factors add up in a product. -/
theorem mul_mem_weightSpace {x y : Λ} {a b : A} (ha : a ∈ weightSpace G q M.act x)
    (hb : b ∈ weightSpace G q M.act y) : a * b ∈ weightSpace G q M.act (x + y) := by
  have hpow : ∀ {x : Λ} {a : A}, a ∈ weightSpace G q M.act x → ∀ μ (j : ℕ),
      (M.act (K G.latticeDatum q μ) ^ j) a = ((q ^ μ x : ℂˣ) : ℂ) ^ j • a := fun {x a} ha μ j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, (mem_weightSpace.1 ha μ).1, smul_smul,
        pow_succ]
  have key := fun h => LinearMap.congr_fun (M.mul'_comp_act h) (a ⊗ₜ b)
  refine mem_weightSpace.2 fun μ => ⟨?_, fun n => ?_⟩
  · refine (key _).symm.trans ?_
    rw [comul_K]
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, AlgHom.comp_apply,
      Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.mul'_apply]
    refine (congrArg₂ (· * ·) (mem_weightSpace.1 ha μ).1 (mem_weightSpace.1 hb μ).1).trans ?_
    rw [smul_mul_smul_comm, ← Units.val_mul, ← zpow_add, ← map_add]
  · refine (key _).symm.trans ?_
    rw [LinearMap.comp_apply, comul_binom, map_sum, LinearMap.sum_apply, map_sum, map_add,
      qBinomialInt_add, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.mul'_apply, map_mul, map_mul, map_pow,
      map_pow, Module.End.mul_apply, Module.End.mul_apply, (mem_weightSpace.1 ha μ).2,
      (mem_weightSpace.1 hb μ).2, map_smul, map_smul, hpow ha, hpow hb, smul_smul, smul_smul,
      smul_mul_smul_comm, AddMonoidHom.neg_apply, zpow_neg]
    congr 1
    ring

end LusztigUq

/-- On a vector of weight `y` the binomial element `[K_μ; 0 choose n]` acts through quantum
Frobenius by `[ℓ μ(y) choose n]`, where `ℓ` is the odd order of `q`. -/
theorem ReductiveDatum.IsLusztigFrobenius.binom_apply
    {Fr : LusztigUq G.latticeDatum q →ₐc[ℂ] G.envelopingAlgebra ℂ} (hFr : G.IsLusztigFrobenius q Fr)
    (hodd : Odd (orderOf q)) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V) {y : Λ} {v : V}
    (hv : v ∈ envelopingAlgebra.weightSpace G ℂ ρ y) (μ : Λ →+ ℤ) (n : ℕ) :
    ρ (Fr (LusztigUq.binom G.latticeDatum q μ n)) v = qBinomialInt q (orderOf q * μ y) n • v := by
  rw [hFr.map_binom, qBinomialInt_order_mul (IsPrimitiveRoot.orderOf q) hodd]
  split_ifs
  · rcases eq_or_ne v 0 with rfl | hv0
    · rw [map_zero, smul_zero]
    rw [← eval_descPochhammer_intCast, envelopingAlgebra.binom, ← map_smul,
      ← Polynomial.aeval_algHom_apply]
    exact Module.End.aeval_apply_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (envelopingAlgebra.mem_weightSpace.1 hv μ), hv0⟩
  · rw [map_zero, LinearMap.zero_apply, zero_smul]

end QuantumGroup

end
