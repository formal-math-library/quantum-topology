/-
Module algebras with integral weights over Lusztig's quantum group.
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.AlgebraInRep
import Canon.Lemmas.QuantumGroup.FullForm.Coproduct
import Canon.Lemmas.QuantumGroup.FullForm.Weights

/-!
# Module algebras over Lusztig's quantum group
-/

open scoped TensorProduct

noncomputable section

namespace Bialgebra.ModuleAlgebra

variable {R H A : Type*} [CommRing R] [Ring H] [Bialgebra R H] [Ring A] [Algebra R A]

/-- The action of the tensor square of an algebra on that of a module, in two forms. -/
theorem map_lift_tensorTensorTensorComm (act : H →ₐ[R] Module.End R A) (t : H ⊗[R] H) (a b : A) :
    _root_.TensorProduct.map (_root_.TensorProduct.lift act.toLinearMap)
        (_root_.TensorProduct.lift act.toLinearMap)
        (_root_.TensorProduct.tensorTensorTensorComm R H H A A (t ⊗ₜ (a ⊗ₜ b))) =
      (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map act act)) t (a ⊗ₜ b) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Module.endTensorEndAlgHom_apply]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, LinearMap.add_apply]

/-- An action on an algebra is that of a module algebra if generators act on products by their
coproduct and on the unit by their counit. -/
theorem exists_of_adjoin_eq_top (act : H →ₐ[R] Module.End R A) {s : Set H}
    (hs : Algebra.adjoin R s = ⊤)
    (hmul : ∀ h ∈ s, LinearMap.mul' R A ∘ₗ (Module.endTensorEndAlgHom.comp
      (Algebra.TensorProduct.map act act)) (Coalgebra.comul (R := R) h) =
        act h ∘ₗ LinearMap.mul' R A)
    (hone : ∀ h ∈ s, act h 1 = Coalgebra.counit (R := R) h • (1 : A)) :
    ∃ M : ModuleAlgebra R H A, M.act = act := by
  have key1 : ∀ h : H, LinearMap.mul' R A ∘ₗ (Module.endTensorEndAlgHom.comp
      (Algebra.TensorProduct.map act act)) (Bialgebra.comulAlgHom R H h) =
        act h ∘ₗ LinearMap.mul' R A := fun h => by
    have hh : h ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
    induction hh using Algebra.adjoin_induction with
    | mem h hh => exact hmul h hh
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      ext a b
      simp [Module.algebraMap_end_apply]
    | mul a b _ _ ha hb =>
      rw [map_mul, map_mul]
      change LinearMap.mul' R A ∘ₗ (_ ∘ₗ _) = _
      rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, map_mul]
      rfl
    | add a b _ _ ha hb =>
      rw [map_add, map_add, LinearMap.comp_add, ha, hb, map_add, LinearMap.add_comp]
  refine ⟨⟨act, fun h a b => ?_, fun h => ?_⟩, rfl⟩
  · rw [map_lift_tensorTensorTensorComm]
    exact (LinearMap.congr_fun (key1 h) (a ⊗ₜ b)).symm
  · have hh : h ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
    change act h 1 = Bialgebra.counitAlgHom R H h • (1 : A)
    induction hh using Algebra.adjoin_induction with
    | mem h hh => exact hone h hh
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      simp [Module.algebraMap_end_apply]
    | mul a b _ _ ha hb =>
      rw [map_mul, map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, mul_comm]
    | add a b _ _ ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_smul]

/-- The action of a module algebra on products, as an identity of linear maps. -/
theorem mul'_comp_act (M : ModuleAlgebra R H A) (h : H) :
    LinearMap.mul' R A ∘ₗ (Module.endTensorEndAlgHom.comp
      (Algebra.TensorProduct.map M.act M.act)) (Coalgebra.comul (R := R) h) =
        M.act h ∘ₗ LinearMap.mul' R A :=
  TensorProduct.ext' fun a b => by
    rw [LinearMap.comp_apply, ← map_lift_tensorTensorTensorComm, ← M.act_mul]
    rfl

end Bialgebra.ModuleAlgebra

namespace QuantumGroup.LusztigUq

open FurtherNotions.QuantumQuiver

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- **Integral weights extend a module algebra to the whole torus.**  A module algebra over the
restricted quantum group with a grading by the weights of `G` is a module algebra over Lusztig's
quantum group, `[K_μ; 0 choose n]` acting by `[μ x choose n]` in degree `x`. -/
theorem exists_moduleAlgebra {M : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) A}
    {𝒜 : Λ → Submodule ℂ A} (h : IsWeightGrading M 𝒜) :
    ∃ τ : Bialgebra.ModuleAlgebra ℂ (LusztigUq G.latticeDatum q) A,
      (∀ u, τ.act (ofRestricted G.latticeDatum q u) = M.act u) ∧
        ∀ μ n x, ∀ a ∈ 𝒜 x,
          τ.act (binom G.latticeDatum q μ n) a = qBinomialInt q (μ x) n • a := by
  obtain ⟨Φ, h1, h2⟩ := exists_extension M.act h.indep h.iSup_eq_top h.K_apply h.kBinomial_apply
    h.E_mem h.F_mem
  have hK : ∀ μ x, ∀ a ∈ 𝒜 x, Φ (K G.latticeDatum q μ) a = ((q ^ μ x : ℂˣ) : ℂ) • a :=
    fun μ x a ha => by rw [← ofRestricted_K, h1, h.K_apply μ x a ha]
  have hKpow : ∀ μ (j : ℕ) x, ∀ a ∈ 𝒜 x,
      (Φ (K G.latticeDatum q μ) ^ j) a = ((q ^ μ x : ℂˣ) : ℂ) ^ j • a := fun μ j x a ha => by
    induction j with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hK μ x a ha, smul_smul, pow_succ]
  have hbin : ∀ μ n, LinearMap.mul' ℂ A ∘ₗ (Module.endTensorEndAlgHom.comp
      (Algebra.TensorProduct.map Φ Φ)) (Coalgebra.comul (R := ℂ) (binom G.latticeDatum q μ n)) =
        Φ (binom G.latticeDatum q μ n) ∘ₗ LinearMap.mul' ℂ A := fun μ n => by
    refine TensorProduct.ext (LinearMap.ext_of_iSup_eq_top h.iSup_eq_top fun x a ha =>
      LinearMap.ext_of_iSup_eq_top h.iSup_eq_top fun y b hb => ?_)
    change LinearMap.mul' ℂ A ((Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map Φ Φ))
      (Coalgebra.comul (R := ℂ) (binom G.latticeDatum q μ n)) (a ⊗ₜ b)) =
        Φ (binom G.latticeDatum q μ n) (a * b)
    rw [h2 μ n _ _ (h.mul_mem x y a ha b hb), comul_binom, map_sum, LinearMap.sum_apply, map_sum,
      map_add, qBinomialInt_add, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : (Φ (K G.latticeDatum q μ) ^ j) (Φ (binom G.latticeDatum q μ (n - j)) a) =
        (((q ^ μ x : ℂˣ) : ℂ) ^ j * qBinomialInt q (μ x) (n - j)) • a := by
      rw [h2 μ _ x a ha, map_smul, hKpow, smul_smul, mul_comm]
      exact ha
    have e2 : (Φ (K G.latticeDatum q (-μ)) ^ (n - j)) (Φ (binom G.latticeDatum q μ j) b) =
        ((((q ^ μ y)⁻¹ : ℂˣ) : ℂ) ^ (n - j) * qBinomialInt q (μ y) j) • b := by
      rw [h2 μ _ y b hb, map_smul, hKpow, smul_smul, mul_comm, AddMonoidHom.neg_apply, zpow_neg]
      exact hb
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, map_mul, map_mul, map_pow, map_pow,
      Module.End.mul_apply, Module.End.mul_apply, e1, e2, LinearMap.mul'_apply, smul_mul_smul_comm]
  have hres : ∀ u, LinearMap.mul' ℂ A ∘ₗ
      (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map Φ Φ))
        (Coalgebra.comul (R := ℂ) (ofRestricted G.latticeDatum q u)) =
        Φ (ofRestricted G.latticeDatum q u) ∘ₗ LinearMap.mul' ℂ A := fun u => by
    rw [h1, ← M.mul'_comp_act, ← CoalgHomClass.map_comp_comul_apply]
    generalize Coalgebra.comul (R := ℂ) u = t
    congr 1
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [TensorProduct.map_tmul]
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]
      exact congrArg Module.endTensorEndAlgHom (congrArg₂ (· ⊗ₜ ·) (h1 x) (h1 y))
  obtain ⟨τ, rfl⟩ := Bialgebra.ModuleAlgebra.exists_of_adjoin_eq_top Φ
    (adjoin_range_ofRestricted_union G.latticeDatum q)
    (by
      rintro _ (⟨u, rfl⟩ | ⟨μ, n, rfl⟩)
      · exact hres u
      · exact hbin μ n)
    (by
      rintro _ (⟨u, rfl⟩ | ⟨μ, n, rfl⟩)
      · rw [h1, M.act_one, CoalgHomClass.counit_comp_apply]
      · rw [h2 μ n 0 1 h.one_mem, counit_binom, map_zero, qBinomialInt_zero])
  exact ⟨τ, h1, h2⟩

end QuantumGroup.LusztigUq

end
