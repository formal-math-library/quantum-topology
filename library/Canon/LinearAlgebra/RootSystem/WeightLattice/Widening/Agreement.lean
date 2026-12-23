import Canon.LinearAlgebra.RootSystem.WeightLattice


namespace LieModule

section Field

variable {R L M : Type*} [Field R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

theorem weightMultiplicity_eq_zero_of_weightSpace_eq_bot (μ : Module.Dual R L)
    (h : weightSpace M μ = ⊥) : weightMultiplicity R L M μ = 0 := by
  have : Subsingleton (weightSpace M μ) := by
    rw [h]
    infer_instance
  exact Module.finrank_zero_of_subsingleton

theorem weightMultiplicity_eq_rank_weightSpace (μ : Module.Dual R L)
    [Module.Finite R (weightSpace M μ)] :
    (weightMultiplicity R L M μ : Cardinal) = Module.rank R (weightSpace M μ) :=
  Module.finrank_eq_rank R (weightSpace M μ)

theorem weightMultiplicity_eq_rank_weightSpace_of_finite [Module.Finite R M]
    (μ : Module.Dual R L) :
    (weightMultiplicity R L M μ : Cardinal) = Module.rank R (weightSpace M μ) :=
  weightMultiplicity_eq_rank_weightSpace μ

theorem weightMultiplicity_eq_zero_iff_of_finite (μ : Module.Dual R L)
    [Module.Finite R (weightSpace M μ)] :
    weightMultiplicity R L M μ = 0 ↔ weightSpace M μ = ⊥ := by
  rw [weightMultiplicity, ← LieSubmodule.toSubmodule_eq_bot]
  exact Submodule.finrank_eq_zero

theorem weightMultiplicity_eq_zero_of_not_finite (μ : Module.Dual R L)
    (h : ¬ Module.Finite R (weightSpace M μ)) : weightMultiplicity R L M μ = 0 :=
  Module.finrank_of_not_finite h

theorem weightMultiplicity_eq_zero_iff (μ : Module.Dual R L) :
    weightMultiplicity R L M μ = 0 ↔
      weightSpace M μ = ⊥ ∨ ¬ Module.Finite R (weightSpace M μ) := by
  by_cases hf : Module.Finite R (weightSpace M μ)
  · simp only [hf, not_true_eq_false, or_false]
    exact weightMultiplicity_eq_zero_iff_of_finite μ
  · simp only [hf, not_false_eq_true, or_true, iff_true]
    exact weightMultiplicity_eq_zero_of_not_finite μ hf

theorem weightSpace_zero_eq_top_of_isTrivial [IsTrivial L M] :
    weightSpace M ((0 : Module.Dual R L) : L → R) = ⊤ :=
  eq_top_iff.2 fun m _ => (mem_weightSpace _ m).2 fun x => by simp [trivial_lie_zero]

theorem weightSpace_eq_bot_of_isTrivial [IsTrivial L M] (μ : Module.Dual R L) (hμ : μ ≠ 0) :
    weightSpace M μ = ⊥ := by
  obtain ⟨x, hx⟩ : ∃ x, μ x ≠ 0 := not_forall.1 fun h => hμ (LinearMap.ext h)
  refine eq_bot_iff.2 fun m hm => ?_
  have h := (mem_weightSpace _ m).1 hm x
  rw [trivial_lie_zero, eq_comm, smul_eq_zero] at h
  exact (LieSubmodule.mem_bot m).2 (h.resolve_left hx)

theorem weightMultiplicity_zero_eq_zero_of_isTrivial_of_not_finite [IsTrivial L M]
    (hM : ¬ Module.Finite R M) :
    weightSpace M ((0 : Module.Dual R L) : L → R) = ⊤ ∧
      weightMultiplicity R L M 0 = 0 ∧
      ∀ μ : Module.Dual R L, μ ≠ 0 → weightSpace M μ = ⊥ ∧ weightMultiplicity R L M μ = 0 := by
  have htop := weightSpace_zero_eq_top_of_isTrivial (R := R) (L := L) (M := M)
  refine ⟨htop, weightMultiplicity_eq_zero_of_not_finite _ fun hf => hM ?_, fun μ hμ => ?_⟩
  · have e : (weightSpace M ((0 : Module.Dual R L) : L → R) : Submodule R M) = ⊤ := by
      rw [htop, LieSubmodule.top_toSubmodule]
    have : Module.Finite R (⊤ : Submodule R M) := by
      rw [← e]
      exact hf
    exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)
  · have hb := weightSpace_eq_bot_of_isTrivial (M := M) μ hμ
    exact ⟨hb, weightMultiplicity_eq_zero_of_weightSpace_eq_bot μ hb⟩

theorem weightMultiplicity_zero_trivialLieModule_polynomial (L : Type*) [LieRing L]
    [LieAlgebra ℚ L] :
    weightSpace (TrivialLieModule ℚ L (Polynomial ℚ)) ((0 : Module.Dual ℚ L) : L → ℚ) = ⊤ ∧
      weightMultiplicity ℚ L (TrivialLieModule ℚ L (Polynomial ℚ)) 0 = 0 ∧
      ∀ μ : Module.Dual ℚ L, μ ≠ 0 →
        weightSpace (TrivialLieModule ℚ L (Polynomial ℚ)) μ = ⊥ ∧
          weightMultiplicity ℚ L (TrivialLieModule ℚ L (Polynomial ℚ)) μ = 0 :=
  weightMultiplicity_zero_eq_zero_of_isTrivial_of_not_finite
    (Polynomial.not_finite (R := ℚ))

end Field

end LieModule
