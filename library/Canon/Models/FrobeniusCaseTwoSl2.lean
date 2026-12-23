import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.RootLatticeGrading
import Canon.Models.FrobeniusQuotientSl2


noncomputable section

open scoped Matrix

namespace FrobeniusCaseTwoSl2

open QuantumGroup QuantumGroup.DrinfeldJimbo RootDatumSl2 DrinfeldJimboSl2 LusztigSl2
  FrobeniusQuotientSl2

theorem eval_X_inv : RatFunc.eval (RingHom.id ℚ) (2 : ℚ) (RatFunc.X⁻¹ : RatFunc ℚ) = 2⁻¹ := by
  have h := RatFunc.eval_mul (RingHom.id ℚ) (2 : ℚ) (X_mem_regularAt _)
    (X_inv_mem_regularAt two_ne_zero)
  rw [mul_inv_cancel₀ RatFunc.X_ne_zero, RatFunc.eval_one, RatFunc.eval_X] at h
  exact eq_inv_of_mul_eq_one_right h.symm

def weightSpace (μ : ℤ) : Submodule ℚ (Fin 2 → ℚ) where
  carrier := {m | (μ ≠ 1 → m 0 = 0) ∧ (μ ≠ -1 → m 1 = 0)}
  add_mem' := fun {a b} ha hb =>
    ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2 h, hb.2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := fun c m hm => ⟨fun h => by simp [hm.1 h], fun h => by simp [hm.2 h]⟩

theorem isDrinfeldJimboData_gramSl2 :
    sl2Base.IsDrinfeldJimboData sl2Symmetriser simpleRootEquiv gramSl2 gramSl2 1 := by
  have h : gramSl2 = sl2Base.drinfeldJimboGram sl2Symmetriser simpleRootEquiv := by
    ext i j
    simp only [RootPairing.Base.drinfeldJimboGram, Matrix.of_apply, RootPairing.pairing_same,
      sl2Symmetriser, Nat.cast_one, one_mul]
  rw [h]
  exact sl2Base.isDrinfeldJimboData_gram sl2Symmetriser simpleRootEquiv

theorem E_shift {μ : ℤ} {m : Fin 2 → ℚ} (hm : m ∈ weightSpace μ) :
    !![0, 1; 0, 0] *ᵥ m ∈ weightSpace (μ + 2) := by
  refine ⟨fun h => ?_, fun _ => ?_⟩
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hm.2 (by omega)
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem F_shift {μ : ℤ} {m : Fin 2 → ℚ} (hm : m ∈ weightSpace μ) :
    !![0, 0; 1, 0] *ᵥ m ∈ weightSpace (μ + -2) := by
  refine ⟨fun _ => ?_, fun h => ?_⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hm.1 (by omega)

theorem diag_shift (a b : ℚ) {μ : ℤ} {m : Fin 2 → ℚ} (hm : m ∈ weightSpace μ) :
    !![a, 0; 0, b] *ᵥ m ∈ weightSpace (μ + 0) := by
  rw [add_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm.1 h]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm.2 h]

theorem root_eq_two (α : sl2Base.support) : sl2.root α = 2 := by
  obtain rfl := eq_simpleRoot α
  norm_num [sl2, simpleRoot]

theorem cartanExponent_sl2 (μ : ℤ) (r : sl2Base.support →₀ ℤ) :
    sl2Base.cartanExponent sl2Symmetriser μ r = r simpleRoot * μ := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, Finsupp.add_apply, add_mul]
  | single α n =>
    obtain rfl := eq_simpleRoot α
    rw [RootPairing.Base.cartanExponent, LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_single, Finsupp.single_eq_same, sl2_coroot']
    simp [sl2Symmetriser, simpleRoot]

theorem diag_action {μ : ℤ} {m : Fin 2 → ℚ} (hm : m ∈ weightSpace μ) :
    !![2, 0; 0, 2⁻¹] *ᵥ m = ((twoUnit ^ (1 * μ) : ℚˣ) : ℚ) • m ∧
      !![2⁻¹, 0; 0, 2] *ᵥ m = ((twoUnit ^ (-1 * μ) : ℚˣ) : ℚ) • m := by
  have h2 : (twoUnit : ℚ) = 2 := rfl
  by_cases h1 : μ = 1
  · subst h1
    have hm1 : m 1 = 0 := hm.2 (by norm_num)
    refine ⟨?_, ?_⟩ <;>
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm1, h2]
  · by_cases h1' : μ = -1
    · subst h1'
      have hm0 : m 0 = 0 := hm.1 (by norm_num)
      refine ⟨?_, ?_⟩ <;>
      · funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm0, h2]
    · have hm0 : m 0 = 0 := hm.1 h1
      have hm1 : m 1 = 0 := hm.2 h1'
      refine ⟨?_, ?_⟩ <;>
      · funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm0, hm1]

theorem iSupIndep_weightSpace : iSupIndep weightSpace := by
  refine iSupIndep_def.2 fun μ => ?_
  let N : Submodule ℚ (Fin 2 → ℚ) :=
    { carrier := {m | (μ = 1 → m 0 = 0) ∧ (μ = -1 → m 1 = 0)}
      add_mem' := fun {a b} ha hb =>
        ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2 h, hb.2 h]⟩
      zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
      smul_mem' := fun c m hm => ⟨fun h => by simp [hm.1 h], fun h => by simp [hm.2 h]⟩ }
  refine Disjoint.mono_right (c := N) (iSup₂_le fun j hj m hm => ?_)
    (Submodule.disjoint_def.2 ?_)
  · exact ⟨fun h => hm.1 (h ▸ hj), fun h => hm.2 (h ▸ hj)⟩
  · intro m h1 h2
    funext i
    fin_cases i
    · by_cases h : μ = 1
      · exact h2.1 h
      · exact h1.1 h
    · by_cases h : μ = -1
      · exact h2.2 h
      · exact h1.2 h

theorem iSup_weightSpace : ⨆ μ, weightSpace μ = ⊤ := by
  refine eq_top_iff.2 fun m _ => ?_
  have hm : m = ![m 0, 0] + ![0, m 1] := by
    funext i
    fin_cases i <;> simp
  rw [hm]
  refine add_mem (Submodule.mem_iSup_of_mem 1 ⟨fun h => absurd rfl h, fun _ => rfl⟩)
    (Submodule.mem_iSup_of_mem (-1) ⟨fun _ => rfl, fun h => absurd rfl h⟩)

end FrobeniusCaseTwoSl2
