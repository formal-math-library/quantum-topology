import Canon.Models.EvaluationSl2
import Canon.Models.WeightShiftSl2


noncomputable section

open scoped Matrix

namespace RegimeSl2

open QuantumGroup QuantumGroup.DrinfeldJimbo RootDatumSl2 DrinfeldJimboSl2 LusztigSl2
  FrobeniusQuotientSl2 FrobeniusCaseTwoSl2 WeightShiftSl2 EvaluationSl2

variable {K : Type} [Field K] [Algebra ℚ K]

def weightSpaceK (K : Type) [Field K] (μ : ℤ) : Submodule K (Fin 2 → K) where
  carrier := {m | (μ ≠ 1 → m 0 = 0) ∧ (μ ≠ -1 → m 1 = 0)}
  add_mem' := fun {a b} ha hb =>
    ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2 h, hb.2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := fun c m hm => ⟨fun h => by simp [hm.1 h], fun h => by simp [hm.2 h]⟩

omit [Algebra ℚ K] in
theorem iSupIndep_weightSpaceK : iSupIndep (weightSpaceK K) := by
  refine iSupIndep_def.2 fun μ => ?_
  let N : Submodule K (Fin 2 → K) :=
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

omit [Algebra ℚ K] in
theorem iSup_weightSpaceK : ⨆ μ, weightSpaceK K μ = ⊤ := by
  refine eq_top_iff.2 fun m _ => ?_
  have hm : m = ![m 0, 0] + ![0, m 1] := by
    funext i
    fin_cases i <;> simp
  rw [hm]
  refine add_mem (Submodule.mem_iSup_of_mem 1 ⟨fun h => absurd rfl h, fun _ => rfl⟩)
    (Submodule.mem_iSup_of_mem (-1) ⟨fun _ => rfl, fun h => absurd rfl h⟩)

omit [Algebra ℚ K] in
theorem mem_weightSpaceK_iff {μ : ℤ} {m : Fin 2 → K} :
    m ∈ weightSpaceK K μ ↔ ∀ j, m j ≠ 0 → μ = wt j := by
  constructor
  · intro hm j hj
    fin_cases j
    · by_contra h
      exact hj (hm.1 h)
    · by_contra h
      exact hj (hm.2 h)
  · intro h
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · by_contra h0
      exact h1 (h 0 h0)
    · by_contra h0
      exact h1 (h 1 h0)

omit [Algebra ℚ K] in
theorem mulVec_mem_weightSpaceK {n μ : ℤ} {M : Matrix (Fin 2) (Fin 2) K}
    (hM : M ∈ degreeMatrices K n) {m : Fin 2 → K} (hm : m ∈ weightSpaceK K μ) :
    M *ᵥ m ∈ weightSpaceK K (μ + 2 * n) := by
  rw [mem_weightSpaceK_iff] at hm ⊢
  intro i hi
  simp only [Matrix.mulVec, dotProduct] at hi
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have h1 := hM i j (left_ne_zero_of_mul hj)
  have h2 := hm j (right_ne_zero_of_mul hj)
  omega

theorem eval_X_invK (ζ : Kˣ) :
    RatFunc.eval (algebraMap ℚ K) (ζ : K) (RatFunc.X⁻¹ : RatFunc ℚ) = (ζ : K)⁻¹ := by
  have h := RatFunc.eval_mul (algebraMap ℚ K) (ζ : K) (X_mem_regularAtK (ζ : K))
    (X_inv_mem_regularAtK ζ.ne_zero)
  rw [mul_inv_cancel₀ RatFunc.X_ne_zero, RatFunc.eval_one, RatFunc.eval_X] at h
  exact eq_inv_of_mul_eq_one_right h.symm

omit [Algebra ℚ K] in
theorem diag_actionK (ζ : Kˣ) {μ : ℤ} {m : Fin 2 → K} (hm : m ∈ weightSpaceK K μ) :
    !![(ζ : K), 0; 0, (ζ : K)⁻¹] *ᵥ m = ((ζ ^ (1 * μ) : Kˣ) : K) • m ∧
      !![(ζ : K)⁻¹, 0; 0, (ζ : K)] *ᵥ m = ((ζ ^ (-1 * μ) : Kˣ) : K) • m := by
  by_cases h1 : μ = 1
  · subst h1
    have hm1 : m 1 = 0 := hm.2 (by norm_num)
    refine ⟨?_, ?_⟩ <;>
    · funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm1]
  · by_cases h1' : μ = -1
    · subst h1'
      have hm0 : m 0 = 0 := hm.1 (by norm_num)
      refine ⟨?_, ?_⟩ <;>
      · funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm0]
    · have hm0 : m 0 = 0 := hm.1 h1
      have hm1 : m 1 = 0 := hm.2 h1'
      refine ⟨?_, ?_⟩ <;>
      · funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm0, hm1]

end RegimeSl2
