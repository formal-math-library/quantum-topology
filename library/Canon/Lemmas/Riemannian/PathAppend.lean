/-
Paths of class C¹ one after the other.
-/
import Mathlib.Geometry.Manifold.Riemannian.PathELength

/-!
# Appending paths

Two paths of class `C¹` with a common end point, run one after the other at speeds that vanish
where they meet, give one whose image is the union of theirs and whose length is at most the sum.

* `Manifold.exists_contMDiffOn_append`: the path.
-/

open Set
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
  {γ₁ γ₂ : ℝ → M}

omit [∀ x : M, ENorm (TangentSpace I x)] [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)] in
/-- A path reparametrised by a smooth monotone change of parameter onto `[0, 1]` is `C¹`. -/
private theorem contMDiff_comp_smoothTransition (h : ContMDiffOn 𝓘(ℝ) I 1 γ₁ (Icc 0 1)) (c : ℝ) :
    ContMDiff 𝓘(ℝ) I 1 (γ₁ ∘ fun t => Real.smoothTransition (3 * t - c)) := by
  rw [← contMDiffOn_univ]
  refine h.comp ?_ fun t _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rw [contMDiffOn_univ, contMDiff_iff_contDiff]
  fun_prop

/-- Its length is that of the path. -/
private theorem pathELength_comp_smoothTransition (h : ContMDiffOn 𝓘(ℝ) I 1 γ₁ (Icc 0 1))
    {a b c : ℝ} (hab : a ≤ b) (ha : 3 * a ≤ c) (hb : c + 1 ≤ 3 * b) :
    pathELength I (γ₁ ∘ fun t => Real.smoothTransition (3 * t - c)) a b =
      pathELength I γ₁ 0 1 := by
  have h0 : Real.smoothTransition (3 * a - c) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : Real.smoothTransition (3 * b - c) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [pathELength_comp_of_monotoneOn hab, h0, h1]
  · exact (Real.smoothTransition.monotone.comp fun x y hxy => by linarith).monotoneOn _
  · exact (ContDiff.contDiffOn (n := 1) (by fun_prop)).differentiableOn one_ne_zero
  · rw [h0, h1]
    exact h.mdifferentiableOn one_ne_zero

/-- **One path after the other.** -/
theorem exists_contMDiffOn_append (h₁ : ContMDiffOn 𝓘(ℝ) I 1 γ₁ (Icc 0 1))
    (h₂ : ContMDiffOn 𝓘(ℝ) I 1 γ₂ (Icc 0 1)) (h : γ₁ 1 = γ₂ 0) :
    ∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1) ∧ γ 0 = γ₁ 0 ∧ γ 1 = γ₂ 1 ∧
      γ '' Icc 0 1 ⊆ γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1 ∧
      pathELength I γ 0 1 ≤ pathELength I γ₁ 0 1 + pathELength I γ₂ 0 1 := by
  set σ : ℝ → ℝ → ℝ := fun c t => Real.smoothTransition (3 * t - c)
  have hmem : ∀ c t, σ c t ∈ Icc (0 : ℝ) 1 := fun c t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hend : ∀ {t : ℝ}, 1 / 3 ≤ t → σ 0 t = 1 := fun {t} ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hstart : ∀ {t : ℝ}, t ≤ 2 / 3 → σ 2 t = 0 := fun {t} ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hnear : γ₁ ∘ σ 0 =ᶠ[𝓝 (1 / 2 : ℝ)] γ₂ ∘ σ 2 := by
    filter_upwards [Icc_mem_nhds (by norm_num : (1 : ℝ) / 3 < 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 2 / 3)] with t ht
    simp only [Function.comp_apply, hend ht.1, hstart ht.2, h]
  classical
  refine ⟨piecewise (Iic (1 / 2)) (γ₁ ∘ σ 0) (γ₂ ∘ σ 2),
    (ContMDiff.piecewise_Iic (contMDiff_comp_smoothTransition h₁ 0)
      (contMDiff_comp_smoothTransition h₂ 2) hnear).contMDiffOn, ?_, ?_, ?_, ?_⟩
  · simp [σ, Real.smoothTransition.zero]
  · have : σ 2 1 = 1 := by simp only [σ]; norm_num [Real.smoothTransition.one]
    rw [piecewise_eq_of_notMem _ _ _ (by norm_num)]
    simp [this]
  · rintro _ ⟨t, -, rfl⟩
    by_cases ht : t ∈ Iic (1 / 2 : ℝ)
    · rw [piecewise_eq_of_mem _ _ _ ht]
      exact .inl ⟨_, hmem 0 t, rfl⟩
    · rw [piecewise_eq_of_notMem _ _ _ ht]
      exact .inr ⟨_, hmem 2 t, rfl⟩
  · rw [← pathELength_add (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)]
    refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
    · rw [← pathELength_comp_smoothTransition h₁ (a := 0) (b := 1 / 2) (c := 0) (by norm_num)
        (by norm_num) (by norm_num)]
      exact pathELength_congr fun t ht => piecewise_eq_of_mem _ _ _ ht.2
    · rw [← pathELength_comp_smoothTransition h₂ (a := 1 / 2) (b := 1) (c := 2) (by norm_num)
        (by norm_num) (by norm_num)]
      exact pathELength_congr_Ioo fun t ht => piecewise_eq_of_notMem _ _ _ (not_le.2 ht.1)

end Manifold

end
