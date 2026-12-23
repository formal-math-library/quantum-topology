/-
Cutting off locally defined forms.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Atlas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutoffs of locally defined forms

A smooth family of fields of forms on the set where a smooth function `g` compatible with the
transitions is positive extends to a global form that agrees with it where `g > ε`: multiply it
by a smooth function of `g` that vanishes for `g < ε / 2`.

## Main results

* `HodgeRiemann.ChartAtlas.exists_isGlobal_extD_eq`: the extension and its derivative.
-/

open Filter
open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann.ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d)

/-- Forms given on the set where a function is positive extend to global forms with the same
exterior derivative where the function is larger than `ε`. -/
theorem exists_isGlobal_extD_eq {g : ι → (Fin d → ℂ) → ℝ} (hg : ∀ σ, ContDiff ℝ ∞ (g σ))
    (hgt : ∀ σ τ, ∀ z ∈ X.dom σ τ, g τ (X.trans σ τ z) = g σ z)
    {α : ι → (Fin d → ℂ) → Form d} (hα : ∀ σ, ContDiffOn ℝ ∞ (α σ) {z | 0 < g σ z})
    (hαt : ∀ σ τ, ∀ z ∈ X.dom σ τ, 0 < g σ z →
      Form.pullback (fderiv ℝ (X.trans σ τ) z).toLinearMap (α τ (X.trans σ τ z)) = α σ z)
    {k : ℕ} (hk : ∀ σ z, 0 < g σ z → α σ z ∈ Form.gr d k) {ε : ℝ} (hε : 0 < ε) :
    ∃ β, X.IsGlobal β ∧ β ∈ gr k ∧ ∀ σ z, ε < g σ z → extD β σ z = extD α σ z := by
  set χ : ι → (Fin d → ℂ) → ℝ := fun σ z => Real.smoothTransition ((2 * g σ z - ε) / ε) with hχ
  have hχ0 : ∀ σ z, g σ z ≤ ε / 2 → χ σ z = 0 := fun σ z h =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hχ1 : ∀ σ z, ε < g σ z → χ σ z = 1 := fun σ z h =>
    Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith))
  have hpos : ∀ σ z, χ σ z ≠ 0 → 0 < g σ z := fun σ z h =>
    lt_of_lt_of_le (half_pos hε) (not_le.1 fun h' => h (hχ0 σ z h')).le
  refine ⟨fun σ z => χ σ z • α σ z, ⟨fun σ => ?_, fun σ τ z hz => ?_⟩, fun σ z => ?_,
    fun σ z h => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases h : g σ z < ε / 2
    · refine (contDiffAt_const (c := (0 : Form d))).congr_of_eventuallyEq ?_
      filter_upwards [((hg σ).continuous.tendsto z).eventually_lt_const h] with y hy
      simp [hχ0 σ y hy.le]
    · have hz : 0 < g σ z := by linarith [not_lt.1 h]
      exact ((Real.smoothTransition.contDiff.comp
          ((((hg σ).const_smul (2 : ℝ)).sub contDiff_const).div_const ε)).contDiffAt).smul
        ((hα σ).contDiffAt ((isOpen_lt continuous_const (hg σ).continuous).mem_nhds hz))
  · change Form.pullback _ (χ τ _ • _) = χ σ z • α σ z
    rw [map_smul, show χ τ (X.trans σ τ z) = χ σ z by simp only [hχ, hgt σ τ z hz]]
    by_cases h : χ σ z = 0
    · rw [h, zero_smul, zero_smul]
    · rw [hαt σ τ z hz (hpos σ z h)]
  · by_cases h : χ σ z = 0
    · simp only [h, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (hk σ z (hpos σ z h))
  · have heq : (fun y => χ σ y • α σ y) =ᶠ[𝓝 z] α σ := by
      filter_upwards [((hg σ).continuous.tendsto z).eventually_const_lt h] with y hy
      rw [hχ1 σ y hy, one_smul]
    simp only [extD, Form.extD, heq.fderiv_eq]

end HodgeRiemann.ChartAtlas
