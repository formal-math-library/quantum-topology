/-
Two contracted forms multiplied, and integrals of them inside products.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Contraction
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Products of two contracted forms

Up to a sign, the product of forms contracted with the frames of two second factors is the product
of the uncontracted forms on the three frames together.  A bilinear value at two integrals is
bounded by the iterated integral of its absolute values.

## Main results

* `QuantisationTheory.BVBFV.abs_wedgeValue_contraction_le`
* `QuantisationTheory.BVBFV.enorm_apply_setIntegral_le`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set
open scoped ENNReal
open _root_.BVBFV (HomForm degreeSum wedgeValue wedgeForm degreeSum_append)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Rearranging the factors changes the product by a sign. -/
theorem exists_sign_wedgeValue_perm {l l' : List (HomForm V)} (h : l.Perm l') :
    degreeSum l = degreeSum l' ∧ ∃ s : ℝ, |s| = 1 ∧
      ∀ (N : ℕ) (w : Fin N → V), wedgeValue l w = s * wedgeValue l' w := by
  induction h with
  | nil => exact ⟨rfl, 1, abs_one, fun N w => (one_mul _).symm⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨hd, s, hs, hw⟩ := ih
    exact ⟨congrArg (a.1 + ·) hd, s, hs,
      fun N w => _root_.BVBFV.wedgeValue_cons_congr a hd hw w⟩
  | @swap a b l =>
    refine ⟨?_, (-1) ^ (b.1 * a.1), by simp,
      fun N w => _root_.BVBFV.wedgeValue_swap b a l w⟩
    simp only [degreeSum]
    omega
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨hd₁, s, hs, hw⟩ := ih₁
    obtain ⟨hd₂, t, ht, hw'⟩ := ih₂
    exact ⟨hd₁.trans hd₂, s * t, by rw [abs_mul, hs, ht, one_mul],
      fun N w => by rw [hw, hw', mul_assoc]⟩

/-- Rearranging the factors keeps the absolute value of the product. -/
theorem abs_wedgeValue_perm {l l' : List (HomForm V)} (h : l.Perm l') {N : ℕ} (w : Fin N → V) :
    |wedgeValue l w| = |wedgeValue l' w| := by
  obtain ⟨-, s, hs, hw⟩ := exists_sign_wedgeValue_perm h
  rw [hw, abs_mul, hs, one_mul]

variable {E F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {p a b r₁ r₂ : ℕ}

/-- **A product of two contracted forms is bounded by the uncontracted product** on the three
frames. -/
theorem abs_wedgeValue_contraction_le (l₀ : List (HomForm E)) (l₁ : List (HomForm (E × F₁)))
    (l₂ : List (HomForm (E × F₂))) (hp : degreeSum l₀ + a + b = p) (v : Fin p → E)
    (w₁ : Fin r₁ → F₁) (w₂ : Fin r₂ → F₂) :
    |wedgeValue (l₀ ++ [⟨a, secondSlot (wedgeForm (a + r₁) l₁) w₁⟩,
        ⟨b, secondSlot (wedgeForm (b + r₂) l₂) w₂⟩]) v| ≤
      |wedgeValue (l₀.map (·.comp ((ContinuousLinearMap.fst ℝ E F₁).comp
          (ContinuousLinearMap.fst ℝ (E × F₁) F₂))) ++
        (l₁.map (·.comp (ContinuousLinearMap.fst ℝ (E × F₁) F₂)) ++
          l₂.map (·.comp ((ContinuousLinearMap.fst ℝ E F₁).prodMap
            (ContinuousLinearMap.id ℝ F₂))))) (pairFrame (pairFrame v w₁) w₂)| := by
  have hzero : ∀ (q r : ℕ) {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (l : List (HomForm (E × F))) (w : Fin r → F), degreeSum l ≠ q + r →
      secondSlot (wedgeForm (q + r) l) w = (0 : E [⋀^Fin q]→L[ℝ] ℝ) := fun q r F _ _ l w h => by
    rw [show wedgeForm (q + r) l = 0 from dif_neg h]
    ext x
    simp [secondSlot]
  by_cases h₁ : degreeSum l₁ = a + r₁
  swap
  · rw [hzero a r₁ l₁ w₁ h₁, _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := a) (by simp)]
    simp
  set fst₁ := ContinuousLinearMap.fst ℝ E F₁
  set fst₂ := ContinuousLinearMap.fst ℝ (E × F₁) F₂
  set β := secondSlot (wedgeForm (b + r₂) l₂) w₂
  set α := secondSlot (wedgeForm (a + r₁) l₁) w₁
  set B := fst₁.prodMap (ContinuousLinearMap.id ℝ F₂)
  have hmap : l₀.map (·.comp (fst₁.comp fst₂)) ++
      (l₁.map (·.comp fst₂) ++ l₂.map (·.comp B)) =
      (l₀.map (·.comp fst₁) ++ l₁).map (·.comp fst₂) ++ l₂.map (·.comp B) := by
    rw [List.map_append, List.map_map, List.append_assoc]
    rfl
  have hdeg : degreeSum (l₀.map (·.comp fst₁) ++ l₁) + b = p + r₁ := by
    have hm : degreeSum (l₀.map (·.comp fst₁)) = degreeSum l₀ :=
      _root_.BVBFV.degreeSum_map_compContinuousLinearMap _ _
    rw [degreeSum_append, hm, h₁]
    omega
  have hβ : secondSlot (wedgeForm (b + r₂) (l₂.map (·.comp B))) w₂ =
      β.compContinuousLinearMap fst₁ := by
    rw [show wedgeForm (b + r₂) (l₂.map (·.comp B)) =
        (wedgeForm (b + r₂) l₂).compContinuousLinearMap B from ContinuousAlternatingMap.ext fun x => by
      rw [_root_.BVBFV.wedgeForm_apply, _root_.BVBFV.wedgeValue_map_comp,
        ← _root_.BVBFV.wedgeForm_apply]
      rfl, secondSlot_compContinuousLinearMap]
    rfl
  have hperm : ((l₀.map (·.comp fst₁) ++ l₁) ++
      [(⟨b, β.compContinuousLinearMap fst₁⟩ : HomForm (E × F₁))]).Perm
      ((l₀ ++ [(⟨b, β⟩ : HomForm E)]).map (·.comp fst₁) ++ l₁) := by
    rw [List.map_append, List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left _
  rw [hmap, wedgeValue_map_fst_append _ _ hdeg, hβ, abs_wedgeValue_perm hperm,
    wedgeValue_map_fst_append (q := a) _ _
      (by rw [degreeSum_append]; simp [degreeSum]; omega), List.append_assoc]
  exact le_of_eq (abs_wedgeValue_perm ((List.Perm.swap _ _ []).append_left l₀) _)

/-- **A bilinear value at two integrals** is bounded by the iterated integral of its absolute
values. -/
theorem enorm_apply_setIntegral_le {U₁ U₂ V₁ V₂ : Type*} [MeasurableSpace U₁] [MeasurableSpace U₂]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂]
    [NormedSpace ℝ V₂] [CompleteSpace V₂] (B : V₁ →L[ℝ] V₂ →L[ℝ] ℝ) {μ₁ : Measure U₁}
    {μ₂ : Measure U₂} (f₁ : U₁ → V₁) (f₂ : U₂ → V₂) :
    ‖B (∫ u, f₁ u ∂μ₁) (∫ u, f₂ u ∂μ₂)‖ₑ ≤ ∫⁻ u₁, ∫⁻ u₂, ‖B (f₁ u₁) (f₂ u₂)‖ₑ ∂μ₂ ∂μ₁ := by
  by_cases h₁ : Integrable f₁ μ₁
  swap; · simp [integral_undef h₁]
  by_cases h₂ : Integrable f₂ μ₂
  swap; · simp [integral_undef h₂]
  have hB : B (∫ u, f₁ u ∂μ₁) (∫ u, f₂ u ∂μ₂) = ∫ u₁, B (f₁ u₁) (∫ u, f₂ u ∂μ₂) ∂μ₁ :=
    ((B.flip (∫ u, f₂ u ∂μ₂)).integral_comp_comm h₁).symm
  rw [hB]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun u₁ => ?_)
  rw [← (B (f₁ u₁)).integral_comp_comm h₂]
  exact enorm_integral_le_lintegral_enorm _

end QuantisationTheory.BVBFV
