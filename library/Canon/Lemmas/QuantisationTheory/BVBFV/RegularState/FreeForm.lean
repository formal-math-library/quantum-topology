/-
Integrals over points without a field of smooth forms on compactified configurations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Pushforward

/-!
# Integrals over points without a field

A form on configurations of distinct points of a closed manifold is a **free form** when it is a
sum of integrals over further points of forms smooth on the compactified configurations.  The
further points carry no field in a functional with this form as kernel.  Free forms have
logarithmic corners.

## Main definitions

* `QuantisationTheory.BVBFV.IsFreeForm`: these forms.

## Main results

* `QuantisationTheory.BVBFV.IsFreeForm.isLogForm`: they have logarithmic corners.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

section Definition

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)

/-- The sums of integrals over further points of forms smooth on the compactified
configurations. -/
inductive IsFreeForm :
    ∀ {m r : ℕ}, ((Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ) → Prop
  /-- A form smooth on the compactified configurations. -/
  | smooth {m r : ℕ} {κ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} :
      IsSmoothOnCompactification κ → IsFreeForm κ
  /-- A sum. -/
  | add {m r : ℕ} {κ κ' : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} :
      IsFreeForm κ → IsFreeForm κ' → IsFreeForm (κ + κ')
  /-- An integral over the last point. -/
  | integral {m r : ℕ} {κ : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ} :
      IsFreeForm κ → IsFreeForm (lastPointIntegral oN κ)
  /-- The same form at distinct points. -/
  | congr {m r : ℕ} {κ κ' : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} :
      (∀ y, Injective y → κ' y = κ y) → IsFreeForm κ → IsFreeForm κ'

end Definition

variable {oN : Manifold.Orientation (𝓡 n) N}

/-- A smooth form on the compactified configurations has logarithmic corners. -/
theorem isLogForm_of_isSmoothOnCompactification [T2Space N] [CompactSpace N] {m r : ℕ}
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (h : IsSmoothOnCompactification κ) :
    IsLogForm κ := by
  have hc : (formTerm κ).HasLogarithmicCorners := fun D ε h₁ h₂ h₃ => by
    obtain ⟨Θ, hΘ, hv⟩ := h D ε h₁ h₂ h₃
    refine ⟨1, fun _ => 0, fun _ => Θ, fun _ => hΘ, fun y hy w => ?_⟩
    rw [Fin.sum_univ_one, show logarithmicMonomial (ε ∘ y) 0 = 1 from
      Finset.prod_eq_one fun _ _ => pow_zero _, one_mul]
    exact hv y hy w
  exact ⟨isSmooth_of_hasLogarithmicCorners hc, hc⟩

/-- Logarithmic corners are seen at distinct points. -/
theorem IsLogForm.congr {m r : ℕ}
    {κ κ' : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ}
    (hκ : IsLogForm κ) (h : ∀ y, Injective y → κ' y = κ y) : IsLogForm κ' := by
  refine ⟨fun c => (hκ.1 c).congr fun u hu => ?_, fun D ε h₁ h₂ h₃ => ?_⟩
  · exact congrArg (fun a : PowerVector n m [⋀^Fin r]→L[ℝ] ℝ =>
      a.compContinuousLinearMap _) (h _ hu.2)
  · obtain ⟨J, p, Θ, hΘ, he⟩ := hκ.2 D ε h₁ h₂ h₃
    refine ⟨J, p, Θ, hΘ, fun y hy w => (congrArg (fun a : PowerVector n m [⋀^Fin r]→L[ℝ] ℝ =>
      a w) (h y hy)).trans (he y hy w)⟩

/-- **Free forms have logarithmic corners.** -/
theorem IsFreeForm.isLogForm [T2Space N] [CompactSpace N] {m r : ℕ}
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (hκ : IsFreeForm oN κ) :
    IsLogForm κ := by
  induction hκ with
  | smooth h => exact isLogForm_of_isSmoothOnCompactification h
  | add _ _ h h' => exact h.add h'
  | integral _ h => exact isLogForm_lastPointIntegral oN h
  | congr he _ h => exact h.congr he

end QuantisationTheory.BVBFV

end
