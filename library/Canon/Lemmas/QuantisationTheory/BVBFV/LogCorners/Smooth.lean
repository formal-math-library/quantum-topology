/-
Forms that are smooth up to the corners of the compactified configurations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates

/-!
# Smooth forms on compactified configurations have logarithmic corners

A form of a term may extend smoothly to the compactified configurations, with no logarithm.  Such
forms have logarithmic corners, so the integrals of their wedges with fields are regular
functionals.  At one point there is no cluster, and the two classes of forms agree.

## Main results

* `QuantisationTheory.BVBFV.hasLogarithmicCorners_of_isSmoothOnCompactification`: smooth forms have
  logarithmic corners.
* `QuantisationTheory.BVBFV.hasLogarithmicCorners_iff_isSmoothOnCompactification`: at one point there are no
  others.
* `QuantisationTheory.BVBFV.isLogSum_of_isSmoothOnCompactification`: sums of integrals of smooth
  forms are regular functionals.
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {k : ℕ}

/-- The monomial without logarithms is one. -/
theorem logarithmicMonomial_zero {D m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin D)) :
    logarithmicMonomial x 0 = 1 :=
  Finset.prod_eq_one fun _ _ => pow_zero _

/-- At one point at most every monomial is one: there is no cluster. -/
theorem logarithmicMonomial_of_le_one {D m : ℕ} (hm : m ≤ 1)
    (x : Fin m → EuclideanSpace ℝ (Fin D)) (p : Finset (Fin m) → ℕ) :
    logarithmicMonomial x p = 1 := by
  refine Finset.prod_eq_one fun S hS => absurd (Finset.mem_filter.1 hS).2 ?_
  have := S.card_le_univ
  rw [Fintype.card_fin] at this
  omega

/-- A form that extends smoothly has logarithmic corners. -/
theorem hasLogarithmicCorners_of_isSmoothOnCompactification {t : CornerTerm n N k}
    (ht : IsSmoothOnCompactification t.kernel) : t.HasLogarithmicCorners := by
  intro D ε h₁ h₂ h₃
  obtain ⟨Θ, hΘ, h⟩ := ht D ε h₁ h₂ h₃
  refine ⟨1, fun _ => 0, fun _ => Θ, fun _ => hΘ, fun y hy w => ?_⟩
  simp [logarithmicMonomial_zero, h y hy w]

/-- At one point at most a form has logarithmic corners exactly when it extends smoothly. -/
theorem hasLogarithmicCorners_iff_isSmoothOnCompactification {t : CornerTerm n N k}
    (ht : t.points ≤ 1) : t.HasLogarithmicCorners ↔ IsSmoothOnCompactification t.kernel := by
  refine ⟨fun h D ε h₁ h₂ h₃ => ?_, hasLogarithmicCorners_of_isSmoothOnCompactification⟩
  obtain ⟨J, p, Θ, hΘ, h'⟩ := h D ε h₁ h₂ h₃
  refine ⟨fun z => ∑ j, Θ j z, ContDiff.sum fun j _ => hΘ j, fun y hy w => ?_⟩
  rw [h' y hy w]
  simp only [logarithmicMonomial_of_le_one ht, one_mul, blowupPullback,
    ContinuousAlternatingMap.sum_apply]

variable [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}

/-- Finite sums of integrals of forms that extend smoothly, wedged with the fields, are regular
functionals. -/
theorem isLogSum_of_isSmoothOnCompactification {oN : Manifold.Orientation (𝓡 n) N}
    {c : Fin k → WordKind ι} {Φ : FieldFunction n N aPart c}
    (ts : List (CornerTerm n N k))
    (hts : ∀ t ∈ ts, t.IsSmooth ∧ IsSmoothOnCompactification t.kernel ∧
      ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        IsConfigurationIntegrable (emptyOrientation n) oN
          (t.integrand (fun a => (c a).inDegree (q a)) β))
    (hΦ : ∀ q β, Φ q β = (ts.map fun t => t.value oN c q β).sum) :
    IsLogSum oN c Φ :=
  ⟨ts, fun t ht => ⟨(hts t ht).1, hasLogarithmicCorners_of_isSmoothOnCompactification (hts t ht).2.1,
    (hts t ht).2.2⟩, hΦ⟩

end QuantisationTheory.BVBFV

end
