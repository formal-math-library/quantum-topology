/-
The functionals given by smooth forms with a field at every point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.PlacedTerms
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.TopTerms

/-!
# Smooth forms with a field at every point

Fields at different points with disjoint supports see the form of a functional.  So a combination of
functionals given by forms smooth on the compactified configurations, in which every point carries a
field, is given on such fields by one smooth form.

## Main definitions

* `QuantisationTheory.BVBFV.smoothSpan`: the functionals given by smooth forms with a field at every
  point.

## Main results

* `QuantisationTheory.BVBFV.exists_smooth_of_mem_smoothSpan`: **separated fields see a smooth form.**

This file contains lemmas and auxiliary definitions only.
-/

open Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}

/-- The span of the functionals given by forms smooth on the compactified configurations with a
field at every point. -/
def smoothSpan (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι) :
    Submodule ℂ (FieldFunction n N aPart c) :=
  Submodule.span ℂ {Φ | ∃ (m d : ℕ) (p : Fin k → Fin m)
    (κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ), Surjective p ∧
      IsSmoothOnCompactification κ ∧ Φ = placedValue oN p κ c}

variable {oN : Manifold.Orientation (𝓡 n) N} {c : Fin k → WordKind ι}

/-- **Separated fields see a smooth form**, the real and the imaginary part of one. -/
theorem exists_smooth_of_mem_smoothSpan {Φ : FieldFunction n N aPart c} (hΦ : Φ ∈ smoothSpan oN c)
    (d : ℕ) : ∃ κ κ' : (Fin k → N) → PowerVector n k [⋀^Fin d]→L[ℝ] ℝ,
      IsSmoothOnCompactification κ ∧ IsSmoothOnCompactification κ' ∧
      ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        AreSeparated id (fun a => (β a).1) → d + ∑ a, q a = k * n →
          Φ q β = placedValue oN id κ c q β + Complex.I * placedValue oN id κ' c q β := by
  have h0 : IsSmoothOnCompactification (0 : (Fin k → N) → PowerVector n k [⋀^Fin d]→L[ℝ] ℝ) :=
    fun _ _ _ _ _ => ⟨0, contDiff_const, fun _ _ _ => rfl⟩
  have hlog : ∀ {κ : (Fin k → N) → PowerVector n k [⋀^Fin d]→L[ℝ] ℝ},
      IsSmoothOnCompactification κ → IsLogForm κ := isLogForm_of_isSmoothOnCompactification
  induction hΦ using Submodule.span_induction with
  | mem Φ hΦ =>
    obtain ⟨m, e, p, κ, hp, hκ, rfl⟩ := hΦ
    by_cases hi : Injective p
    · -- all points carry one field
      obtain ⟨κ', hκ', h⟩ := exists_smooth_placedValue_comp (ι := ι) (aPart := aPart) (oN := oN)
        (Equiv.ofBijective p ⟨hi, hp⟩) id hκ
      by_cases he : e = d
      · subst he
        refine ⟨κ', 0, hκ', h0, fun q β _ _ => ?_⟩
        rw [placedValue_zero, mul_zero, add_zero, ← h c]
        rfl
      · refine ⟨0, 0, h0, h0, fun q β _ hq => ?_⟩
        rw [placedValue_zero, mul_zero, add_zero]
        refine placedValue_eq_zero_of_degree_ne _ _ _ _ _ fun h' => he ?_
        have hm : m = k := by simpa using (Fintype.card_congr (Equiv.ofBijective p ⟨hi, hp⟩)).symm
        subst hm
        omega
    · -- two separated fields sit at one point
      obtain ⟨a, b, hab, hne⟩ : ∃ a b, p a = p b ∧ a ≠ b := by simpa [Injective] using hi
      refine ⟨0, 0, h0, h0, fun q β hβ _ => ?_⟩
      rw [placedValue_zero, mul_zero, add_zero]
      exact placedValue_eq_zero_of_separated hβ hab hne κ
  | zero => exact ⟨0, 0, h0, h0, fun q β _ _ => by simp [placedValue_zero]⟩
  | add Φ Ψ _ _ h h' =>
    obtain ⟨κ₁, κ₂, h₁, h₂, h⟩ := h
    obtain ⟨κ₃, κ₄, h₃, h₄, h'⟩ := h'
    refine ⟨κ₁ + κ₃, κ₂ + κ₄, isSmoothOnCompactification_add h₁ h₃,
      isSmoothOnCompactification_add h₂ h₄, fun q β hβ hq => ?_⟩
    rw [placedValue_add _ (hlog h₁) (hlog h₃), placedValue_add _ (hlog h₂) (hlog h₄),
      Pi.add_apply, Pi.add_apply, h q β hβ hq, h' q β hβ hq]
    ring
  | smul z Φ _ h =>
    obtain ⟨κ, κ', h₁, h₂, h⟩ := h
    have hs : ∀ (u v : ℝ), IsSmoothOnCompactification (u • κ + v • κ') := fun u v =>
      isSmoothOnCompactification_add (isSmoothOnCompactification_smul u h₁)
        (isSmoothOnCompactification_smul v h₂)
    have hv : ∀ (u v : ℝ) q β, placedValue (aPart := aPart) oN id (u • κ + v • κ') c q β =
        u * placedValue oN id κ c q β + v * placedValue oN id κ' c q β := fun u v q β => by
      rw [placedValue_add _ ((hlog h₁).smul u) ((hlog h₂).smul v)]
      exact congrArg₂ (· + ·) (placedValue_smul _ _ _ _ _ _) (placedValue_smul _ _ _ _ _ _)
    refine ⟨z.re • κ + -z.im • κ', z.im • κ + z.re • κ', hs _ _, hs _ _, fun q β hβ hq => ?_⟩
    rw [hv, hv, Pi.smul_apply, Pi.smul_apply, h q β hβ hq, smul_eq_mul]
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    linear_combination (z.im * placedValue oN id κ' c q β) * Complex.I_sq

end QuantisationTheory.BVBFV

end
