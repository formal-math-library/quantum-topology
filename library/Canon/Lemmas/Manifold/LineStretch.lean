/-
Stretching a manifold along the lines of a parametrised product.
-/
import Canon.Lemmas.Manifold.ImplantDiffeomorph
import Canon.Lemmas.Manifold.TimeChange

/-!
# Stretching along lines

An open part of a manifold is parametrised by a product of the line and a vector space.  An
increasing function, which is the identity off an interval, stretches the lines over a compact set
of the vector space.

## Main result

* `Manifold.exists_diffeomorph_stretch`
-/

open Function Set
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- **Stretching along lines.** -/
theorem exists_diffeomorph_stretch {q : ℝ × N → M} (hq : IsLocalDiffeomorph 𝓘(ℝ, ℝ × N) I ∞ q)
    (hqi : Injective q) {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hL' : ∀ t, 0 < deriv L t) {a b : ℝ}
    (hab : a ≤ b) (ha : ∀ t, t ≤ a → L t = t) (hb : ∀ t, b ≤ t → L t = t) {χ : N → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχI : ∀ n, χ n ∈ Icc (0 : ℝ) 1) {K : Set N} (hK : IsCompact K)
    (hχK : ∀ n ∉ K, χ n = 0) :
    ∃ F : M ≃ₘ^∞⟮I, I⟯ M, (∀ x ∉ q '' (Icc a b ×ˢ K), F x = x) ∧
      ∀ t n, F (q (t, n)) = q (t + χ n * (L t - t), n) := by
  have hd (n : N) (t : ℝ) : HasDerivAt (fun t => t + χ n * (L t - t))
      (1 + χ n * (deriv L t - 1)) t :=
    (hasDerivAt_id t).add ((((hL.differentiable (by simp) t).hasDerivAt).sub
      (hasDerivAt_id t)).const_mul (χ n))
  obtain ⟨j, hj⟩ := exists_diffeomorph_time (I := 𝓘(ℝ, N)) (N := N)
    (σ := fun p => p.2 + χ p.1 * (L p.2 - p.2)) (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
      fun_prop) (fun n t => by
      rw [(hd n t).deriv]
      nlinarith [hL' t, (hχI n).1, (hχI n).2, mul_nonneg (hχI n).1 (hL' t).le]) fun n s => by
      have hfix {t : ℝ} (h : L t = t) : t + χ n * (L t - t) = t := by rw [h]; ring
      rcases le_total s a with h | h
      · exact ⟨s, hfix (ha s h)⟩
      rcases le_total b s with h' | h'
      · exact ⟨s, hfix (hb s h')⟩
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc hab
        (fun t _ => (hd n t).continuousAt.continuousWithinAt)
        (show s ∈ Icc _ _ from
          ⟨(hfix (ha a le_rfl)).trans_le h, h'.trans_eq (hfix (hb b le_rfl)).symm⟩)
      exact ⟨t, ht⟩
  obtain ⟨S, hS⟩ : ∃ S : (ℝ × N) ≃ₘ^∞⟮𝓘(ℝ, ℝ × N), 𝓘(ℝ, ℝ × N)⟯ (ℝ × N),
      ∀ p, S p = (p.1 + χ p.2 * (L p.1 - p.1), p.2) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ⟨j, hj⟩
  obtain ⟨F, hF, hFq⟩ := exists_diffeomorph_extend_of_injOn isOpen_univ (fun z _ => hq z) hqi.injOn
    ((isCompact_Icc (a := a) (b := b)).prod hK) (subset_univ _) S fun p hp => by
      rw [hS]
      refine Prod.ext ?_ rfl
      by_cases h : p.2 ∈ K
      · have h1 : L p.1 = p.1 := by
          rcases le_total p.1 a with h' | h'
          · exact ha _ h'
          · exact hb _ (le_of_lt (not_le.1 fun h'' => hp ⟨⟨h', h''⟩, h⟩))
        simp [h1]
      · simp [hχK _ h]
  exact ⟨F, hF, fun t n => (hFq _ (mem_univ _)).trans (congrArg q (hS _))⟩

end Manifold
