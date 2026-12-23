/-
Critical points and Hessians of the multiples of a function on a manifold.
-/
import Canon.Lemmas.Manifold.Morse
import Canon.Manifold.Morse
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Multiples of a function: critical points and Hessians

For a real number `c ≠ 0`, the function `c • g` on a manifold has the critical points of `g`,
its Hessian in the preferred chart is `c` times the Hessian of `g`, and its non-degenerate
critical points are those of `g`.  The same holds for the multiples by a natural number `n ≠ 0`
and for `-g`.
-/

open Set
open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A critical point of `g` is a critical point of every multiple of `g`. -/
theorem IsCriticalPoint.const_smul {g : M → ℝ} {x : M} (h : IsCriticalPoint I g x) (c : ℝ) :
    IsCriticalPoint I (c • g) x := by
  refine ⟨h.1.const_smul c, (const_smul_mfderiv h.1 c).trans ?_⟩
  rw [h.2]
  exact smul_zero c

/-- For `c ≠ 0` the function `c • g` has the critical points of `g`. -/
theorem isCriticalPoint_const_smul_iff {g : M → ℝ} {x : M} {c : ℝ} (hc : c ≠ 0) :
    IsCriticalPoint I (c • g) x ↔ IsCriticalPoint I g x := by
  refine ⟨fun h => ?_, fun h => h.const_smul c⟩
  have h' := h.const_smul c⁻¹
  rwa [inv_smul_smul₀ hc] at h'

/-- The Hessian of `c • g` in the preferred chart is `c` times the Hessian of `g`. -/
theorem chartHessianB_const_smul (g : M → ℝ) (x : M) (c : ℝ) :
    chartHessianB I (c • g) x = c • chartHessianB I g x := by
  have hp : extChartAt I x x ∈ range I := mem_range_self _
  have hu : UniqueDiffOn ℝ (range I) := I.uniqueDiffOn
  have h1 : ∀ z ∈ range I, fderivWithin ℝ ((c • g) ∘ (extChartAt I x).symm) (range I) z =
      (c • fderivWithin ℝ (g ∘ (extChartAt I x).symm) (range I)) z := fun z hz =>
    fderivWithin_const_smul_field c (hu z hz)
  have h2 : fderivWithin ℝ (fderivWithin ℝ ((c • g) ∘ (extChartAt I x).symm) (range I))
      (range I) (extChartAt I x x) =
      fderivWithin ℝ (c • fderivWithin ℝ (g ∘ (extChartAt I x).symm) (range I))
        (range I) (extChartAt I x x) :=
    fderivWithin_congr h1 (h1 _ hp)
  rw [chartHessianB, chartHessianB, h2]
  exact fderivWithin_const_smul_field (F := E →L[ℝ] ℝ)
    (f := fderivWithin ℝ (g ∘ (extChartAt I x).symm) (range I)) c (hu _ hp)

/-- For `c ≠ 0` the function `c • g` has the non-degenerate critical points of `g`. -/
theorem isNondegenerateCriticalPointB_const_smul_iff [FiniteDimensional ℝ E] [IsManifold I 2 M] {g : M → ℝ} {x : M} {c : ℝ} (hc : c ≠ 0) :
    IsNondegenerateCriticalPointB I (c • g) x ↔ IsNondegenerateCriticalPointB I g x := by
  have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (c • g) x ↔ MDifferentiableAt I 𝓘(ℝ, ℝ) g x := by
    refine ⟨fun h => ?_, fun h => h.const_smul c⟩
    have h' := h.const_smul c⁻¹
    rwa [inv_smul_smul₀ hc] at h'
  refine isNondegenerateCriticalPoint_congr hmd (fun v => ?_) fun u v => ?_
  · by_cases hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x
    · rw [const_smul_mfderiv hg c]
      exact smul_eq_zero_iff_right hc
    · rw [mfderiv_zero_of_not_mdifferentiableAt hg,
        mfderiv_zero_of_not_mdifferentiableAt fun h => hg (hmd.1 h)]
      exact Iff.rfl
  · rw [chartHessianB_const_smul]
    exact smul_eq_zero_iff_right hc

/-- For a natural number `n ≠ 0` the function `n • g` has the critical points of `g`. -/
theorem isCriticalPoint_nsmul_iff {g : M → ℝ} {x : M} {n : ℕ} (hn : n ≠ 0) :
    IsCriticalPoint I (n • g) x ↔ IsCriticalPoint I g x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ n g]
  exact isCriticalPoint_const_smul_iff (Nat.cast_ne_zero.2 hn)

/-- For a natural number `n ≠ 0` the function `n • g` has the non-degenerate critical points of
`g`. -/
theorem isNondegenerateCriticalPointB_nsmul_iff [FiniteDimensional ℝ E] [IsManifold I 2 M] {g : M → ℝ} {x : M} {n : ℕ} (hn : n ≠ 0) :
    IsNondegenerateCriticalPointB I (n • g) x ↔ IsNondegenerateCriticalPointB I g x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ n g]
  exact isNondegenerateCriticalPointB_const_smul_iff (Nat.cast_ne_zero.2 hn)

/-- The function `-g` has the critical points of `g`. -/
theorem isCriticalPoint_neg_iff {g : M → ℝ} {x : M} :
    IsCriticalPoint I (-g) x ↔ IsCriticalPoint I g x := by
  have h : -g = (-1 : ℝ) • g := by
    funext y
    simp
  rw [h]
  exact isCriticalPoint_const_smul_iff (by norm_num)

end Manifold
