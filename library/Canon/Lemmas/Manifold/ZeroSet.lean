/-
Smooth functions with a prescribed zero set on a compact set.
-/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth functions with a prescribed zero set on a compact set

On a Hausdorff manifold of finite dimension, not necessarily `σ`-compact, there is for every closed
set `Z` and every compact set `K` a smooth function with values in `[0, 1)` which vanishes on `Z`
and nowhere else on `K`.

## Main results

* `Manifold.exists_contMDiff_eq_zero_iff`: the statement above.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {Z K : Set M}

/-- Near a point there is a smooth nonnegative function which vanishes on a given closed set and,
in a neighbourhood of the point, nowhere else. -/
theorem exists_contMDiff_pos_nhds (hZ : IsClosed Z) (x : M) :
    ∃ V ∈ 𝓝 x, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y, 0 ≤ f y) ∧ (∀ y ∈ Z, f y = 0) ∧
      ∀ y ∈ V, y ∉ Z → 0 < f y := by
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction I x) := inferInstance
  have hsrc : tsupport χ ⊆ (chartAt H x).source := χ.tsupport_subset_chartAt_source
  have hsrc' : tsupport χ ⊆ (extChartAt I x).source := by rwa [extChartAt_source]
  have hT : IsCompact (extChartAt I x '' (tsupport χ ∩ Z)) :=
    (χ.hasCompactSupport.inter_right hZ).image_of_continuousOn
      ((continuousOn_extChartAt x).mono fun y hy => hsrc' hy.1)
  obtain ⟨g, hg, hgs, hgr⟩ := hT.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hg0 : ∀ v, 0 ≤ g v := fun v => (hgr (mem_range_self v)).1
  refine ⟨Function.support χ, χ.support_mem_nhds, fun y => χ y • g (extChartAt I x y),
    χ.contMDiff_smul (hgs.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt), fun y =>
      mul_nonneg χ.nonneg (hg0 _), fun y hy => ?_, fun y hy hyZ => ?_⟩
  · by_cases hyχ : y ∈ tsupport χ
    · have h1 : g (extChartAt I x y) = 0 := by
        by_contra hne
        have h2 : extChartAt I x y ∈ Function.support g := hne
        rw [hg] at h2
        exact h2 (mem_image_of_mem _ ⟨hyχ, hy⟩)
      simp only [h1, smul_zero]
    · simp only [image_eq_zero_of_notMem_tsupport hyχ, zero_smul]
  · refine mul_pos (lt_of_le_of_ne χ.nonneg (Ne.symm hy)) (lt_of_le_of_ne (hg0 _) (Ne.symm ?_))
    have h2 : extChartAt I x y ∈ Function.support g := by
      rw [hg]
      rintro ⟨z, ⟨hzχ, hzZ⟩, hzy⟩
      exact hyZ ((extChartAt I x).injOn (hsrc' hzχ) (hsrc' (subset_tsupport _ hy)) hzy ▸ hzZ)
    exact h2

/-- **Smooth functions with a prescribed zero set.**  For a closed set `Z` and a compact set `K` of
a manifold there is a smooth function with values in `[0, 1)` which vanishes on `Z` and at no other
point of `K`. -/
theorem exists_contMDiff_eq_zero_iff (hZ : IsClosed Z) (hK : IsCompact K) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y, f y ∈ Ico (0 : ℝ) 1) ∧
      ∀ y ∈ K, f y = 0 ↔ y ∈ Z := by
  obtain ⟨f, hf, hf0, hfZ, hfK⟩ : ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y, 0 ≤ f y) ∧
      (∀ y ∈ Z, f y = 0) ∧ ∀ y ∈ K, y ∉ Z → 0 < f y := by
    refine hK.induction_on (p := fun S => ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ y, 0 ≤ f y) ∧ (∀ y ∈ Z, f y = 0) ∧ ∀ y ∈ S, y ∉ Z → 0 < f y) ?_ ?_ ?_ ?_
    · exact ⟨fun _ => 0, contMDiff_const, fun _ => le_rfl, fun _ _ => rfl, fun _ h => h.elim⟩
    · exact fun S S' hSS' ⟨f, h1, h2, h3, h4⟩ => ⟨f, h1, h2, h3, fun y hy => h4 y (hSS' hy)⟩
    · rintro S S' ⟨f, h1, h2, h3, h4⟩ ⟨f', h1', h2', h3', h4'⟩
      refine ⟨fun y => f y + f' y, h1.add h1', fun y => add_nonneg (h2 y) (h2' y), fun y hy => ?_,
        fun y hy hyZ => ?_⟩
      · simp only [h3 y hy, h3' y hy, add_zero]
      · rcases hy with hy | hy
        · exact add_pos_of_pos_of_nonneg (h4 y hy hyZ) (h2' y)
        · exact add_pos_of_nonneg_of_pos (h2 y) (h4' y hy hyZ)
    · intro x _
      obtain ⟨V, hV, h⟩ := exists_contMDiff_pos_nhds I hZ x
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, h⟩
  have hpos : ∀ y, 0 < 1 + f y := fun y => by linarith [hf0 y]
  refine ⟨fun y => f y / (1 + f y), hf.div₀ (contMDiff_const.add hf) fun y => (hpos y).ne',
    fun y => ⟨div_nonneg (hf0 y) (hpos y).le, (div_lt_one (hpos y)).2 (by linarith)⟩,
    fun y hy => ?_⟩
  rw [div_eq_zero_iff, or_iff_left (hpos y).ne']
  exact ⟨fun h => by_contra fun hyZ => (hfK y hy hyZ).ne' h, hfZ y⟩

end Manifold
