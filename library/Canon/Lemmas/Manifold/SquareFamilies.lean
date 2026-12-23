/-
Smooth one-parameter families of maps: running two families one after the other.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Smooth one-parameter families of maps

A smooth map `g : [0, 1] × C → M` is read as the family of the maps `c ↦ g (s, c)` from the
manifold `C` to `M`. When `C` is the interval `[0, 1]` these are curves, and the source is the
square, a manifold with corners, the product of two copies of the interval.

## Main results

* `Manifold.contMDiff_prodMap_projIcc`: a smooth real function which maps `[0, 1]` into itself
  induces a smooth change of the parameter of the families.
* `Manifold.exists_contMDiff_concat`: two smooth families such that the last map of the first
  one is the first map of the second one can be run one after the other: there is a smooth
  family from the first map of the first family to the last map of the second one, each
  map of which is a map of one of the two families.
* `Manifold.exists_contMDiff_reverse`: a smooth family run backwards is a smooth family.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C] [ChartedSpace H' C]

/-- A smooth real function `u` which maps `[0, 1]` into itself induces a smooth map
`(s, c) ↦ (u s, c)` of the product `[0, 1] × C`. -/
theorem contMDiff_prodMap_projIcc {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ Icc (0 : ℝ) 1) :
    ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (fun p : Icc (0 : ℝ) 1 × C => (projIcc (0 : ℝ) 1 zero_le_one (u p.1), p.2)) :=
  ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff
    (hu.contMDiff.comp contMDiff_subtypeVal_Icc) (fun s => hmem s s.2)).prodMap contMDiff_id

/-- **Two families, one after the other.** Let `g` and `g'` be smooth families of maps such
that the last map of `g` is the first map of `g'`. Then there is a smooth family which starts
at the first map of `g`, ends at the last map of `g'`, and each map of which is a map of
`g` or a map of `g'`. -/
theorem exists_contMDiff_concat {g g' : Icc (0 : ℝ) 1 × C → M}
    (hg : ContMDiff ((𝓡∂ 1).prod J) I ∞ g) (hg' : ContMDiff ((𝓡∂ 1).prod J) I ∞ g')
    (h : ∀ t, g (1, t) = g' (0, t)) :
    ∃ G : Icc (0 : ℝ) 1 × C → M, ContMDiff ((𝓡∂ 1).prod J) I ∞ G ∧
      (∀ t, G (0, t) = g (0, t)) ∧ (∀ t, G (1, t) = g' (1, t)) ∧
      ∀ s, (∃ s', ∀ t, G (s, t) = g (s', t)) ∨ ∃ s', ∀ t, G (s, t) = g' (s', t) := by
  -- the first family is run during the first third of the time, the second one during the last
  set u₁ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s) with hu₁
  set u₂ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 2) with hu₂
  have c₁ : ContDiff ℝ ∞ u₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have c₂ : ContDiff ℝ ∞ u₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have m₁ : ∀ s ∈ Icc (0 : ℝ) 1, u₁ s ∈ Icc (0 : ℝ) 1 := fun s _ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have m₂ : ∀ s ∈ Icc (0 : ℝ) 1, u₂ s ∈ Icc (0 : ℝ) 1 := fun s _ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set G₁ : Icc (0 : ℝ) 1 × C → M :=
    fun p => g (projIcc (0 : ℝ) 1 zero_le_one (u₁ p.1), p.2) with hG₁
  set G₂ : Icc (0 : ℝ) 1 × C → M :=
    fun p => g' (projIcc (0 : ℝ) 1 zero_le_one (u₂ p.1), p.2) with hG₂
  have s₁ : ContMDiff ((𝓡∂ 1).prod J) I ∞ G₁ := hg.comp (contMDiff_prodMap_projIcc c₁ m₁)
  have s₂ : ContMDiff ((𝓡∂ 1).prod J) I ∞ G₂ := hg'.comp (contMDiff_prodMap_projIcc c₂ m₂)
  have one₁ : ∀ s : ℝ, 1 / 3 ≤ s → projIcc (0 : ℝ) 1 zero_le_one (u₁ s) = 1 := fun s hs => by
    have h1 : u₁ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    exact Subtype.ext (by simp [h1])
  have zero₂ : ∀ s : ℝ, s ≤ 2 / 3 → projIcc (0 : ℝ) 1 zero_le_one (u₂ s) = 0 := fun s hs => by
    have h1 : u₂ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    exact Subtype.ext (by simp [h1])
  have zero₁ : projIcc (0 : ℝ) 1 zero_le_one (u₁ 0) = 0 := by
    have h1 : u₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    exact Subtype.ext (by simp [h1])
  have one₂ : projIcc (0 : ℝ) 1 zero_le_one (u₂ 1) = 1 := by
    have h1 : u₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    exact Subtype.ext (by simp [h1])
  -- during the middle third both families stand still at the common curve
  have mid : ∀ p : Icc (0 : ℝ) 1 × C, 1 / 3 ≤ (p.1 : ℝ) → (p.1 : ℝ) ≤ 2 / 3 →
      G₁ p = G₂ p := fun p h1 h2 => by
    simp only [hG₁, hG₂]
    rw [one₁ _ h1, zero₂ _ h2]
    exact h p.2
  refine ⟨fun p => if (p.1 : ℝ) ≤ 1 / 2 then G₁ p else G₂ p, fun p => ?_, fun t => ?_, fun t => ?_,
    fun s => ?_⟩
  · by_cases hp : (p.1 : ℝ) < 2 / 3
    · refine (s₁ p).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : Icc (0 : ℝ) 1 × C | (q.1 : ℝ) < 2 / 3} :=
        isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
      filter_upwards [hopen.mem_nhds hp] with q hq
      by_cases hq' : (q.1 : ℝ) ≤ 1 / 2
      · exact if_pos hq'
      · exact (if_neg hq').trans (mid q (by linarith [not_le.1 hq']) (le_of_lt hq)).symm
    · refine (s₂ p).congr_of_eventuallyEq ?_
      have hp' : (1 / 3 : ℝ) < p.1 := by linarith [not_lt.1 hp]
      have hopen : IsOpen {q : Icc (0 : ℝ) 1 × C | (1 / 3 : ℝ) < q.1} :=
        isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
      filter_upwards [hopen.mem_nhds hp'] with q hq
      by_cases hq' : (q.1 : ℝ) ≤ 1 / 2
      · exact (if_pos hq').trans (mid q (le_of_lt hq) (by linarith))
      · exact if_neg hq'
  · have h0 : (((0 : Icc (0 : ℝ) 1), t).1 : ℝ) ≤ 1 / 2 := by norm_num
    refine (if_pos h0).trans ?_
    simp only [hG₁, Icc.coe_zero, zero₁]
  · have h1 : ¬ (((1 : Icc (0 : ℝ) 1), t).1 : ℝ) ≤ 1 / 2 := by norm_num
    refine (if_neg h1).trans ?_
    simp only [hG₂, Icc.coe_one, one₂]
  · by_cases hs : (s : ℝ) ≤ 1 / 2
    · exact Or.inl ⟨projIcc (0 : ℝ) 1 zero_le_one (u₁ s), fun t => if_pos hs⟩
    · exact Or.inr ⟨projIcc (0 : ℝ) 1 zero_le_one (u₂ s), fun t => if_neg hs⟩

/-- **A family run backwards.** For a smooth family of maps `g` there is a smooth family which
starts at the last map of `g`, ends at its first map, and each map of which is a map of
`g`. -/
theorem exists_contMDiff_reverse {g : Icc (0 : ℝ) 1 × C → M}
    (hg : ContMDiff ((𝓡∂ 1).prod J) I ∞ g) :
    ∃ G : Icc (0 : ℝ) 1 × C → M, ContMDiff ((𝓡∂ 1).prod J) I ∞ G ∧
      (∀ t, G (0, t) = g (1, t)) ∧ (∀ t, G (1, t) = g (0, t)) ∧
      ∀ s, ∃ s', ∀ t, G (s, t) = g (s', t) := by
  have c : ContDiff ℝ ∞ fun s : ℝ => 1 - s := contDiff_const.sub contDiff_id
  have m : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun p => g (projIcc (0 : ℝ) 1 zero_le_one (1 - p.1), p.2),
    hg.comp (contMDiff_prodMap_projIcc c m), fun t => ?_, fun t => ?_, fun s =>
    ⟨projIcc (0 : ℝ) 1 zero_le_one (1 - s), fun t => rfl⟩⟩
  · have h1 : projIcc (0 : ℝ) 1 zero_le_one (1 - ((0 : Icc (0 : ℝ) 1) : ℝ)) = 1 :=
      Subtype.ext (by simp)
    simp only [h1]
  · have h0 : projIcc (0 : ℝ) 1 zero_le_one (1 - ((1 : Icc (0 : ℝ) 1) : ℝ)) = 0 :=
      Subtype.ext (by simp)
    simp only [h0]

end Manifold
