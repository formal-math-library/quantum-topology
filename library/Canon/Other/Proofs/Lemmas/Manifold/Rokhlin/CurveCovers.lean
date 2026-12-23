import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Sets covered by countably many smooth curves

Smooth images of such sets are again such sets, also under maps defined on open sets only.

## Main results

* `Canon.CoveredByCurves.image`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']

variable (I) in
/-- The set lies in the ranges of countably many smooth curves. -/
def CoveredByCurves (S : Set M) : Prop :=
  ∃ K : Set (ℝ → M), K.Countable ∧ (∀ γ ∈ K, ContMDiff 𝓘(ℝ) I ∞ γ) ∧ S ⊆ ⋃ γ ∈ K, range γ

/-- The range of a smooth curve is covered. -/
theorem coveredByCurves_range {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) :
    CoveredByCurves I (range γ) :=
  ⟨{γ}, countable_singleton γ, by simpa using hγ, by simp⟩

/-- Subsets of covered sets are covered. -/
theorem CoveredByCurves.mono {S S' : Set M} (h : CoveredByCurves I S) (hS : S' ⊆ S) :
    CoveredByCurves I S' :=
  let ⟨K, h₁, h₂, h₃⟩ := h
  ⟨K, h₁, h₂, hS.trans h₃⟩

/-- Countable unions of covered sets are covered. -/
theorem CoveredByCurves.iUnion {ι : Sort*} [Countable ι] {S : ι → Set M}
    (h : ∀ i, CoveredByCurves I (S i)) : CoveredByCurves I (⋃ i, S i) := by
  choose K h₁ h₂ h₃ using h
  refine ⟨⋃ i, K i, countable_iUnion h₁, fun γ hγ => ?_, iUnion_subset fun i => (h₃ i).trans ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hγ
    exact h₂ i γ hi
  · exact biUnion_subset_biUnion_left (subset_iUnion K i)

/-- The union of two covered sets is covered. -/
theorem CoveredByCurves.union {S S' : Set M} (h : CoveredByCurves I S)
    (h' : CoveredByCurves I S') : CoveredByCurves I (S ∪ S') := by
  rw [union_eq_iUnion]
  exact .iUnion fun b => by cases b <;> assumption

/-- The smooth image of the part of a covered set in an open set is covered. -/
theorem CoveredByCurves.image {S : Set M} (h : CoveredByCurves I S) {U : Set M} (hU : IsOpen U)
    {g : M → M'} (hg : ContMDiffOn I J ∞ g U) : CoveredByCurves J (g '' (S ∩ U)) := by
  obtain ⟨K, hKc, hK, hS⟩ := h
  have : Countable K := hKc.to_subtype
  let κ := {q : K × ℚ × ℚ // ∀ t : ℝ, (q.1 : ℝ → M) ((q.2.1 : ℝ) + q.2.2 * sin t) ∈ U}
  refine ⟨range fun q : κ => fun t : ℝ => g ((q.1.1 : ℝ → M) ((q.1.2.1 : ℝ) + q.1.2.2 * sin t)),
    countable_range _, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact hg.comp_contMDiff
      ((hK _ q.1.1.2).comp
        (contDiff_const.add (contDiff_const.mul Real.contDiff_sin)).contMDiff) q.2
  · rintro _ ⟨x, ⟨hxS, hxU⟩, rfl⟩
    obtain ⟨γ, hγ, t₀, rfl⟩ := by simpa using hS hxS
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      ((hK γ hγ).continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (half_pos hδ)
    obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn (show t₀ - r / 2 < t₀ + r / 2 by linarith)
    have hin : ∀ t : ℝ, γ ((m : ℝ) + r * sin t) ∈ U := fun t => hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 := neg_one_le_sin t
      have h2 := sin_le_one t
      constructor <;> nlinarith
    simp only [mem_iUnion, mem_range, exists_prop]
    refine ⟨_, ⟨⟨(⟨γ, hγ⟩, m, r), hin⟩, rfl⟩, arcsin ((t₀ - m) / r), ?_⟩
    have hb : |(t₀ - m) / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr0, div_le_one hr0, abs_le]
      constructor <;> linarith
    rw [sin_arcsin (neg_le_of_abs_le hb) ((le_abs_self _).trans hb),
      mul_div_cancel₀ _ hr0.ne', add_sub_cancel]

end Canon

end
