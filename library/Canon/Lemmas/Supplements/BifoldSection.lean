/-
Sections without zeros of bundles of quaternions over bifolds without singular set.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Sections
import Canon.Lemmas.Supplements.OpenSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.NowhereZero

/-!
# Sections of bundles of quaternions over bifolds

A bundle with fibre the quaternions over a bifold without singular set has a section without zeros
in dimension at most three, and in dimension four when no component is compact.

## Main results

* `Supplements.boundarylessManifold`: a bifold without singular set has no boundary.
* `Supplements.exists_quaternion_section_ne_zero`: the section.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Module InstantonWeb GaugeAnalysis.Marking

namespace Supplements

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A bifold without singular set has no boundary. -/
theorem boundarylessManifold (A : BifoldAtlas n I M (∅ : Set M)) : BoundarylessManifold I M := by
  refine ⟨fun p => ?_⟩
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  exact ((A.contMDiffAt_chart i x hx (isFree_of_mem_domain hx)).mdifferentiableAt
    (by simp)).isInteriorPoint_of_surjective_mfderiv
      (A.bijective_mfderiv i x hx (isFree_of_mem_domain hx)).surjective
        BoundarylessManifold.isInteriorPoint

/-- **Sections of bundles of quaternions.**  Let `T k l` be the changes of frames, from `l` to `k`,
of a bundle with a metric and fibre the quaternions over a bifold without singular set.  In
dimension at most three, and in dimension four if no component is compact, it has a section without
zeros. -/
theorem exists_quaternion_section_ne_zero [SigmaCompactSpace M] [T2Space M]
    (A : BifoldAtlas n I M (∅ : Set M)) (hE : finrank ℝ E < 4 ∨
      finrank ℝ E = 4 ∧ ∀ K : Set M, IsCompact K → IsOpen K → K = ∅)
    {κ : Type*} {O : κ → Set M} (hO : ∀ k, IsOpen (O k)) (hcov : ∀ x, ∃ k, x ∈ O k)
    {T : κ → κ → M → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} (hT1 : ∀ k, ∀ x ∈ O k, T k k x = LinearMap.id)
    (hT : ∀ k l m, ∀ x ∈ O k, x ∈ O l → x ∈ O m → ∀ v, T k l x (T l m x v) = T k m x v)
    (hTn : ∀ k l, ∀ x ∈ O k, x ∈ O l → ∀ v, ‖T k l x v‖ = ‖v‖)
    (hTs : ∀ k l v, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => T k l x v) (O k ∩ O l)) :
    ∃ s : κ → M → ℍ[ℝ], (∀ k, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (s k) (O k)) ∧
      (∀ k, ∀ x ∈ O k, s k x ≠ 0) ∧ ∀ k l, ∀ x ∈ O k, x ∈ O l → T k l x (s l x) = s k x := by
  rcases hE with hE | ⟨hE, hK⟩
  · exact FurtherProofs.InstantonKnot.Official.exists_section_ne_zero
      (by rwa [Quaternion.finrank_eq_four]) hO hcov hT1 hT hTs
  · have := boundarylessManifold A
    exact exists_section_ne_zero_of_open (by rwa [Quaternion.finrank_eq_four]) hK hO hcov hT1 hT hTn
      hTs

end Supplements
