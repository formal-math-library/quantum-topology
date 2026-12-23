/-
Local equations of submanifolds.
-/
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Local equations of submanifolds

Near each of its points a submanifold of smaller dimension lies in the regular zeros of a real
function, a coordinate of a chart in which the submanifold is flat.

## Main results

* `Manifold.IsEmbeddedSubmanifold.exists_localEquation`
-/

open Module Set Topology
open scoped ContDiff Manifold

namespace Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] {i : M → X}

/-- Near each of its points a submanifold of smaller dimension lies in the regular zeros of a
function. -/
theorem IsEmbeddedSubmanifold.exists_localEquation
    (hi : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i) (hd : finrank ℝ F < finrank ℝ E) (m₀ : M) :
    ∃ h : X → ℝ, ∃ O ∈ 𝓝 (i m₀), ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h O ∧
      ∀ m, i m ∈ O → h (i m) = 0 ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h (i m) ≠ 0 := by
  obtain ⟨N, _, _, h⟩ := isImmersionAt_of_injective_mfderiv (n := ∞) (by simp)
    Filter.univ_mem hi.contMDiff.contMDiffOn (hi.injective_mfderiv m₀)
  set δ := h.domChart
  set χ := h.codChart
  have hw : ∀ a ∈ δ.source, h.equiv.symm (χ (i a)) = (δ a, 0) := fun a ha => by
    have := h.writtenInCharts (show δ a ∈ (h.domChart.extend 𝓘(ℝ, F)).target by
      simpa using δ.map_source ha)
    simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.comp_apply,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, id_eq] at this
    rw [δ.left_inv ha] at this
    exact (ContinuousLinearEquiv.symm_apply_eq _).2 this
  obtain ⟨O, hO, hOi⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 δ.open_source
  -- a functional on the complement of the tangent space
  obtain ⟨w, hw0⟩ : ∃ w : N, w ≠ 0 := by
    by_contra! h0
    have h1 := h.equiv.toLinearEquiv.finrank_eq
    have h2 := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.fst ℝ F N)
      fun a b hab => Prod.ext hab ((h0 a.2).trans (h0 b.2).symm)
    omega
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw0
  let L : E →L[ℝ] ℝ := l.comp ((ContinuousLinearMap.snd ℝ F N).comp (h.equiv.symm : E →L[ℝ] F × N))
  have hL : L ≠ 0 := fun h0 => by
    have h1 : L (h.equiv (0, w)) = 1 := by simp [L, hl]
    rw [h0] at h1
    exact zero_ne_one h1
  have hχ := contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
  refine ⟨fun y => L (χ y), O ∩ χ.source, (hO.inter χ.open_source).mem_nhds
    ⟨(hOi.symm ▸ h.mem_domChart_source : m₀ ∈ i ⁻¹' O), h.mem_codChart_source⟩,
    L.contDiff.contMDiff.comp_contMDiffOn (hχ.mono inter_subset_right),
    fun m hm => ⟨?_, fun h0 => hL ?_⟩⟩
  · simp [L, hw m (hOi ▸ hm.1)]
  · have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => L (χ y)) (χ.symm (χ (i m))) := by
      rw [χ.left_inv hm.2]
      exact ((L.contDiff.contMDiff.comp_contMDiffOn hχ).contMDiffAt
        (χ.open_source.mem_nhds hm.2)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) χ.symm (χ (i m)) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contMDiffAt
        (χ.open_target.mem_nhds (χ.map_source hm.2))).mdifferentiableAt (by simp)
    have h3 : (fun y => L (χ y)) ∘ χ.symm =ᶠ[𝓝 (χ (i m))] L := by
      filter_upwards [χ.open_target.mem_nhds (χ.map_source hm.2)] with z hz
      exact congrArg L (χ.right_inv hz)
    have h4 := mfderiv_comp (χ (i m)) h1 h2
    rw [h3.mfderiv_eq, χ.left_inv hm.2, h0, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h4
    exact h4.trans (ContinuousLinearMap.zero_comp _)

end Manifold
