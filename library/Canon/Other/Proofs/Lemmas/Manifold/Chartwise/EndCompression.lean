import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelCompression
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressWeight
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SphereRecognition

/-!
# Compressing the zeros of an end level

A loop of the zeros of an end level which is essential there and bounds a disc on the upper side
gives a compressing disc, and the end level changed near the disc has zeros of smaller measure.

## Main results

* `Canon.IsEndLevel.exists_lt_of_disc`: compression along a disc of the upper side.
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {Sig : Type*} [TopologicalSpace Sig] [CompactSpace Sig] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] {e : Sig × ℝ → N} {H : N → ℝ}

/-- A disc on the upper side whose rim is an essential loop of the zeros gives an end level with
zeros of smaller measure. -/
theorem IsEndLevel.exists_lt_of_disc (he : IsOpenEmbedding e) (h : IsEndLevel e H)
    {F : EuclideanSpace ℝ (Fin 2) → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {x | x ∈ range e ∧ 0 ≤ H x})
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, endZeros e H))
    (hγ : ∀ p, (γ p : N) = F p) (hnull : ¬ γ.Nullhomotopic) :
    ∃ H', IsEndLevel e H' ∧ surfaceMeasure (endZeros e H') < surfaceMeasure (endZeros e H) := by
  classical
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have hbd : (𝓡∂ 3).boundary N = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  have hint : (𝓡∂ 3).interior N = univ := by
    rw [← (𝓡∂ 3).compl_boundary, hbd, compl_empty]
  have hWo := he.isOpen_range
  have hS := h.isSmoothTwoSidedSurface_endZeros he
  obtain ⟨c, f, H', K, δ, hc, hf, hcW, hK, hKc, heq, hH', hreg', hzero, hδc, hδ⟩ :=
    exists_compressed_level hWo h.smooth h.regular hF hFW γ hγ hnull
  -- the rim bounds no disc in the zeros
  have hno : ¬ BoundsDiscIn (endZeros e H) (c '' (sphere 0 1 ×ˢ {0})) := by
    let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ↥(endZeros e H ∩ (𝓡∂ 3).interior N)) :=
      ⟨fun z => ⟨δ z, (δ z).2, hint ▸ mem_univ _⟩, by fun_prop⟩
    have hR : ¬ R.Nullhomotopic := fun hn => hδ (by
      let k : C(↥(endZeros e H ∩ (𝓡∂ 3).interior N), endZeros e H) :=
        ⟨inclusion inter_subset_left, continuous_inclusion _⟩
      rw [show δ = k.comp R from ContinuousMap.ext fun z => rfl]
      exact hn.comp_right k)
    intro hd
    refine hS.not_boundsDiscIn_of_not_nullhomotopic R hR ?_
    convert hd using 1
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨((z : EuclideanSpace ℝ (Fin 2)), 0), ⟨z.2, rfl⟩, (hδc z).symm⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
      exact ⟨⟨z, hz⟩, hδc ⟨z, hz⟩⟩
  have h' := h.of_eqOn he hH' hreg' hK (hKc.trans hcW) fun x hx => heq hx.2
  have hz : endZeros e H' = compressed (endZeros e H) c := hzero
  have hS' : IsSmoothTwoSidedSurface (compressed (endZeros e H) c) :=
    hz ▸ h'.isSmoothTwoSidedSurface_endZeros he
  have hSc' : IsCompact (compressed (endZeros e H) c) := hz ▸ h'.isCompact_endZeros he
  refine ⟨H', h', hz ▸ ?_⟩
  rw [surfaceMeasure, surfaceMeasure, Prod.Lex.toLex_lt_toLex]
  refine Or.inl (hc.surfaceWeight_compressed_lt_of_isCompact
    (h.isTopologicalManifoldWithBoundary_endZeros he) (h.isCompact_endZeros he)
    (hz ▸ h'.isTopologicalManifoldWithBoundary_endZeros he) hSc' (fun y _ => ?_) hno
    (hS'.nonempty_homeomorph_sphere_of_isCompact hSc'))
  refine not_not.1 fun hb => ?_
  have hyb := (hS'.mem_boundary_iff y).1 hb
  rw [manifoldBoundary_eq_boundary, hbd] at hyb
  exact hyb

end Canon
