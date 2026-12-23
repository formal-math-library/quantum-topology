import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.TubeMove

/-!
# A family of diffeomorphisms extended by the identity

A continuous family of diffeomorphisms of a model space that move nothing outside a compact part of
the source of a chart is carried to a continuous family of diffeomorphisms of the manifold.

## Main results

* `Canon.Chartwise.exists_family_supported`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type*} [TopologicalSpace N]
  [T2Space N] [ChartedSpace F N]

/-- A continuous family supported in a compact part of a chart extends by the identity to a
continuous family on the manifold, supported in the image of that part. -/
theorem exists_family_supported (e : OpenPartialHomeomorph E N)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e.symm e.target) (g : ℝ → (E ≃ₘ[ℝ] E))
    (hg : Continuous fun q : ℝ × E => g q.1 q.2) (hg0 : ∀ p, g 0 p = p) {C : Set E}
    (hC : IsCompact C) (hCe : C ⊆ e.source) (hfix : ∀ s, ∀ p ∉ C, g s p = p) :
    ∃ G : ℝ → (N ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ N), Continuous (fun q : ℝ × N => G q.1 q.2) ∧
      (∀ y, G 0 y = y) ∧ (∀ s, ∀ p ∈ e.source, G s (e p) = e (g s p)) ∧
      ∀ s, ∀ y ∉ e '' C, G s y = y := by
  choose G hGe hGfix using fun s => exists_diffeomorph_supported e he he' (g s) hC hCe (hfix s)
  have hkeep : ∀ s, ∀ p ∈ e.source, g s p ∈ e.source := fun s p hp => by
    by_contra h
    exact h (((g s).injective (hfix s _ fun hc => h (hCe hc))).symm ▸ hp)
  refine ⟨G, continuous_iff_continuousAt.2 fun ⟨s, y⟩ => ?_, fun y => ?_, hGe, hGfix⟩
  · by_cases hy : y ∈ e.target
    · have hev : (fun q : ℝ × N => G q.1 q.2) =ᶠ[𝓝 (s, y)]
          fun q : ℝ × N => e (g q.1 (e.symm q.2)) :=
        ((continuous_snd.tendsto (s, y)).eventually (e.open_target.mem_nhds hy)).mono fun q hq => by
          show G q.1 q.2 = _
          conv_lhs => rw [← e.right_inv hq]
          exact hGe q.1 _ (e.map_target hq)
      refine ContinuousAt.congr (ContinuousAt.comp (g := e) (e.continuousAt ?_) ?_) hev.symm
      · exact hkeep s _ (e.map_target hy)
      · exact hg.continuousAt.comp
          (continuousAt_fst.prodMk ((e.continuousAt_symm hy).comp continuousAt_snd))
    · have hcl : IsClosed (e '' C) :=
        (hC.image_of_continuousOn (e.continuousOn.mono hCe)).isClosed
      have hev : (fun q : ℝ × N => G q.1 q.2) =ᶠ[𝓝 (s, y)] Prod.snd :=
        ((continuous_snd.tendsto (s, y)).eventually (hcl.isOpen_compl.mem_nhds
          fun h => hy (image_subset_iff.2 (fun p hp => e.map_source (hCe hp)) h))).mono
            fun q hq => hGfix q.1 q.2 hq
      exact continuousAt_snd.congr hev.symm
  · by_cases hy : y ∈ e '' C
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hGe 0 p (hCe hp), hg0]
    · exact hGfix 0 y hy

end Canon.Chartwise

end
