/-
Smooth retractions of a neighbourhood of a part of a fibre, with prescribed parts.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Extension
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.LocalInverse

/-!
# Retractions to a part of a fibre

Let `i` map an open part of a compact Riemann surface into a fibre of a holomorphic map at points
where this map is a submersion with fibres of dimension one.  A neighbourhood of the image of a
compact set is mapped back to the surface by a smooth map, which may be prescribed near finitely
many disjoint closed sets.

## Main results

* `StableMappingClass.Moduli.exists_retraction_prescribed`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {E : Type*} [TopologicalSpace E] [T2Space E] [SigmaCompactSpace E] [ChartedSpace V E]
  [IsManifold 𝓘(ℂ, V) ω E] {π : E → P} {b₀ : P} {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [Nonempty X] [ChartedSpace ℂ X] [RiemannSurface X] {i : X → E} {S : Set X}

/-- **A retraction to a part of a fibre**, prescribed near disjoint closed sets. -/
theorem exists_retraction_prescribed (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) (hS : IsOpen S)
    (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, V) i S) (hiS : InjOn i S) (hπi : ∀ x ∈ S, π (i x) = b₀)
    {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S)
    (hsurj : ∀ x ∈ K, Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π (i x)))
    {κ : Type*} [Finite κ] {F O : κ → Set E} {g : κ → E → X} (hF : ∀ s, IsClosed (F s))
    (hFd : Pairwise (Disjoint on F)) (hFO : ∀ s, F s ⊆ O s) (hO : ∀ s, IsOpen (O s))
    (hg : ∀ s, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (g s) (O s))
    (hgi : ∀ s, ∀ x ∈ K, i x ∈ O s → g s (i x) = x) :
    ∃ (W : Set E) (ρ : E → X), IsOpen W ∧ ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ ρ W ∧
      (∀ x ∈ K, i x ∈ W ∧ ρ (i x) = x) ∧ ∀ s, ∀ y ∈ F s, y ∈ W ∧ ρ y = g s y := by
  classical
  have := FiniteDimensional.complete ℂ V
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  let f : E → X := fun y => if h : ∃ s, y ∈ F s then g h.choose y else
    if h : ∃ x ∈ K, i x = y then h.choose else Classical.arbitrary X
  have hfF : ∀ s, ∀ y ∈ F s, f y = g s y := fun s y hy => by
    have h : ∃ s, y ∈ F s := ⟨s, hy⟩
    have hs : h.choose = s := by
      by_contra hne
      exact disjoint_left.1 (hFd hne) h.choose_spec hy
    simp only [f, dif_pos h, hs]
  have hfi : ∀ x ∈ K, f (i x) = x := fun x hx => by
    by_cases h : ∃ s, i x ∈ F s
    · obtain ⟨s, hs⟩ := h
      rw [hfF s _ hs, hgi s x hx (hFO s hs)]
    · have h' : ∃ x' ∈ K, i x' = i x := ⟨x, hx, rfl⟩
      simp only [f, dif_neg h, dif_pos h']
      exact hiS (hKS h'.choose_spec.1) (hKS hx) h'.choose_spec.2
  have hUF : IsClosed (⋃ s, F s) := isClosed_iUnion_of_finite hF
  obtain ⟨W, ρ, hW, hDW, hρ, hρf⟩ := exists_smooth_extension (D := i '' K ∪ ⋃ s, F s) (f := f)
    (((hK.image_of_continuousOn (hi.continuousOn.mono hKS)).isClosed).union hUF) (fun y hy => by
      by_cases h : ∃ s, y ∈ F s
      · obtain ⟨s, hs⟩ := h
        refine ⟨O s ∩ ⋂ t : {t // t ≠ s}, (F t.1)ᶜ, ((hO s).inter
          (isOpen_iInter_of_finite fun t : {t // t ≠ s} => (hF t.1).isOpen_compl)).mem_nhds
            ⟨hFO s hs, mem_iInter.2 fun t : {t // t ≠ s} => fun ht =>
              disjoint_left.1 (hFd t.2) ht hs⟩, g s, (hg s).mono inter_subset_left, ?_⟩
        rintro z ⟨⟨hzO, hz⟩, hzD⟩
        have hzs : ∀ t, z ∈ F t → t = s := fun t ht => by
          by_contra hne
          exact mem_iInter.1 hz ⟨t, hne⟩ ht
        rcases hzD with ⟨x, hx, rfl⟩ | hzF
        · rw [hfi x hx, hgi s x hx hzO]
        · obtain ⟨t, ht⟩ := mem_iUnion.1 hzF
          obtain rfl := hzs t ht
          exact (hfF t z ht).symm
      · have hy' : y ∉ ⋃ s, F s := fun h' => h (mem_iUnion.1 h')
        obtain ⟨x₀, hx₀, rfl⟩ := hy.resolve_right hy'
        obtain ⟨Φ, hΦx, hΦU, -, hΦs, hΦd, -, -⟩ := exists_discChart hUF.isOpen_compl
          (hπ.mdifferentiableOn (s := (⋃ s, F s)ᶜ)) hy' (hsurj x₀ hx₀) hdim
        rw [hπi x₀ (hKS hx₀)] at hΦs
        obtain ⟨ψ, hψ, hψs, hψe, -⟩ :=
          exists_sliceCoordinate hΦd hΦs hS hi hiS hπi (hKS hx₀) hΦx
        have hu : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ) (fun y => (Φ y).1) Φ.source :=
          differentiable_fst.mdifferentiable.comp_mdifferentiableOn hΦd
        have hU : IsOpen (Φ.source ∩ (fun y => (Φ y).1) ⁻¹' ψ.target) :=
          hu.continuousOn.isOpen_inter_preimage Φ.open_source ψ.open_target
        refine ⟨_, hU.mem_nhds ⟨hΦx, ?_⟩, fun y => ψ.symm (Φ y).1, ?_, ?_⟩
        · rw [mem_preimage, ← hψe]
          exact ψ.map_source (hψs ▸ ⟨hKS hx₀, hΦx⟩)
        · exact contMDiffOn_real_of_mdifferentiableOn hU
            (((contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)).comp
              (hu.mono inter_subset_left) fun y hy => hy.2)
        · rintro z ⟨hz, hzD⟩
          obtain ⟨x, hx, rfl⟩ := hzD.resolve_right (hΦU hz.1)
          rw [hfi x hx]
          change ψ.symm (Φ (i x)).1 = x
          rw [← hψe, ψ.left_inv (hψs ▸ ⟨hKS hx, hz.1⟩)])
  refine ⟨W, ρ, hW, hρ, fun x hx => ?_, fun s y hy => ?_⟩
  · have hD : i x ∈ i '' K ∪ ⋃ s, F s := Or.inl (mem_image_of_mem i hx)
    exact ⟨hDW hD, (hρf _ hD).trans (hfi x hx)⟩
  · have hD : y ∈ i '' K ∪ ⋃ s, F s := Or.inr (mem_iUnion.2 ⟨s, hy⟩)
    exact ⟨hDW hD, (hρf _ hD).trans (hfF s y hy)⟩

end StableMappingClass.Moduli
