import Canon.Other.Proofs.Lemmas.Manifold.PL.Approximation
import Canon.Other.Proofs.Lemmas.Manifold.PL.CoordinateCharts
import Canon.Other.Proofs.Lemmas.Manifold.PL.LoopInterior
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall

/-!
# The loop theorem transferred to polyhedra

A surface in the boundary of a 3-manifold that is not π₁-injective gives a piecewise-affine disc in
coordinates, and a disc found in a polyhedral manifold around it goes back to an embedded disc in
the 3-manifold.
-/

open Set Topology
open scoped Manifold

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsPLManifold (𝓡∂ 3) M] {F : Set M}

/-- A surface in the boundary that is not π₁-injective gives coordinates with a piecewise-linear
disc in their domain, its rim off the rim of the surface and not null-homotopic in it. -/
theorem exists_coordinates_singular_disc (hFM : F ⊆ (𝓡∂ 3).boundary M)
    (hF : IsPLSurface (𝓡∂ 3) F) (x : F) (hker : ¬ Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, M)) x)) :
    ∃ (κ : Type) (_ : Fintype κ) (Φ : M → κ → ℝ) (N : Set M)
      (P : Set (Finset ((κ → ℝ) →ᴬ[ℝ] ℝ))), IsPLCoordinatesOn Φ N P ∧
      ∃ g : (Fin 2 → ℝ) → M, MapsTo g (plBall 2) (interior N) ∧
        IsPiecewiseAffineOn (Φ ∘ g) (plBall 2) ∧
        (∀ w : plSphere 1, F ∈ 𝓝[(𝓡∂ 3).boundary M] g w) ∧
        ∃ γ : C(plSphere 1, F), (∀ w, (γ w : M) = g w) ∧ ¬ γ.Nullhomotopic := by
  have : LocallyCompactSpace (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  obtain ⟨f, hf, hrim, hfF, γ, hγ, hγn⟩ := exists_singular_disc hFM hF x hker
  obtain ⟨g, hg, hgf⟩ := exists_isPLMapOn_eqOn_rim hf hrim
  have hball := isCompact_plBall 2
  obtain ⟨κ, hκ, Φ, N, P, h, hKN⟩ :=
    exists_isPLCoordinatesOn (hball.image_of_continuousOn hg.1)
  exact ⟨κ, hκ, Φ, N, P, h, g, fun w hw ↦ hKN (mem_image_of_mem g hw),
    h.isPiecewiseAffineOn_comp hg, fun w ↦ (hgf w.2).symm ▸ hfF w, γ,
    fun w ↦ (hγ w).trans (hgf w.2).symm, hγn⟩

variable {ι : Type*} [Fintype ι] {Φ : M → ι → ℝ} {N : Set M}
  {P : Set (Finset ((ι → ℝ) →ᴬ[ℝ] ℝ))}

/-- In a polyhedral 3-manifold around a singular disc in coordinates, the open part of the boundary
which lies over the surface maps to it, the rim staying non-trivial; an embedded disc with such a
rim there gives one in the manifold. -/
theorem IsPLCoordinatesOn.exists_transfer [Nonempty M] (h : IsPLCoordinatesOn Φ N P)
    (hFM : F ⊆ (𝓡∂ 3).boundary M) {g : (Fin 2 → ℝ) → M}
    (hgN : MapsTo g (plBall 2) (interior N))
    (hgF : ∀ w : plSphere 1, F ∈ 𝓝[(𝓡∂ 3).boundary M] g w) (γ : C(plSphere 1, F))
    (hγ : ∀ w, (γ w : M) = g w) (hγn : ¬ γ.Nullhomotopic) {X : Set (ι → ℝ)}
    (hX : IsPLManifoldSet 3 X) (hXN : X ⊆ Φ '' interior N)
    (hXg : ∀ w ∈ plBall 2, X ∈ 𝓝[Φ '' N] Φ (g w)) :
    ∃ (V : Set (ι → ℝ)) (ρ : C((plBoundary 3 X ∩ V : Set (ι → ℝ)), F)),
      IsOpen V ∧
      (∃ hrim : ∀ w : plSphere 1, Φ (g w) ∈ plBoundary 3 X ∩ V,
        ∀ δ : C(plSphere 1, F), (∀ w, δ w = ρ ⟨Φ (g w), hrim w⟩) → ¬ δ.Nullhomotopic) ∧
      ∀ j, IsPLDiscIn X (plBoundary 3 X ∩ V) j → ∀ δ : C(plSphere 1, F),
        (∀ (w : plSphere 1) (hw : j w ∈ plBoundary 3 X ∩ V), δ w = ρ ⟨j w, hw⟩) →
        ¬ δ.Nullhomotopic →
        ∃ f : (Fin 2 → ℝ) → M, IsPLEmbeddingOn (𝓡∂ 3) f (plBall 2) ∧
          f '' plBall 2 ∩ (𝓡∂ 3).boundary M = f '' plSphere 1 ∧
          ∃ γ : C(plSphere 1, F), (∀ t : plSphere 1, (γ t : M) = f t) ∧ ¬ γ.Nullhomotopic := by
  let ψ := Function.invFunOn Φ N
  have hψ : ∀ z ∈ N, ψ (Φ z) = z := fun z hz ↦ h.injOn.leftInvOn_invFunOn hz
  -- the open set over the interior of the surface, and the one where `X` fills the polyhedron
  let UF : Set M := ⋃₀ {U | IsOpen U ∧ U ∩ (𝓡∂ 3).boundary M ⊆ F}
  have hUF : IsOpen UF := isOpen_sUnion fun U hU ↦ hU.1
  obtain ⟨VF, hVF, hVFeq⟩ := continuousOn_iff'.1 h.continuousOn_invFunOn (UF ∩ interior N)
    (hUF.inter isOpen_interior)
  let VX : Set (ι → ℝ) := ⋃₀ {G | IsOpen G ∧ G ∩ Φ '' N ⊆ X}
  let V := VF ∩ VX
  have hV : IsOpen V := hVF.inter (isOpen_sUnion fun G hG ↦ hG.1)
  have hback : ∀ y ∈ plBoundary 3 X ∩ V, ψ y ∈ F ∧ y ∈ Φ '' N := by
    rintro y ⟨hy, hyF, G, ⟨hG, hGX⟩, hyG⟩
    obtain ⟨z, hz, rfl⟩ := hXN hy.1
    have hzN := interior_subset hz
    have hzb : z ∈ (𝓡∂ 3).boundary M :=
      h.mem_boundary hz (mem_nhdsWithin.2 ⟨G, hG, hyG, hGX⟩) hy
    obtain ⟨hzU, -⟩ := (hVFeq.superset ⟨hyF, mem_image_of_mem Φ hzN⟩).1
    change ψ (Φ z) ∈ UF at hzU
    rw [hψ z hzN] at hzU ⊢
    obtain ⟨U, ⟨-, hUF⟩, hzU⟩ := hzU
    exact ⟨hUF ⟨hzU, hzb⟩, mem_image_of_mem Φ hzN⟩
  have hρc : ContinuousOn ψ (plBoundary 3 X ∩ V) :=
    h.continuousOn_invFunOn.mono fun y hy ↦ (hback y hy).2
  let ρ : C((plBoundary 3 X ∩ V : Set (ι → ℝ)), F) :=
    ⟨fun y ↦ ⟨ψ y, (hback y y.2).1⟩,
      (continuousOn_iff_continuous_domRestrict.1 hρc).subtype_mk _⟩
  have hrimB : ∀ w : plSphere 1, g w ∈ (𝓡∂ 3).boundary M ∧ g w ∈ interior N := fun w ↦
    ⟨hFM (hγ w ▸ (γ w).2), hgN w.2.1⟩
  have hrim : ∀ w : plSphere 1, Φ (g w) ∈ plBoundary 3 X ∩ V := fun w ↦ by
    obtain ⟨hb, hN⟩ := hrimB w
    have hzN := interior_subset hN
    have hnear := hXg w w.2.1
    obtain ⟨G, hG, hgG, hGX⟩ := mem_nhdsWithin.1 hnear
    refine ⟨h.mem_plBoundary hX (hXN.trans (image_mono interior_subset)) hzN
      (hGX ⟨hgG, mem_image_of_mem Φ hzN⟩) hb, ?_, G, ⟨hG, hGX⟩, hgG⟩
    obtain ⟨U, hU, hwU, hUsub⟩ := mem_nhdsWithin.1 (hgF w)
    refine (hVFeq.subset ⟨?_, mem_image_of_mem Φ hzN⟩).1
    change ψ (Φ (g w)) ∈ UF ∩ interior N
    rw [hψ _ hzN]
    exact ⟨⟨U, ⟨hU, hUsub⟩, hwU⟩, hN⟩
  refine ⟨V, ρ, hV, ⟨hrim, fun δ hδ ↦ ?_⟩, fun j hj δ hδ hδn ↦ ?_⟩
  · have : δ = γ := ContinuousMap.ext fun w ↦ Subtype.ext <| by
      rw [hδ w, hγ w]
      exact hψ _ (interior_subset (hrimB w).2)
    exact this ▸ hγn
  have hsub := plSphere_subset_plBall 1
  have hjN : MapsTo j (plBall 2) (Φ '' N) := fun w hw ↦
    image_mono interior_subset (hXN (hj.mapsTo hw))
  have hjΦ : ∀ w ∈ plBall 2, Φ (ψ (j w)) = j w := fun w hw ↦ Function.invFunOn_eq (hjN hw)
  have hclosed := isCompact_plBall 2
  have hPL := h.isPLMapOn_invFunOn hclosed.isClosed hj.isPiecewiseAffineOn hjN
  have hinj : InjOn (ψ ∘ j) (plBall 2) := fun a ha b hb hab ↦ hj.injOn ha hb <| by
    rw [← hjΦ a ha, ← hjΦ b hb]
    exact congrArg Φ hab
  refine ⟨ψ ∘ j, ⟨hPL, ?_⟩, subset_antisymm ?_ ?_, δ, fun w ↦ ?_, hδn⟩
  · have := isCompact_iff_compactSpace.1 hclosed
    exact ((continuousOn_iff_continuous_domRestrict.1 hPL.1).isClosedEmbedding
      (injOn_iff_injective.1 hinj)).isEmbedding
  · rintro _ ⟨⟨w, hw, rfl⟩, hb⟩
    have hwB : j w ∈ plBoundary 3 X := by
      have := h.mem_plBoundary hX (hXN.trans (image_mono interior_subset))
        (Function.invFunOn_mem (hjN hw)) (by rw [hjΦ w hw]; exact hj.mapsTo hw) hb
      rwa [hjΦ w hw] at this
    obtain ⟨w', hw', heq⟩ := hj.inter_plBoundary.subset ⟨mem_image_of_mem j hw, hwB⟩
    exact ⟨w', hw', congrArg ψ heq⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨mem_image_of_mem _ (hsub hw),
      hFM (hback _ (hj.rim_subset (mem_image_of_mem j hw))).1⟩
  · rw [hδ w (hj.rim_subset (mem_image_of_mem j w.2))]
    rfl

end Canon
