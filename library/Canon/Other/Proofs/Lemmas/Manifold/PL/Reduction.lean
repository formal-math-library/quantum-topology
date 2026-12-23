import Canon.Other.Proofs.Lemmas.Manifold.PL.Neighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.PL.Superlevel
import Canon.Other.Proofs.Lemmas.Manifold.PL.Tower
import Canon.Other.Proofs.Lemmas.Manifold.PL.Transfer

/-!
# Reduction of the loop theorem to finite polyhedra

A surface in the boundary of a 3-manifold that is not π₁-injective gives a finite complex whose
space is a 3-manifold, an open part of its boundary with a map to the surface, and a singular disc
there whose rim stays non-trivial; a disc in the polyhedron with an essential rim gives the disc of
the loop theorem.
-/

open Set Topology Geometry
open scoped Manifold

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsPLManifold (𝓡∂ 3) M] {F : Set M}

/-- A surface in the boundary that is not π₁-injective gives a polyhedral setting for the loop
theorem from which its conclusion can be carried back. -/
theorem exists_polyhedral_setting (hFM : F ⊆ (𝓡∂ 3).boundary M)
    (hF : IsPLSurface (𝓡∂ 3) F) (x : F) (hker : ¬ Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, M)) x)) :
    ∃ (κ : Type) (_ : Fintype κ) (K : SimplicialComplex ℝ (κ → ℝ)) (V : Set (κ → ℝ))
      (ρ : C((plBoundary 3 K.space ∩ V : Set (κ → ℝ)), F)) (f : (Fin 2 → ℝ) → κ → ℝ),
      K.faces.Finite ∧ IsPLManifoldSet 3 K.space ∧ IsOpen V ∧
      IsPiecewiseAffineOn f (plBall 2) ∧ MapsTo f (plBall 2) K.space ∧
      (∃ hrim : ∀ w : plSphere 1, f w ∈ plBoundary 3 K.space ∩ V,
        ∀ δ : C(plSphere 1, F), (∀ w, δ w = ρ ⟨f w, hrim w⟩) → ¬ δ.Nullhomotopic) ∧
      ∀ j, IsPLDiscIn K.space (plBoundary 3 K.space ∩ V) j →
        IsEssential (plBoundary 3 K.space ∩ V) ρ (j '' plSphere 1) →
        ∃ f : (Fin 2 → ℝ) → M, IsPLEmbeddingOn (𝓡∂ 3) f (plBall 2) ∧
          f '' plBall 2 ∩ (𝓡∂ 3).boundary M = f '' plSphere 1 ∧
          ∃ γ : C(plSphere 1, F), (∀ t : plSphere 1, (γ t : M) = f t) ∧ ¬ γ.Nullhomotopic := by
  classical
  have : Nonempty M := ⟨x⟩
  obtain ⟨κ, hκ, Φ, N, P, h, g, hgN, hgA, hgF, γ, hγ, hγn⟩ :=
    exists_coordinates_singular_disc hFM hF x hker
  have hball := isCompact_plBall 2
  -- the open set over the interior of the domain of the coordinates
  obtain ⟨G, hG, hGeq⟩ :=
    continuousOn_iff'.1 h.continuousOn_invFunOn (interior N) isOpen_interior
  have hGN : ∀ y ∈ Φ '' N, y ∈ G → y ∈ Φ '' interior N := fun y hy hyG ↦
    ⟨_, (hGeq.superset ⟨hyG, hy⟩).1, Function.invFunOn_eq hy⟩
  have hcpt : IsCompact (⋃ Q ∈ P, halfSpaceInter Q) :=
    h.image_eq ▸ h.isCompact.image h.continuous
  let C : Set (κ → ℝ) := (Φ ∘ g) '' plBall 2
  have hC : IsCompact C := hball.image_of_continuousOn hgA.1
  have hCN : ∀ y ∈ C, y ∈ Φ '' N ∧ y ∈ G := by
    rintro _ ⟨w, hw, rfl⟩
    have hy : Φ (g w) ∈ Φ '' N := mem_image_of_mem Φ (interior_subset (hgN hw))
    refine ⟨hy, (hGeq.subset ⟨?_, hy⟩).1⟩
    show Function.invFunOn Φ N (Φ (g w)) ∈ interior N
    rw [h.injOn.leftInvOn_invFunOn (interior_subset (hgN hw))]
    exact hgN hw
  obtain ⟨K₀, S, hK₀, hspace, hone, hhalf⟩ := exists_vertexMap_indicator h.finite hcpt hC
    (fun y hy ↦ h.image_eq.subset (hCN y hy).1) hG (fun y hy ↦ (hCN y hy).2)
  rw [← h.image_eq] at hspace
  let l := vertexMap K₀ (S.indicator fun _ ↦ (1 : ℝ))
  have hP : ∀ t ∈ K₀.faces, ∀ v ∈ t, S.indicator (fun _ ↦ (1 : ℝ)) v ≠ 1 / 2 := fun t _ v _ ↦ by
    by_cases hv : v ∈ S <;> simp [hv]
  have hcharts : ∀ y ∈ K₀.space, 1 / 2 ≤ l y → ∃ U f, IsPLChartOn 3 K₀.space U f ∧ y ∈ U := by
    intro y hy hly
    obtain ⟨z, hz, rfl⟩ := hGN y (hspace ▸ hy) (hhalf y hy hly)
    obtain ⟨U, f, hf, hzU, -, -⟩ := h.exists_chart hz
    exact ⟨U, f, hspace.symm ▸ hf, hzU⟩
  obtain ⟨hX, -⟩ := isPLManifoldSet_superlevel hK₀ hP hcharts
  obtain ⟨K, hK, hKspace, -, -⟩ :=
    exists_triangulation_superlevel hK₀ (S.indicator fun _ ↦ (1 : ℝ)) (1 / 2) (S := ∅) finite_empty
  rw [← hKspace] at hX
  have hKN : K.space ⊆ Φ '' interior N := fun y hy ↦ by
    obtain ⟨hy₀, hly⟩ := hKspace.subset hy
    exact hGN y (hspace ▸ hy₀) (hhalf y hy₀ hly)
  have hKg : ∀ w ∈ plBall 2, K.space ∈ 𝓝[Φ '' N] Φ (g w) := by
    intro w hw
    obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1
      (isPiecewiseAffineOn_vertexMap hK₀ (S.indicator fun _ ↦ (1 : ℝ))).1 (Ioi (1 / 2)) isOpen_Ioi
    have hwC : Φ (g w) ∈ C := mem_image_of_mem (Φ ∘ g) hw
    have hwK : Φ (g w) ∈ K₀.space := hspace.symm ▸ (hCN _ hwC).1
    refine mem_nhdsWithin.2 ⟨O, hO, (hOeq.subset ⟨?_, hwK⟩).1, ?_⟩
    · show (1 / 2 : ℝ) < vertexMap K₀ _ (Φ (g w))
      rw [hone _ hwC]
      norm_num
    · rintro y ⟨hyO, hy⟩
      rw [← hspace] at hy
      exact hKspace.superset ⟨hy, le_of_lt (hOeq.superset ⟨hyO, hy⟩).1⟩
  obtain ⟨V, ρ, hV, hrim, hback⟩ := h.exists_transfer hFM hgN hgF γ hγ hγn hX hKN hKg
  refine ⟨κ, hκ, K, V, ρ, Φ ∘ g, hK, hX, hV, hgA,
    fun w hw ↦ mem_of_mem_nhdsWithin (mem_image_of_mem Φ (interior_subset (hgN hw))) (hKg w hw),
    hrim, fun j hj hess ↦ ?_⟩
  have hjc := hj.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1)
  have hjR : ∀ w : plSphere 1, j w ∈ plBoundary 3 K.space ∩ V := fun w ↦
    hj.rim_subset (mem_image_of_mem j w.2)
  let δ : C(plSphere 1, F) := ⟨fun w ↦ ρ ⟨j w, hjR w⟩,
    ρ.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 hjc).subtype_mk _)⟩
  exact hback j hj δ (fun w hw ↦ rfl) (hess.not_nullhomotopic (isCompact_plSphere 1) hjc
    (hj.injOn.mono (plSphere_subset_plBall 1)) hjR fun w ↦ rfl)

end Canon
