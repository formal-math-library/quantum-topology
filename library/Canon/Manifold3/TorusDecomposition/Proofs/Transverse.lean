/-
General position of the tori of two decompositions.
-/
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Lemmas.NormalSurfaces.TorusFamily.Interface
import Canon.Manifold3.TorusDecomposition.Proofs.DefiningFunction
import Canon.Lemmas.NormalSurfaces.TorusFamily.Push
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.RegularCrossing

/-!
# General position of two families of tori

The union of the tori of a decomposition is the regular zero level of a smooth function, so almost
every nearby level is transverse to the union of the tori of another decomposition, and a smooth
ambient isotopy carries the first union onto it.

## Main results

* `NormalSurfaces.TorusFamily.exists_definingFunction_tori`: the function of one decomposition.
* `NormalSurfaces.TorusFamily.exists_transverse_image`: two decompositions, one of them moved so
  that their tori cross transversely.
-/

open Set Filter Manifold3 MeasureTheory
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.TorusFamily

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {𝒯 𝒯' : Set (Set M)}

/-- **The tori of a decomposition are a regular level**: their union is, in an open set around it,
the zero set of a smooth function without critical point on it. -/
theorem exists_definingFunction_tori (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) :
    ∃ (U : Set M) (F : M → ℝ), IsOpen U ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F ∧
      ⋃₀ 𝒯 = {x ∈ U | F x = 0} ∧ ∀ x ∈ ⋃₀ 𝒯, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x ≠ 0 := by
  obtain ⟨c, hc, hc0, -⟩ := exists_collar h
  have htor := fun T (hT : T ∈ 𝒯) => isIncompressibleTorus_of_mem h hT
  refine exists_definingFunction ((finite h).isCompact_sUnion fun T hT => isCompact (htor T hT))
    (sUnion_subset fun _ hT => subset_interior_of_mem h hT)
    ⟨fun p => c (p.1, (p.2 : ℝ)), hc.comp
      (Topology.IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal), hc0⟩ ?_
  rintro x ⟨T, hT, hxT⟩
  obtain ⟨g, hg, rfl⟩ := exists_isSmoothEmbedding (htor T hT)
  obtain ⟨y, rfl⟩ := hxT
  obtain ⟨O, f, hO, hyO, hf, hfz, hreg⟩ := exists_sliceFunction
    (by simp [Module.finrank_prod]) hg (subset_interior_of_mem h hT (mem_range_self y))
  have hrest : IsClosed (⋃₀ (𝒯 \ {range g})) := ((finite h).sdiff.isCompact_sUnion
    fun T hT => isCompact (htor T hT.1)).isClosed
  refine ⟨O ∩ (⋃₀ (𝒯 \ {range g}))ᶜ, f, hO.inter hrest.isOpen_compl, ⟨hyO, ?_⟩,
    hf.mono inter_subset_left, fun z hz => ⟨?_, fun h0 => ⟨_, hT, (hfz z hz.1).2 h0⟩⟩, hreg⟩
  · rintro ⟨R, ⟨hR, hne⟩, hyR⟩
    exact disjoint_left.1 (pairwiseDisjoint h hR hT hne) hyR (mem_range_self y)
  · rintro ⟨R, hR, hzR⟩
    refine (hfz z hz.1).1 ?_
    by_cases e : R = range g
    · exact e ▸ hzR
    · exact absurd ⟨R, ⟨hR, e⟩, hzR⟩ hz.2

/-- **General position**: after a smooth ambient isotopy the tori of a decomposition meet those of
another transversely, both unions being regular levels. -/
theorem exists_transverse_image [SecondCountableTopology M] [CompactSpace M]
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯') :
    ∃ φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      TorusUniqueness.IsMovedTo univ (⋃₀ 𝒯) (⋃₀ (image φ '' 𝒯)) ∧
      ∃ (U V : Set M) (F G : M → ℝ), IsOpen U ∧ IsOpen V ∧
        ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ F ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G ∧
        ⋃₀ (image φ '' 𝒯) = {x ∈ U | F x = 0} ∧ ⋃₀ 𝒯' = {x ∈ V | G x = 0} ∧
        (∀ x ∈ ⋃₀ (image φ '' 𝒯), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x ≠ 0) ∧
        (∀ x ∈ ⋃₀ 𝒯', mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x ≠ 0) ∧
        ∀ x ∈ ⋃₀ (image φ '' 𝒯) ∩ ⋃₀ 𝒯', ∃ v : E3,
          mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v = (0 : ℝ) ∧
            mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x v ≠ (0 : ℝ) := by
  obtain ⟨U, F, hU, hF, hSU, hFreg⟩ := exists_definingFunction_tori h
  obtain ⟨V, G, hV, hG, hTV, hGreg⟩ := exists_definingFunction_tori h'
  obtain ⟨W, δ, ψ, hW, -, hδ, hWreg, hψ, hψ0, ⟨K, hK, hKi, hoff⟩, hlevel⟩ := exists_push
    ((finite h).isCompact_sUnion fun T hT => isCompact (isIncompressibleTorus_of_mem h hT))
    (sUnion_subset fun _ hT => subset_interior_of_mem h hT) hU hF hSU hFreg
  obtain ⟨c, hc, hcr⟩ := not_subset.1 fun hsub => by
    have := measure_mono_null (show Ioo (-δ) δ ⊆ _ from hsub)
      (Canon.volume_image_critical_onLevel_eq_zero isOpen_univ hF.contMDiffOn hV hG.contMDiffOn)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  have himg : ⋃₀ (image (ψ c) '' 𝒯) = {x ∈ W | F x = c} := by
    rw [← image_sUnion, hlevel c (abs_lt.2 hc)]
  have hd : ∀ x, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => F y - c) x =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x := fun x =>
    (((hF.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.sub
      (hasMFDerivAt_const c x)).congr_mfderiv (sub_zero _)).mfderiv
  refine ⟨ψ c, ⟨K, fun t => ψ (t * c), hK, subset_univ K, hKi, fun t => hoff _,
    hψ.comp ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd), by simp [hψ0],
    by simp [image_sUnion]⟩, W, V, fun y => F y - c, G, hW, hV, hF.sub contMDiff_const, hG,
    by simpa [sub_eq_zero] using himg, hTV,
    fun x hx => by rw [hd]; exact (hWreg x (himg.le hx).1).2,
    hGreg, fun x ⟨hx, hx'⟩ => ?_⟩
  simp only [hd]
  by_contra hno
  push Not at hno
  obtain ⟨hxW, hxc⟩ := himg.le hx
  obtain ⟨hxV, hxG⟩ := hTV.le hx'
  refine hcr ⟨x, ⟨trivial, hxV, hxG,
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1 (hWreg x hxW).1, ?_, hno⟩, hxc⟩
  by_contra hzero
  push Not at hzero
  exact hGreg x hx' (ContinuousLinearMap.ext hzero)

end NormalSurfaces.TorusFamily
