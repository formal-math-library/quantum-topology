import Canon.Lemmas.MicrolocalSheaf.Assembly.KernelEmbedding

/-!
# Kernel classes on smaller sets of parameters

The inclusion of a smaller open set of parameters pulls the conormal of the diagonal and the lift
by a family back to the same sets over the smaller set.

## Main statements

* `MicrolocalSheaf.restrictCovectors_kernelLift_inclusion`,
  `MicrolocalSheaf.restrictCovectors_conormalDiagonal_inclusion`.
-/

universe u

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

/-- The inclusion of `M × W'` in `M × W`. -/
abbrev parameterRestriction {W' W : Opens M} (h : W' ≤ W) :
    TopCat.of (M × W') ⟶ TopCat.of (M × W) :=
  TopCat.ofHom ⟨Prod.map id (Opens.inclusion h),
    continuous_id.prodMap (continuous_inclusion h)⟩

/-- The inclusion of `M × (W' × T)` in `M × (W × T)`. -/
abbrev kernelRestriction {W' W : Opens M} (T : Opens ℝ) (h : W' ≤ W) :
    TopCat.of (M × (W' × T)) ⟶ TopCat.of (M × (W × T)) :=
  TopCat.ofHom ⟨Prod.map id (Prod.map (Opens.inclusion h) id),
    continuous_id.prodMap ((continuous_inclusion h).prodMap continuous_id)⟩

/-- The inclusion of a smaller set of parameters is a smooth open embedding. -/
theorem isSmoothOpenEmbedding_parameterRestriction [IsManifold 𝓘(ℝ, E) ∞ M] {W' W : Opens M}
    (h : W' ≤ W) : IsSmoothOpenEmbedding (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (parameterRestriction h) :=
  IsSmoothOpenEmbedding.refl.prodMap (.inclusion h)

/-- The inclusion of a smaller set of parameters, over times, is a smooth open embedding. -/
theorem isSmoothOpenEmbedding_kernelRestriction [IsManifold 𝓘(ℝ, E) ∞ M] {W' W : Opens M}
    (T : Opens ℝ) (h : W' ≤ W) :
    IsSmoothOpenEmbedding (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelRestriction T h) :=
  IsSmoothOpenEmbedding.refl.prodMap ((IsSmoothOpenEmbedding.inclusion h).prodMap .refl)

/-- The conormal of the diagonal pulls back to the conormal over the smaller set. -/
theorem restrictCovectors_conormalDiagonal_inclusion {W' W : Opens M} (h : W' ≤ W) :
    restrictCovectors (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (parameterRestriction h)
      (conormalDiagonal W) = conormalDiagonal W' := by
  have hd : ∀ z : M × W', (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (parameterRestriction h) z : E × E →L[ℝ] E × E) = ContinuousLinearMap.id ℝ (E × E) :=
    fun z ↦ (hasMFDerivAt_prodMap_id (hasMFDerivAt_id (I := 𝓘(ℝ, E)) z.1)
      (hasMFDerivAt_inclusion h z.2)).mfderiv
  ext R
  constructor
  · rintro ⟨Q, ⟨q, hq, y, hy, h₁, h₂⟩, hR₁, hR₂⟩
    rw [hd] at hR₂
    have hR₂ : (R.2 : E × E →L[ℝ] ℝ) = Q.2 := hR₂.trans (ContinuousLinearMap.comp_id _)
    refine ⟨q, hq, R.proj.2, ?_, ?_, hR₂.trans h₂⟩
    · exact (congrArg (fun z ↦ ((z.2 : W) : M)) (hR₁.symm.trans h₁)).trans hy
    · exact Prod.ext ((congrArg Prod.fst hR₁).symm.trans (congrArg Prod.fst h₁)) rfl
  · rintro ⟨q, hq, y, hy, h₁, h₂⟩
    refine ⟨⟨(q.proj, Opens.inclusion h y), R.2⟩, ⟨q, hq, Opens.inclusion h y, hy, rfl, h₂⟩,
      (congrArg (parameterRestriction h) h₁).symm, ?_⟩
    rw [hd]
    exact (ContinuousLinearMap.comp_id _).symm

/-- The lift by a family pulls back to the lift over the smaller set. -/
theorem restrictCovectors_kernelLift_inclusion
    (A : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M)
    {W' W : Opens M} (T : Opens ℝ) (h : W' ≤ W) :
    restrictCovectors (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
      (kernelRestriction T h) (kernelLift A W T) = kernelLift A W' T := by
  have hd : ∀ z : M × (W' × T), (mfderiv (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelRestriction T h) z :
        E × E × ℝ →L[ℝ] E × E × ℝ) = ContinuousLinearMap.id ℝ (E × E × ℝ) :=
    fun z ↦ (hasMFDerivAt_prodMap_id (hasMFDerivAt_id (I := 𝓘(ℝ, E)) z.1)
      (hasMFDerivAt_prodMap_id (hasMFDerivAt_inclusion h z.2.1)
        (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) z.2.2))).mfderiv
  ext R
  constructor
  · rintro ⟨Q, ⟨q, hq, y, t, hy, h₁, h₂⟩, hR₁, hR₂⟩
    rw [hd] at hR₂
    have hR₂ : (R.2 : E × E × ℝ →L[ℝ] ℝ) = Q.2 := hR₂.trans (ContinuousLinearMap.comp_id _)
    refine ⟨q, hq, R.proj.2.1, t, ?_, ?_, hR₂.trans h₂⟩
    · exact (congrArg (fun z ↦ ((z.2.1 : W) : M)) (hR₁.symm.trans h₁)).trans hy
    · exact Prod.ext ((congrArg Prod.fst hR₁).symm.trans (congrArg Prod.fst h₁))
        (Prod.ext rfl ((congrArg (fun z ↦ z.2.2) hR₁).symm.trans (congrArg (fun z ↦ z.2.2) h₁)))
  · rintro ⟨q, hq, y, t, hy, h₁, h₂⟩
    refine ⟨⟨((A (t, q)).proj, Opens.inclusion h y, t), R.2⟩,
      ⟨q, hq, Opens.inclusion h y, t, hy, rfl, h₂⟩,
      (congrArg (kernelRestriction T h) h₁).symm, ?_⟩
    rw [hd]
    exact (ContinuousLinearMap.comp_id _).symm

end MicrolocalSheaf
