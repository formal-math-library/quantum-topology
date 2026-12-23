/-
The three-sphere has no closed incompressible surface.
-/
import Canon.Lemmas.Manifold3.CompressingLevel
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.Obstructions
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# No incompressible surface in the three-sphere

A closed surface of the three-sphere is not the whole sphere, so a chart that omits one point only
carries it into three-space.  There a surface of positive genus has a compressing disc, which is
carried back to the sphere.

## Main results

* `Manifold3.not_isClosedIncompressibleSurface_threeSphere`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A chart defined on all of a smooth surface carries it to a smooth surface. -/
theorem IsSmoothSurface.image_partialDiffeomorph {S : Set M} (hS : IsSmoothSurface S)
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M (EuclideanSpace ℝ (Fin 3)) ∞) (hsub : S ⊆ Φ.source) :
    IsSmoothSurface (Φ '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Ψ, hxΨ, himg⟩ := hS x hx
  let e := Φ.toOpenPartialHomeomorph.symm.trans Ψ.toOpenPartialHomeomorph
  have hinv : Φ.symm (Φ x) = x := Φ.left_inv (hsub hx)
  refine ⟨⟨e.toPartialEquiv, e.open_source, e.open_target,
    Ψ.contMDiffOn_toFun.comp (Φ.contMDiffOn_invFun.mono inter_subset_left) fun y hy => hy.2,
    Φ.contMDiffOn_toFun.comp (Ψ.contMDiffOn_invFun.mono inter_subset_left) fun y hy => hy.2⟩,
    ⟨Φ.map_source (hsub hx), ?_⟩, ?_⟩
  · show Φ.symm (Φ x) ∈ Ψ.source
    rwa [hinv]
  · ext y
    constructor
    · rintro ⟨z, ⟨hz, w, hw, rfl⟩, rfl⟩
      have hzw : Φ.symm (Φ w) = w := Φ.left_inv (hsub hw)
      have hwΨ : w ∈ Ψ.source := hzw ▸ hz.2
      refine ⟨e.map_source hz, ?_⟩
      show Ψ (Φ.symm (Φ w)) ∈ TopManifold.coordPlane 3 2
      rw [hzw]
      exact (himg.subset ⟨w, ⟨hwΨ, hw⟩, rfl⟩).2
    · rintro ⟨hy, hyp⟩
      obtain ⟨w, ⟨hwΨ, hw⟩, hwy⟩ := himg.superset ⟨hy.1, hyp⟩
      have hzw : Φ.symm (Φ w) = w := Φ.left_inv (hsub hw)
      refine ⟨Φ w, ⟨⟨Φ.map_source (hsub hw), ?_⟩, w, hw, rfl⟩, ?_⟩
      · show Φ.symm (Φ w) ∈ Ψ.source
        rwa [hzw]
      · show Ψ (Φ.symm (Φ w)) = y
        rw [hzw, hwy]

/-- A compressing disc in the chart of a surface gives one of the surface. -/
theorem IsCompressingDisc.preimage_partialDiffeomorph {S : Set M}
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M (EuclideanSpace ℝ (Fin 3)) ∞) (hsub : S ⊆ Φ.source)
    (htgt : Φ.target = univ) (h : IsCompressingDisc (Φ '' S) D) :
    IsCompressingDisc S (Φ.symm '' D) := by
  obtain ⟨⟨f, ⟨U, hU, hDU, hf⟩, hinj, hd, hfD, hfC⟩, hb⟩ := h
  have ht : ∀ y, y ∈ Φ.target := fun y => htgt ▸ mem_univ y
  have hinj' : Injective Φ.symm := fun a b hab => Φ.symm.injOn (ht a) (ht b) hab
  have hDS : Φ.symm '' (D ∩ Φ '' S) = Φ.symm '' D ∩ S := by
    rw [image_inter hinj', image_image]
    congr 1
    exact (image_congr fun x hx => Φ.left_inv (hsub hx)).trans (image_id' S)
  refine ⟨⟨Φ.symm ∘ f, ⟨U, hU, hDU, Φ.contMDiffOn_invFun.comp hf fun z _ => ht _⟩,
    fun a ha b hb hab => hinj ha hb (hinj' hab), fun z hz => ?_,
    by rw [image_comp, hfD], by rw [image_comp, hfC, hDS]⟩, ?_⟩
  · have hl := Φ.symm.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (x := f z) (ht _)
    show Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Φ.symm ∘ f) z)
    rw [mfderiv_comp z (hl.mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hU.mem_nhds (hDU hz))).mdifferentiableAt (by simp))]
    exact (hl.mfderivToContinuousLinearEquiv (by simp)).injective.comp (hd z hz)
  · rintro ⟨d, hde, hdC⟩
    set e : ↥(Φ '' S) → ↥S := fun y => ⟨Φ.symm y, by
      obtain ⟨x, hx, hxy⟩ := y.2
      rw [← hxy]
      exact (Φ.left_inv (hsub hx)).symm ▸ hx⟩
    have hΦ : Continuous fun x : S => (⟨Φ x, mem_image_of_mem _ x.2⟩ : ↥(Φ '' S)) :=
      (Φ.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
        fun x => hsub x.2).subtype_mk _
    have he : Continuous e := (Φ.contMDiffOn_invFun.continuousOn.comp_continuous
      continuous_subtype_val fun y => ht _).subtype_mk _
    let E : ↥S ≃ₜ ↥(Φ '' S) :=
      { toFun := fun x => ⟨Φ x, mem_image_of_mem _ x.2⟩
        invFun := e
        left_inv := fun x => Subtype.ext (Φ.left_inv (hsub x.2))
        right_inv := fun y => Subtype.ext (Φ.right_inv (ht _))
        continuous_toFun := hΦ
        continuous_invFun := he }
    refine hb ⟨E ∘ d, E.isEmbedding.comp hde, ?_⟩
    rw [image_comp, hdC]
    ext y
    constructor
    · rintro ⟨x, ⟨w, hw, hwx⟩, rfl⟩
      show Φ (x : M) ∈ D
      rw [← hwx, show Φ (Φ.symm w) = w from Φ.right_inv (ht w)]
      exact hw
    · intro hy
      exact ⟨E.symm y, ⟨(y : EuclideanSpace ℝ (Fin 3)), hy, rfl⟩, E.apply_symm_apply y⟩

/-- **The three-sphere has no closed incompressible surface.** -/
theorem not_isClosedIncompressibleSurface_threeSphere
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : ¬ IsClosedIncompressibleSurface S := by
  rintro ⟨hS, ⟨g, hg, hT⟩, hno⟩
  obtain ⟨p, hp⟩ : ∃ p, p ∉ S := by
    by_contra! hall
    obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    obtain ⟨Φ, hx, himg⟩ := hS x (hall x)
    have hsub : Φ.target ⊆ TopManifold.coordPlane 3 2 := fun y hy =>
      (himg.subset ⟨Φ.symm y, ⟨Φ.map_target hy, hall _⟩, Φ.right_inv hy⟩).2
    have h := interior_maximal hsub Φ.open_target (Φ.map_source hx)
    rw [TopManifold.interior_coordPlane (by norm_num : 2 < 3)] at h
    exact h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) (-p)
  have hc : c = stereographic' 3 p := by
    have h : c = stereographic' 3 (-(-p)) := rfl
    simpa only [neg_neg] using h
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)) ∞ :=
    ⟨c.toPartialEquiv, c.open_source, c.open_target, contMDiffOn_chart, contMDiffOn_chart_symm⟩
  have hsub : S ⊆ Φ.source := fun x hx => by
    show x ∈ c.source
    rw [hc, stereographic'_source]
    exact fun h => hp ((mem_singleton_iff.1 h) ▸ hx)
  have htgt : Φ.target = univ := by
    show c.target = univ
    rw [hc, stereographic'_target]
  have := hT.compactSpace
  have hcont : Continuous fun x : S => Φ x :=
    c.continuousOn.comp_continuous continuous_subtype_val fun x => hsub x.2
  have hemb : IsEmbedding fun x : S => Φ x :=
    (hcont.isClosedEmbedding fun a b h => Subtype.ext (c.injOn (hsub a.2) (hsub b.2) h)).isEmbedding
  have himg : (range fun x : S => Φ x) = Φ '' S := (image_eq_range _ _).symm
  obtain ⟨D, hD⟩ := (hS.image_partialDiffeomorph Φ hsub).exists_isCompressingDisc
    (himg ▸ isCompact_range hcont) hg
    (hT.of_homeomorph (hemb.toHomeomorph.trans (Homeomorph.setCongr himg)))
  exact hno _ (hD.preimage_partialDiffeomorph Φ hsub htgt)

end Manifold3
