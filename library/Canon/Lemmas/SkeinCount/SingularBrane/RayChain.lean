/-
The chains of the rays of a vector field on a Lagrangian.
-/
import Canon.Lemmas.Manifold.ProperFunction
import Canon.Lemmas.SkeinCount.SingularBrane
import Canon.Lemmas.SkeinCount.SingularBrane.DualField
import Canon.Lemmas.SkeinCount.SingularBrane.VectorRays

/-!
# The chains of the rays over a Lagrangian

A Riemannian metric makes of a vector field `ξ` on a Lagrangian a field of covectors.  If the zeros
of `ξ` are transverse, a fundamental chain of the Lagrangian is the boundary of a chain on the rays
through these covectors, and of a chain on the opposite rays, up to chains off the Lagrangian and
the fibres over the zeros.  The chains can be taken such that in the boundary of their sum the parts
on these fibres cancel.

## Main results

* `SkeinsOnBranes.exists_rayChains`: the two chains.
-/

open AlgebraicTopology Bundle Set Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

section Metric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ F fun m : M => TangentSpace I m)

private theorem continuous_inner :
    Continuous fun v : TangentBundle I M => (⟨v.1, g.inner v.1 v.2⟩ : CotangentBundle I M) := by
  have h1 : ContMDiff I.tangent (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞ fun v : TangentBundle I M =>
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun m : M => TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ) v.1 (g.inner v.1) :=
    g.contMDiff.comp (contMDiff_proj (TangentSpace I))
  have h2 : ContMDiff I.tangent I.tangent ∞ fun v : TangentBundle I M => TotalSpace.mk' F v.1 v.2 :=
    contMDiff_id
  exact (ContMDiff.clm_bundle_apply (F₂ := F →L[ℝ] ℝ)
    (E₂ := fun m : M => TangentSpace I m →L[ℝ] Trivial M ℝ m) h1 h2).continuous

private theorem injective_inner : Function.Injective
    fun v : TangentBundle I M => (⟨v.1, g.inner v.1 v.2⟩ : CotangentBundle I M) := by
  rintro ⟨m, v⟩ ⟨m', w⟩ h
  obtain ⟨rfl, h⟩ := TotalSpace.mk.inj h
  exact congrArg _ (sub_eq_zero.1 ((inner_eq_zero_iff g).1 ((map_sub _ v w).trans
    (sub_eq_zero.2 (eq_of_heq h)))))

end Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **The chains of the rays of a vector field** `ξ` with transverse zeros on a Lagrangian `M` of
dimension `3` in `X`, for a locally finite cycle `l` of `M`: a chain of the rays through the
covectors of `ξ`, and one of the opposite rays.  The boundary of their sum is twice the image of
`l`, up to a chain off `M`. -/
theorem exists_rayChains {i : C(M, X)} (hi : Topology.IsClosedEmbedding i)
    (T : CotangentTube σ (𝓡 3) i)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      fun m : M => TangentSpace (𝓡 3) m) {ξ : ∀ m : M, TangentSpace (𝓡 3) m}
    (hξ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m : M => (⟨m, ξ m⟩ : TangentBundle (𝓡 3) M))
    (hξ' : Manifold.Transverse (𝓡 3) (𝓡 3) (𝓡 3).tangent
      (fun m => (⟨m, ξ m⟩ : TangentBundle (𝓡 3) M)) fun m => ⟨m, 0⟩)
    {l : locallyFiniteChains M 3} (hl : locallyFiniteBoundary 2 l = 0) :
    ∃ d₁ d₂ : locallyFiniteChains X 4,
      IsRayChain T hi.isProperMap (fun m => g.inner m (ξ m)) l d₁ ∧
      IsRayChain T hi.isProperMap (fun m => -g.inner m (ξ m)) l d₂ ∧
      locallyFiniteBoundary 3 (d₁ + d₂) - 2 • locallyFinitePush 3 hi.isProperMap l ∈
        locallyFiniteChainsIn (range i)ᶜ 3 := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  have : T2Space M := hi.isEmbedding.t2Space
  have : SigmaCompactSpace M := hi.sigmaCompactSpace
  obtain ⟨f, hf, hfc⟩ := exists_contMDiff_isCompact_preimage_Iic 𝓘(ℝ, E) X
  let γ (v : TangentBundle (𝓡 3) M) : CotangentBundle (𝓡 3) M := ⟨v.1, g.inner v.1 v.2⟩
  let D : Set (TangentBundle (𝓡 3) M) := γ ⁻¹' T.domain
  let Φ : TangentBundle (𝓡 3) M → X := T.toFun ∘ γ
  have hγ0 (m : M) : γ ⟨m, 0⟩ = ⟨m, 0⟩ := congrArg (TotalSpace.mk m) (map_zero (g.inner m))
  have hD0 (m : M) : γ ⟨m, 0⟩ ∈ T.domain := hγ0 m ▸ T.zero_mem_domain m
  have hΦ0 (m : M) : Φ ⟨m, 0⟩ = i m := (congrArg T.toFun (hγ0 m)).trans (T.apply_zero m)
  have hinj : InjOn Φ D := T.injOn.comp (injective_inner g).injOn fun v hv => hv
  have hΦ : ContinuousOn Φ D := T.isLocalDiffeomorphOn.contMDiffOn.continuousOn.comp
    (continuous_inner g).continuousOn fun v hv => hv
  obtain ⟨d₁, d₂, h1, h2, h3, h4, h5⟩ := exists_rayChains_of_tube (d := 2)
    finrank_euclideanSpace_fin even_two hξ hξ' (T.isOpen_domain.preimage (continuous_inner g)) hD0
    hΦ hinj hi.isProperMap hΦ0 hf.continuous hfc hl
  have hne : Φ '' {v ∈ D | v.2 ≠ 0} ⊆ (range i)ᶜ := by
    rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩ ⟨m, hm⟩
    have h := hinj (hD0 m) hv ((hΦ0 m).trans hm)
    exact hv0 (h ▸ rfl)
  have hend {α : ∀ m : M, TangentSpace (𝓡 3) m →L[ℝ] ℝ} (hα : ∀ m, ξ m = 0 → α m = 0) :
      Φ '' {v ∈ D | ξ v.1 = 0 ∨ v.2 ≠ 0} ⊆ (range i)ᶜ ∪ T.toFun '' {p ∈ T.domain | α p.1 = 0} := by
    rintro _ ⟨v, ⟨hv, hv0 | hv0⟩, rfl⟩
    · exact .inr ⟨γ v, ⟨hv, hα _ hv0⟩, rfl⟩
    · exact .inl (hne ⟨v, ⟨hv, hv0⟩, rfl⟩)
  have hα (m : M) (hm : ξ m = 0) : g.inner m (ξ m) = 0 := (inner_eq_zero_iff g).2 hm
  refine ⟨d₁, d₂, ⟨fun s hs t => ?_, fun s hs t => hend hα (h3 s hs t)⟩,
    ⟨fun s hs t => ?_, fun s hs t => hend (fun m hm => neg_eq_zero.2 (hα m hm)) (h4 s hs t)⟩,
    fun s hs t => hne (h5 s hs t)⟩
  · obtain ⟨v, ⟨hv, hr⟩, h⟩ := h1 s hs t
    exact ⟨γ v, ⟨hv, hr.map (g.inner v.1).toLinearMap⟩, h⟩
  · obtain ⟨v, ⟨hv, hr⟩, h⟩ := h2 s hs t
    have h6 := hr.map (g.inner v.1).toLinearMap
    rw [map_neg] at h6
    exact ⟨γ v, ⟨hv, sameRay_neg_swap.2 h6⟩, h⟩

end SkeinsOnBranes
