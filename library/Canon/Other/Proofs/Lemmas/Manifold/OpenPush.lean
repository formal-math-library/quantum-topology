import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# Local diffeomorphisms of an open set onto an open set

An injective orientation-preserving local diffeomorphism of an open set, as is the gluing map of a
surgery off the cores, restricts to an open embedding.

## Main definitions

* `Canon.IsOpenPush`
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon

open UnknotTube (V)

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {J : ModelWithCorners ℝ V H}
  {J' : ModelWithCorners ℝ V H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N]
  {o : ManifoldOrientation J M} {o' : ManifoldOrientation J' N} {U : Set M} {f : M → N}

/-- An injective orientation-preserving local diffeomorphism of an open set. -/
structure IsOpenPush (o : ManifoldOrientation J M) (o' : ManifoldOrientation J' N)
    (U : Set M) (f : M → N) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The map is injective there. -/
  injOn : InjOn f U
  /-- The map is a local diffeomorphism there. -/
  isLocalDiffeomorphAt : ∀ p ∈ U, IsLocalDiffeomorphAt J J' ∞ f p
  /-- The map preserves orientation there. -/
  preservesOrientationAt : ∀ p ∈ U, PreservesOrientationAt o o' f p

/-- The gluing map of a surgery is such a map off the cores. -/
theorem IsFramedSurgeryGluing.isOpenPush {M N : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace V N]
    [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
    {ι : Type*} {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {f : M → N}
    (h : IsFramedSurgeryGluing o o' τ σ f) :
    IsOpenPush o o' (⋃ i, coreCircle (τ i))ᶜ f :=
  ⟨h.isOpen_compl_core, h.injOn, fun _ hp => h.isLocalDiffeomorphAt hp,
    fun _ hp => h.preservesOrientationAt hp⟩

/-- Such a map restricted to its set is an open embedding. -/
theorem IsOpenPush.isOpenEmbedding (h : IsOpenPush o o' U f) :
    IsOpenEmbedding (U.domRestrict f) := by
  refine .of_continuous_injective_isOpenMap (ContinuousOn.domRestrict fun p hp =>
      (h.isLocalDiffeomorphAt p hp).contMDiffAt.continuousAt.continuousWithinAt)
    (fun p q e => Subtype.ext (h.injOn p.2 q.2 e)) fun S hS => ?_
  obtain ⟨S', hS', rfl⟩ := isOpen_induced_iff.1 hS
  rw [show U.domRestrict f '' (Subtype.val ⁻¹' S') = f '' (U ∩ S') by
    ext x; simp [domRestrict]; grind]
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨Φ, hqΦ, hΦ⟩ := h.isLocalDiffeomorphAt q hq.1
  refine ⟨Φ '' (Φ.source ∩ (U ∩ S')), ?_, Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (Φ.open_source.inter (h.isOpen.inter hS')) inter_subset_left, ⟨q, ⟨hqΦ, hq⟩, (hΦ hqΦ).symm⟩⟩
  rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
  exact ⟨r, hr', hΦ hr⟩

end Canon

end
