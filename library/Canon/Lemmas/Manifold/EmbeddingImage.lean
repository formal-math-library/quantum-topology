import Canon.Lemmas.Manifold.SumElimDiffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Smooth embeddings with equal, open or complementary images

A smooth embedding is determined by its image up to a diffeomorphism of its source; if its image is
open, it is a local diffeomorphism; and two smooth embeddings of compact manifolds with
complementary images put their target together as a disjoint union. The models of the manifolds are
arbitrary, so corners are allowed.

## Main results

* `Manifold.IsSmoothEmbedding.exists_diffeomorph_of_range_eq`
* `Manifold.IsSmoothEmbedding.isLocalDiffeomorph_of_isOpen_range`
* `Manifold.IsSmoothEmbedding.exists_diffeomorph_sum`
-/

open Set Topology Function
open scoped Manifold ContDiff

namespace Manifold.IsSmoothEmbedding

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H H' G : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 F G}
  {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H' M'] [TopologicalSpace N] [ChartedSpace G N] {k : ℕ∞ω}

/-- Two smooth embeddings with the same image differ by a diffeomorphism of their sources. -/
theorem exists_diffeomorph_of_range_eq {f : M → N} {g : M' → N} (hf : IsSmoothEmbedding I J k f)
    (hg : IsSmoothEmbedding I' J k g) (h : range f = range g) :
    ∃ φ : M ≃ₘ^k⟮I, I'⟯ M', ∀ x, g (φ x) = f x := by
  have hfg : ∀ x, f x ∈ range g := fun x => h ▸ mem_range_self x
  have hgf : ∀ y, g y ∈ range f := fun y => h ▸ mem_range_self y
  choose φ hφ using hfg
  choose ψ hψ using hgf
  refine ⟨⟨⟨φ, ψ, fun x => hf.isEmbedding.injective (by rw [hψ, hφ]),
    fun y => hg.isEmbedding.injective (by rw [hφ, hψ])⟩, ?_, ?_⟩, hφ⟩
  · have e : g ∘ φ = f := funext hφ
    exact (ContMDiff.iff_comp_isImmersion hg.isImmersion).2
      ⟨hg.isEmbedding.continuous_iff.2 (e ▸ hf.isEmbedding.continuous), e ▸ hf.contMDiff⟩
  · have e : f ∘ ψ = g := funext hψ
    exact (ContMDiff.iff_comp_isImmersion hf.isImmersion).2
      ⟨hf.isEmbedding.continuous_iff.2 (e ▸ hg.isEmbedding.continuous), e ▸ hg.contMDiff⟩

/-- A smooth embedding with open image is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_isOpen_range [IsManifold J k N] {f : M → N}
    (hf : IsSmoothEmbedding I J k f) (ho : IsOpen (range f)) : IsLocalDiffeomorph I J k f := by
  intro x
  have : Nonempty M := ⟨x⟩
  have he : IsOpenEmbedding f := ⟨hf.isEmbedding, ho⟩
  let e := he.toOpenPartialHomeomorph f
  refine ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, hf.contMDiff.contMDiffOn,
    fun y hy => ContMDiffAt.contMDiffWithinAt ?_⟩, by simp [e], fun _ _ => rfl⟩
  refine (ContMDiffAt.iff_comp_isImmersionAt (φ := f) (hf.isImmersion.isImmersionAt _)).2
    ⟨e.continuousAt_symm hy, ?_⟩
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hy] with z hz
  exact e.right_inv hz

/-- Two smooth embeddings of compact manifolds with complementary images are the two parts of a
diffeomorphism from the disjoint union. -/
theorem exists_diffeomorph_sum [IsManifold J k N] {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace G X] [TopologicalSpace X'] [ChartedSpace G X'] [CompactSpace X] [CompactSpace X']
    [T2Space N] {f : X → N} {g : X' → N} (hf : IsSmoothEmbedding J J k f)
    (hg : IsSmoothEmbedding J J k g) (h : IsCompl (range f) (range g)) :
    ∃ φ : (X ⊕ X') ≃ₘ^k⟮J, J⟯ N, ⇑φ = Sum.elim f g := by
  refine exists_diffeomorph_eq_sumElim_iff.2 ⟨hf.isLocalDiffeomorph_of_isOpen_range ?_,
    hg.isLocalDiffeomorph_of_isOpen_range ?_, hf.isEmbedding.injective, hg.isEmbedding.injective, h⟩
  · rw [h.eq_compl]
    exact (isCompact_range hg.isEmbedding.continuous).isClosed.isOpen_compl
  · rw [h.symm.eq_compl]
    exact (isCompact_range hf.isEmbedding.continuous).isClosed.isOpen_compl

end Manifold.IsSmoothEmbedding
