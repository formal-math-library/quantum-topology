import Canon.Lemmas.MicrolocalSheaf.Manifold.Cotangent
import Canon.Lemmas.MicrolocalSheaf.Manifold.OpenEmbedding

/-!
# Micro-support under open embeddings

The micro-support is local and invariant under `C¹` diffeomorphisms: for a `C¹` open embedding
`g : M → N` with `C¹` inverse `r` on its image, the micro-support of the inverse image is the
inverse image of the micro-support by the transport of covectors.

## Main results

* `MicrolocalSheaf.mem_microSupport_derivedInverseImage_iff`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of N))]

/-- The micro-support of the inverse image along a `C¹` open embedding with `C¹` inverse on its
image consists of the covectors whose transport lies in the micro-support. -/
theorem mem_microSupport_derivedInverseImage_iff {g : M → N} (hg : Topology.IsOpenEmbedding g)
    {r : N → M} (hgs : ContMDiff I I' 1 g) (hr : ContMDiffOn I' I 1 r (range g))
    (hrg : ∀ x, r (g x) = x) (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of N)))
    (p : Manifold.CotangentBundle I M) :
    p ∈ microSupport I ((derivedInverseImage k
        (TopCat.ofHom ⟨g, hg.continuous⟩ : TopCat.of M ⟶ TopCat.of N)).obj F) ↔
      covectorTransport I I' g r p ∈ microSupport I' F := by
  have hra : ∀ x, ContMDiffAt I' I 1 r (g x) := fun x =>
    hr.contMDiffAt (hg.isOpen_range.mem_nhds (mem_range_self x))
  have hT := continuousAt_covectorTransport (I := I) (I' := I') (p := p) hg.continuous.continuousAt
    (hra _) (Eventually.of_forall hrg)
  constructor
  · intro h U hU
    obtain ⟨x, φ, O, hφ, hxO, hφx, hxU, hnot⟩ :=
      h (covectorTransport I I' g r ⁻¹' U) (hT.preimage_mem_nhds hU)
    let O' : Opens (TopCat.of N) := ⟨g '' (O : Set M), hg.isOpenMap _ O.2⟩
    have hφ' : ContMDiffOn I' 𝓘(ℝ, ℝ) 1 (φ ∘ r) O' :=
      hφ.comp (hr.mono (image_subset_range _ _)) (by
        rintro _ ⟨z, hz, rfl⟩
        simpa [hrg] using hz)
    refine ⟨g x, φ ∘ r, O', hφ', mem_image_of_mem g hxO, by simpa [hrg] using hφx, ?_, fun hv =>
      hnot ((supportStalkVanishes_derivedInverseImage_iff
        (j := (TopCat.ofHom ⟨g, hg.continuous⟩ : TopCat.of M ⟶ TopCat.of N)) ?_ hg x F).2 hv)⟩
    · convert (mem_preimage.1 hxU) using 1
      refine cotangent_ext rfl ((mfderiv_comp (I' := I) (g x) ?_ ?_).trans ?_)
      · rw [hrg]
        exact (hφ.contMDiffAt (O.2.mem_nhds hxO)).mdifferentiableAt one_ne_zero
      · exact (hra x).mdifferentiableAt one_ne_zero
      · rw [hrg]
        rfl
    · refine Opens.ext (Set.ext fun z => ?_)
      show g z ∈ g '' (O : Set M) ∧ φ (r (g z)) < 0 ↔ z ∈ (O : Set M) ∧ φ z < 0
      rw [hg.injective.mem_set_image, hrg]
  · intro h U hU
    have hback : covectorTransport I' I r g (covectorTransport I I' g r p) = p :=
      covectorTransport_covectorTransport (hgs.mdifferentiable one_ne_zero _)
        ((hra _).mdifferentiableAt one_ne_zero) (Eventually.of_forall hrg)
    have hS : ContinuousAt (covectorTransport I' I r g) (covectorTransport I I' g r p) := by
      refine continuousAt_covectorTransport (hra p.proj).continuousAt ?_ ?_
      · show ContMDiffAt I I' 1 g (r (g p.proj))
        exact hgs.contMDiffAt
      · show ∀ᶠ y in 𝓝 (g p.proj), g (r y) = y
        filter_upwards [hg.isOpen_range.mem_nhds (mem_range_self _)]
        rintro _ ⟨x, rfl⟩
        rw [hrg]
    have hrange : Bundle.TotalSpace.proj ⁻¹' range g ∈ 𝓝 (covectorTransport I I' g r p) :=
      (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
        (hg.isOpen_range.mem_nhds (mem_range_self p.proj))
    obtain ⟨y, φ, O, hφ, hyO, hφy, ⟨hyU, x, hx⟩, hnot⟩ :=
      h _ (inter_mem (hS.preimage_mem_nhds (by rwa [hback])) hrange)
    obtain rfl : g x = y := hx
    let O' : Opens (TopCat.of M) := ⟨g ⁻¹' (O : Set N), O.2.preimage hg.continuous⟩
    have hφ' : ContMDiffOn I 𝓘(ℝ, ℝ) 1 (φ ∘ g) O' := hφ.comp hgs.contMDiffOn fun z hz => hz
    refine ⟨x, φ ∘ g, O', hφ', hyO, hφy, ?_, fun hv =>
      hnot ((supportStalkVanishes_derivedInverseImage_iff
        (j := (TopCat.ofHom ⟨g, hg.continuous⟩ : TopCat.of M ⟶ TopCat.of N)) ?_ hg x F).1 hv)⟩
    · convert (mem_preimage.1 hyU) using 1
      refine cotangent_ext (hrg x).symm ((mfderiv_comp x
        ((hφ.contMDiffAt (O.2.mem_nhds hyO)).mdifferentiableAt one_ne_zero)
        (hgs.mdifferentiable one_ne_zero _)).trans ?_)
      show _ = ((mfderiv I' 𝓘(ℝ, ℝ) φ (g x) : E' →L[ℝ] ℝ)).comp
        (mfderiv I I' g (r (g x)) : E →L[ℝ] E')
      rw [hrg]
    · rfl

end MicrolocalSheaf
