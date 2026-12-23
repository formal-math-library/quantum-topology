import Canon.Lemmas.MicrolocalSheaf.Manifold.Cotangent
import Canon.Lemmas.MicrolocalSheaf.Manifold.OpenEmbedding

/-!
# Micro-support of a direct image along a closed embedding

For a `C¹` closed embedding `i : M → N` with a continuous left inverse, the micro-support of a
direct image lies over the image of `i`, and its pullback to `M` lies in the micro-support.

## Main results

* `MicrolocalSheaf.microSupport_derivedClosedPushforward_subset`.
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

/-- The micro-support of the direct image along a closed embedding lies over the image, and its
covectors restrict into the micro-support on the closed submanifold. -/
theorem microSupport_derivedClosedPushforward_subset {i : M → N}
    (hi : Topology.IsClosedEmbedding i) (his : ContMDiff I I' 1 i) {r : N → M} (hr : Continuous r)
    (hri : ∀ x, r (i x) = x) (G : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))) :
    microSupport I' ((derivedClosedPushforward k
        (i := (TopCat.ofHom ⟨i, hi.continuous⟩ : TopCat.of M ⟶ TopCat.of N)) hi).obj G) ⊆
      {q | q.proj ∈ range i ∧ covectorTransport I' I r i q ∈ microSupport I G} := by
  intro q hq
  have hproj : Continuous (Bundle.TotalSpace.proj : Manifold.CotangentBundle I' N → N) :=
    FiberBundle.continuous_proj _ _
  have hqr : q.proj ∈ range i := by
    by_contra hc
    obtain ⟨y, φ, O, hφ, -, -, hyU, hnot⟩ := hq _
      ((hi.isClosed_range.isOpen_compl.preimage hproj).mem_nhds hc)
    exact hnot (supportStalkVanishes_derivedClosedPushforward_of_notMem
      (i := (TopCat.ofHom ⟨i, hi.continuous⟩ : TopCat.of M ⟶ TopCat.of N)) hi _ hyU G)
  refine ⟨hqr, fun U hU => ?_⟩
  have hrange : ∀ y, i (r y) = y ↔ y ∈ range i := fun y =>
    ⟨fun h => ⟨r y, h⟩, by rintro ⟨x, rfl⟩; rw [hri]⟩
  have hT := continuousWithinAt_covectorTransport (I := I') (I' := I) (p := q)
    hr.continuousAt (show ContMDiffAt I I' 1 i (r q.proj) from his.contMDiffAt)
    ((hrange _).2 hqr)
  obtain ⟨U', hU', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hT hU)
  obtain ⟨y, φ, O, hφ, hyO, hφy, hyU, hnot⟩ := hq U' hU'
  by_cases hy : y ∈ range i
  swap
  · exact absurd (supportStalkVanishes_derivedClosedPushforward_of_notMem
      (i := (TopCat.ofHom ⟨i, hi.continuous⟩ : TopCat.of M ⟶ TopCat.of N)) hi _ hy G) hnot
  obtain ⟨x, rfl⟩ := hy
  let O' : Opens (TopCat.of M) := ⟨i ⁻¹' (O : Set N), O.2.preimage hi.continuous⟩
  have hφ' : ContMDiffOn I 𝓘(ℝ, ℝ) 1 (φ ∘ i) O' := hφ.comp his.contMDiffOn fun z hz => hz
  refine ⟨x, φ ∘ i, O', hφ', hyO, hφy, ?_, fun hv => hnot
    ((supportStalkVanishes_derivedClosedPushforward_iff
      (i := (TopCat.ofHom ⟨i, hi.continuous⟩ : TopCat.of M ⟶ TopCat.of N)) hi _ x G).2 hv)⟩
  refine mem_of_eq_of_mem (cotangent_ext (hri x).symm ?_)
    (hsub (⟨hyU, (hrange _).2 (mem_range_self x)⟩))
  show (mfderiv I 𝓘(ℝ, ℝ) (φ ∘ i) x : E →L[ℝ] ℝ) =
    ((mfderiv I' 𝓘(ℝ, ℝ) φ (i x) : E' →L[ℝ] ℝ)).comp (mfderiv I I' i (r (i x)) : E →L[ℝ] E')
  rw [hri]
  exact mfderiv_comp x ((hφ.contMDiffAt (O.2.mem_nhds hyO)).mdifferentiableAt one_ne_zero)
    (his.mdifferentiable one_ne_zero _)

end MicrolocalSheaf
