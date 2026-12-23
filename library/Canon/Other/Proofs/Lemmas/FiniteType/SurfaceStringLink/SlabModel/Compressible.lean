import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Inward.Push
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Compression
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Compressibility from a network

If the segments of a network in the interior of a surface lie in the core of a band surface and
the network cuts the part into which an inward family pushes the surface, then the band surface
is compressible: push inwards, then compress onto the segments.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

namespace BandSurface

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} {x : Fin n → S}

/-- An immersion of an open set of the plane into the interior of a surface has open images. -/
private theorem isOpen_image_of_immersion {f : ℂ → S} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ f U) (hint : ∀ z ∈ U, I.IsInteriorPoint (f z))
    (hd : ∀ z ∈ U, Injective (differential 𝓘(ℝ, ℂ) I f z)) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ) I f z) := ⟨hd z hz,
    ((mfderiv 𝓘(ℝ, ℂ) I f z).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ ℂ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by
        simp [Complex.finrank_real_complex])).1 (hd z hz)⟩
  obtain ⟨Φ, hzΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
    BoundarylessManifold.isInteriorPoint (hint z hz) (hU.mem_nhds hz) hf hbij
  have hmap : map f (𝓝 z) = 𝓝 (f z) := by
    rw [hΦ hzΦ, map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hzΦ))]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hzΦ
  rw [← hmap]
  exact image_mem_map (hU.mem_nhds hz)

/-- The core is open. -/
theorem isOpen_core (B : BandSurface I x) : IsOpen B.core := by
  refine IsOpen.union ?_ (isOpen_iUnion fun q => ?_)
  · exact isOpen_image_of_immersion (isOpen_lt Complex.continuous_im continuous_const)
      B.disc_smooth.contMDiffOn (fun z _ => B.disc_interior z) fun z _ => B.disc_differential z
  · have hO : IsOpen (bandStrip ∩ {z : ℂ | |z.im| < 1 / 2}) :=
      (isOpen_Ioo.reProdIm isOpen_Ioo).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const)
    exact isOpen_image_of_immersion hO ((B.band_smooth q).mono inter_subset_left)
      (fun z hz => B.band_interior q z hz.1) fun z hz => B.band_differential q z hz.1

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

omit [IsManifold (𝓡 2) ∞ X] in
/-- A band surface is compressible when the segments of a network lie in its core and the
network cuts a part that holds the chosen points and everything that an inward family, fixed
near these points, has pushed into the interior. -/
theorem isCompressible_of_segmentNetwork (B : BandSurface I x) {ι : X → S}
    (hι : IsLocalDiffeomorph (𝓡 2) I ∞ ι) (hemb : Topology.IsOpenEmbedding ι)
    (hrange : range ι = I.interior S) {g : ℝ → S → S} (hg : IsInwardFamily I g)
    (hgx : ∀ p ∈ range x, ∀ᶠ z in 𝓝 p, ∀ s, g s z = z)
    (hg1 : ∀ z, I.IsInteriorPoint (g 1 z)) {G : Set (ChartSegment X)} {M : Set X}
    (hN : IsSegmentNetwork G (ι ⁻¹' range x) M) (hgM : ι ⁻¹' (g 1 '' univ) ⊆ M)
    (hxM : ι ⁻¹' range x ⊆ M) (hcore : ι '' ChartSegment.carriers G ⊆ B.core) :
    B.IsCompressible := by
  intro K hK _ hKe
  obtain ⟨p₀, -⟩ : B.disc 0 ∈ range ι := hrange ▸ B.disc_interior 0
  have : Nonempty X := ⟨p₀⟩
  set inv := invFun ι
  have hinv : ∀ p, inv (ι p) = p := leftInverse_invFun hemb.injective
  have hinvs : ContMDiffOn I (𝓡 2) ∞ inv (I.interior S) :=
    hrange ▸ contMDiffOn_invFun_of_isLocalDiffeomorph hι hemb.injective
  have hK1 : IsCompact (ι ⁻¹' (g 1 '' K)) := hemb.isInducing.isCompact_preimage'
    (hK.image (hg.contMDiff_apply 1).continuous)
    (by rintro _ ⟨z, -, rfl⟩; rw [hrange]; exact hg1 z)
  have hK1e : interior (ι ⁻¹' (g 1 '' K)) = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hne
    have hO : IsOpen (g 1 ⁻¹' (ι '' interior (ι ⁻¹' (g 1 '' K)))) :=
      (hemb.isOpenMap _ isOpen_interior).preimage (hg.contMDiff_apply 1).continuous
    obtain ⟨z, hz, hzp⟩ : ι p ∈ g 1 '' K := interior_subset (s := ι ⁻¹' (g 1 '' K)) hp
    have hsub : g 1 ⁻¹' (ι '' interior (ι ⁻¹' (g 1 '' K))) ⊆ K := by
      rintro w ⟨q, hq, hqw⟩
      obtain ⟨v, hv, hvq⟩ : ι q ∈ g 1 '' K := interior_subset (s := ι ⁻¹' (g 1 '' K)) hq
      rwa [← hg.injective 1 (hvq.trans hqw)]
    exact notMem_empty z
      (hKe ▸ interior_maximal hsub hO (show z ∈ g 1 ⁻¹' (ι '' interior (ι ⁻¹' (g 1 '' K))) from
      ⟨p, hp, hzp.symm⟩))
  obtain ⟨h, hh, hhK⟩ := hN.exists_compression hK1 hK1e
    ((preimage_mono (image_mono (subset_univ K))).trans hgM)
    (B.isOpen_core.preimage hemb.continuous)
    (image_subset_iff.1 hcore)
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, L, hL, hLG, hΦL⟩ := hh
  refine ⟨fun q => ι (Φ q.1 (inv (g q.1 q.2))), ?_, fun z hz => ?_,
    fun u => ⟨fun z _ => ?_, ?_, fun z hz => ?_⟩, fun i => ?_, ?_⟩
  · exact hι.contMDiff.comp_contMDiffOn (hΦ.comp_contMDiffOn (contMDiffOn_fst.prodMk
      (hinvs.comp hg.contMDiff.contMDiffOn fun q hq => hg.isInteriorPoint q.1 hq.2)))
  · obtain ⟨p, rfl⟩ : z ∈ range ι := hrange ▸ hz
    simp only [hg.map_zero, hinv, hΦ0]
  · show ι _ ∈ I.interior S
    exact hrange ▸ mem_range_self _
  · intro a ha b hb hab
    obtain ⟨p, hp⟩ : g u a ∈ range ι := hrange ▸ hg.isInteriorPoint u ha
    obtain ⟨q, hq⟩ : g u b ∈ range ι := hrange ▸ hg.isInteriorPoint u hb
    have := (Φ u).injective (hemb.injective hab)
    rw [← hp, ← hq, hinv, hinv] at this
    exact hg.injective u (by rw [← hp, ← hq, this])
  · obtain ⟨p, hp⟩ : g u z ∈ range ι := hrange ▸ hg.isInteriorPoint u hz
    have hy : I.interior S ∈ 𝓝 (g u z) :=
      hrange ▸ hp ▸ hemb.isOpen_range.mem_nhds (mem_range_self p)
    have hinvd : MDifferentiableAt I (𝓡 2) inv (g u z) :=
      (hinvs.contMDiffAt hy).mdifferentiableAt (by simp)
    have hinvi : Injective (mfderiv I (𝓡 2) inv (g u z)) := by
      have he : ι ∘ inv =ᶠ[𝓝 (g u z)] id := by
        filter_upwards [hy] with w hw
        obtain ⟨q, rfl⟩ : w ∈ range ι := hrange ▸ hw
        simp only [comp_apply, hinv, id_eq]
      have hd := (mfderiv_comp (g u z) (hι.mdifferentiable (by simp) _) hinvd).symm.trans
        (he.mfderiv_eq.trans mfderiv_id)
      exact Injective.of_comp (f := mfderiv (𝓡 2) I ι (inv (g u z))) fun a b hab => by
        have ha := DFunLike.congr_fun hd a
        have hb := DFunLike.congr_fun hd b
        exact ha.symm.trans (hab.trans hb)
    show Injective (mfderiv I I (ι ∘ Φ u ∘ inv ∘ g u) z)
    have hgd := ((hg.contMDiff_apply u) z).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hΦd := (Φ u).mdifferentiable (by simp) (inv (g u z))
    rw [mfderiv_comp z (hι.mdifferentiable (by simp) _)
        (hΦd.comp z (hinvd.comp z hgd)),
      mfderiv_comp z hΦd (hinvd.comp z hgd), mfderiv_comp z hinvd hgd]
    exact ((hι _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      ((((Φ u).isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (hinvi.comp (hg.immersed u z)))
  · have hxi : I.IsInteriorPoint (x i) := B.disc_point i ▸ B.disc_interior _
    obtain ⟨p, hp⟩ : x i ∈ range ι := hrange ▸ hxi
    have hpP : p ∈ ι ⁻¹' range x := ⟨i, hp.symm⟩
    have hpL : p ∉ L := fun h => hLG h (hN.inter_subset ⟨hpP, hxM hpP⟩)
    filter_upwards [hgx (x i) ⟨i, rfl⟩,
      hp ▸ (hemb.isOpenMap _ hL.isClosed.isOpen_compl).mem_nhds (mem_image_of_mem ι hpL)] with z hz
    rintro ⟨q, hq, rfl⟩ u
    simp only [hz, hinv, hΦL u q hq]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq⟩ : g 1 z ∈ range ι := hrange ▸ hg1 z
    show ι (Φ 1 (inv (g 1 z))) ∈ B.core
    rw [← hq, hinv]
    exact hhK (mem_image_of_mem _ (show ι q ∈ g 1 '' K from ⟨z, hz, hq.symm⟩))

end BandSurface

end Canon
